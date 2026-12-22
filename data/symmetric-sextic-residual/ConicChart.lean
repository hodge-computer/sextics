import Proposal.K5Field
import Proposal.FrameCircuit

/-! The generic conic and specialization at a smooth point. -/
noncomputable section
namespace SymmetricSexticResidual.ConicChart
open K5Field ResidueCalculus MvPolynomial
variable {R : Type*} [Field R] [CharZero R]

def H0_of (S Q T : R) : R :=
  -2 * S ^ 3 + 6 * S ^ 2 * Q - 3 * S * Q ^ 2 - 2 * Q ^ 3 -
  2 * T ^ 3 + 6 * T ^ 2 - 3 * T - 2 + (5 / 7) * Q ^ 2 + (10 / 7) * Q

local instance : Algebra ℤ K4 := Ring.toIntAlgebra K4
local instance : Algebra ℤ K5 := Ring.toIntAlgebra K5

private lemma pderiv_poly4_comm (i j : Fin 4) (p : Poly4) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add]
    have hc (a b : Fin 4) : pderiv a ((Pi.single b (1 : Poly4) : Fin 4 → Poly4) k) = 0 := by
      by_cases h : k = b
      · subst h; simp
      · simp [Pi.single_eq_of_ne (M := fun _ : Fin 4 => Poly4) h 1]
    rw [hc, hc, hp]; ring

lemma pderiv4_K4_commute (i j : Fin 4) :
    Function.Commute (pderiv4_K4 i) (pderiv4_K4 j) := by
  exact ResidueCalculus.extendRingDerivation_commute _ _ (pderiv_poly4_comm i j)

lemma δ_commute (i j : Fin 4) : Function.Commute (δ i) (δ j) :=
  ResidueCalculus.extendFiniteDerivation_commute (pderiv4_K4 i) (pderiv4_K4 j)
    (pderiv4_K4_commute i j)

end SymmetricSexticResidual.ConicChart

namespace SymmetricSexticResidual.Slope
open K5Field MvPolynomial Lean.Grind.CommRing PolynomialEncoding.SignedExpressions

/-- Reduction in x over the polynomial ring, clearing only powers of 3S. -/
private lemma chart_reduce (z : Fin 5 → ℂ) (hs : z 0 ≠ 0) (p : Poly5) :
    ∃ (w a b : Poly4) (c : Poly5), eval z (poly4ToPoly5 w) ≠ 0 ∧
      poly4ToPoly5 w * p = poly4ToPoly5 a + poly4ToPoly5 b * X 3 + F5*c := by
  induction p using MvPolynomial.induction_on with
  | C x => exact ⟨1, C x, 0, 0, by simp, by simp [poly4ToPoly5]⟩
  | add p q hp hq =>
    obtain ⟨u,a,b,c,hu,hp⟩ := hp
    obtain ⟨v,e,f,g,hv,hq⟩ := hq
    refine ⟨u*v,v*a+u*e,v*b+u*f,poly4ToPoly5 v*c+poly4ToPoly5 u*g,?_,?_⟩
    · rw [map_mul,map_mul]
      exact mul_ne_zero hu hv
    · simp only [map_mul,map_add]
      linear_combination poly4ToPoly5 v*hp + poly4ToPoly5 u*hq
  | mul_X p i hp =>
    obtain ⟨u,a,b,c,hu,hp⟩ := hp
    by_cases hi : i = 3
    · subst i
      have hr : 3 * X 0 * X 3 ^ 2 + poly4ToPoly5 radPoly4 = F5 := by
        simp [radPoly4,F5,H0_5,poly4ToPoly5,tanIdx,map_ofNat,add_assoc]
      have hx : poly4ToPoly5 (3 * X 0) = 3 * X 0 := by
        simp [poly4ToPoly5,tanIdx,map_ofNat]
      refine ⟨3 * X 0 * u,-b*radPoly4,3 * X 0*a,3*X 0*X 3*c+poly4ToPoly5 b,?_,?_⟩
      · rw [map_mul,hx,map_mul,map_mul,map_ofNat,eval_X]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hs) hu
      · rw [map_mul,hx,map_mul,map_neg,map_mul,hx]
        linear_combination (3*X 0*X 3)*hp + poly4ToPoly5 b*hr
    · obtain ⟨v,hv⟩ : ∃ v, poly4ToPoly5 v = X i := by
        fin_cases i
        · exact ⟨X 0,by simp [poly4ToPoly5,tanIdx]⟩
        · exact ⟨X 1,by simp [poly4ToPoly5,tanIdx]⟩
        · exact ⟨X 2,by simp [poly4ToPoly5,tanIdx]⟩
        · exact (hi rfl).elim
        · exact ⟨X 3,by simp [poly4ToPoly5,tanIdx]⟩
      refine ⟨u,a*v,b*v,c*X i,hu,?_⟩
      rw [map_mul,map_mul,hv]
      linear_combination X i*hp

/-- A function regular at an affine point is nonzero on the generic conic
if its value there is nonzero. -/
theorem chart_nonzero (z : Fin 5 → ℂ) (hs : z 0 ≠ 0) (hf : eval z F5 = 0)
    (p : Poly5) (hp : eval z p ≠ 0) : toK5 p ≠ 0 := by
  intro h
  obtain ⟨w,a,b,c,hw,he⟩ := chart_reduce z hs p
  have hz := congrArg toK5 he
  have hx : toK5 (X 3) = x_K := by simp [toK5]
  simp only [map_mul,map_add,h,mul_zero,toK5_F5,zero_mul,add_zero,toK5_poly4,hx] at hz
  obtain ⟨ha,hb⟩ := k5_linear_indep (algebraMap Poly4 K4 a) (algebraMap Poly4 K4 b) hz.symm
  have ha' := (map_eq_zero_iff (algebraMap Poly4 K4) (IsFractionRing.injective _ _)).mp ha
  have hb' := (map_eq_zero_iff (algebraMap Poly4 K4) (IsFractionRing.injective _ _)).mp hb
  apply mul_ne_zero hw hp
  rw [← map_mul,he,ha',hb']
  simp [hf]

def chart {R : Type*} [CommRing R] (S Q T n d : R) : ℕ → R
  | 0 => S
  | 1 => Q
  | 2 => T
  | 3 => 1
  | 4 => n
  | 5 => d
  | _ => 0

theorem map_chart {R B : Type*} [CommRing R] [CommRing B]
    (φ : R →+* B) (S Q T n d : R) (e : Expr) :
    φ (ringEval (chart S Q T n d) e) = ringEval (chart (φ S) (φ Q) (φ T) (φ n) (φ d)) e := by
  have h (i : ℕ) : φ (chart S Q T n d i) = chart (φ S) (φ Q) (φ T) (φ n) (φ d) i := by
    unfold chart
    split <;> simp
  induction e <;> simp_all [ringEval]

def raw : Poly5 := ringEval (chart (X 0) (X 1) (X 2) (-DX2_5) DY2_5) circuit

private lemma integral_sample : ringEval (chart (1 : ℤ) 0 1 100 (-16)) circuit ≠ 0 := by
  decide +kernel

theorem raw_ne : toK5 raw ≠ 0 := by
  let z : Fin 5 → ℂ := ![1,0,1,-1,0]
  apply chart_nonzero z (by simp [z])
  · simp [z,F5,H0_5,H0_4,H0_3,poly4ToPoly5,poly3ToPoly4,tanIdx,map_ofNat]
    norm_num
  · have hn := (map_ne_zero_iff (Int.castRingHom ℂ) Int.cast_injective).mpr integral_sample
    rw [map_chart] at hn
    rw [raw,map_chart]
    norm_num [z,DX2_5,DY2_5,u3_5,v3_5] at hn ⊢
    exact hn

end SymmetricSexticResidual.Slope
