import Proposal.Sections
import Proposal.Symbol
import HodgeComputer.Constructions.DoubleOctic.Twist

/-!
# The four independent coordinate functions

Set s₀ to one, retaining x₀ as the homogeneous scale. Distinct
diagonal monomials remain distinct, and the other four Euler
operators commute with this restriction.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired

open MvPolynomial DoubleOctic.Euler DoubleOctic.Directions DoubleOctic.Twist
  DoubleOctic.SeedRelation ResidueCalculus

abbrev E4 := Fin 4 →₀ ℕ

def truncate (n : Exp) : E4 := Finsupp.equivFunOnFinite.symm (fun i : Fin 4 => n i.castSucc)

@[simp] theorem trunc_apply (n : Exp) (i : Fin 4) : truncate n i = n i.castSucc := rfl

theorem trunc_inj {n m : Exp} (hn : weight diff n = 0) (hm : weight diff m = 0)
    (he : truncate n = truncate m) : n = m := by
  have h (i : Fin 4) : n i.castSucc = m i.castSucc := DFunLike.congr_fun he i
  ext i
  cases i using Fin.lastCases with
  | cast i => exact h i
  | last =>
    have h₀ : n 0 = m 0 := h 0
    have h₁ : n 1 = m 1 := h 1
    have h₂ : n 2 = m 2 := h 2
    rw [diff_iff] at hn hm
    change n 4 = m 4
    omega

variable {K L : Type*} [Field K] [Field L]

def affine : P K →ₐ[K] Poly K :=
  aeval (Fin.lastCases 1 (fun i => X i))

@[simp] theorem affine_C (a : K) : affine (C a) = C a := affine.commutes a

@[simp] theorem affine_X (i : Fin 4) : affine (X (R := K) i.castSucc) = X i := by
  rw [affine,aeval_X,Fin.lastCases_castSucc]

@[simp] theorem affine_last : affine (X (R := K) (Fin.last 4)) = 1 := by
  rw [affine,aeval_X,Fin.lastCases_last]

theorem affine_mono (n : Exp) (c : K) :
    affine (monomial n c) = monomial (truncate n) c := by
  rw [monomial_eq,monomial_eq,Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_castSucc]
  simp only [map_mul,map_prod,affine_X,map_pow,affine_last,affine_C, one_pow,mul_one,trunc_apply]

theorem affine_map (i : K →+* L) (p : P K) :
    affine (MvPolynomial.map i p) = MvPolynomial.map i (affine p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial n c => simp only [map_monomial,affine_mono]
  | add p q hp hq => simp only [map_add,hp,hq]

theorem affine_vertical (D : Derivation ℤ K K) (p : P K) :
    affine (vertical D p) = vertical D (affine p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial n c => simp only [DoubleOctic.Projection.vertical_monomial,affine_mono]
  | add p q hp hq => simp only [map_add,hp,hq]

theorem affine_log (i : Fin 4) (p : P K) :
    affine (OffPaired.logD K i.castSucc p) = X i * partialD K i (affine p) := by
  change _ = X i * pderiv i (affine p)
  induction p using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [logD_apply,X_mul_pderiv_monomial,map_nsmul,affine_mono,X_mul_pderiv_monomial,
      trunc_apply]
  | add p q hp hq => simp only [map_add,hp,hq,mul_add]

theorem affine_coeff {p : P K} (h : Diagonal p) {n : Exp} (hn : weight diff n = 0) :
    (affine p).coeff (truncate n) = p.coeff n := by
  classical
  by_cases hmem : n ∈ p.support
  · conv_lhs => rw [p.as_sum]
    rw [map_sum,coeff_sum,Finset.sum_eq_single_of_mem n hmem,affine_mono,coeff_monomial,
      ite_eq_left rfl]
    intro m hm he
    rw [affine_mono,coeff_monomial,ite_eq_right (mt (trunc_inj (h (mem_support_iff.mp hm)) hn) he)]
  · have h0 := notMem_support_iff.mp hmem
    rw [h0]
    conv_lhs => rw [p.as_sum]
    rw [map_sum,coeff_sum]
    apply Finset.sum_eq_zero
    intro m hm
    rw [affine_mono,coeff_monomial,ite_eq_right]
    intro e
    exact hmem ((trunc_inj (h (mem_support_iff.mp hm)) hn e) ▸ hm)

theorem affine_ne {p : P K} (h : Diagonal p) (hn : p ≠ 0) : affine p ≠ 0 := by
  obtain ⟨n,hc⟩ := MvPolynomial.ne_zero_iff.mp hn
  intro he
  rw [← affine_coeff h (h hc),he] at hc
  exact hc rfl

section Rational

variable (K : Type) (F : Type*) [Field K] [Field F] [Algebra (Poly K) F]

def x (i : Fin 4) := algebraMap (Poly K) F (X i)

def den (t : Col → K) := algebraMap (Poly K) F (affine (family t))

theorem mono_image (n : Exp) (c : K) :
    algebraMap (Poly K) F (affine (monomial n c)) = inc F c * Symbol.mon (x K F) (lat n) := by
  rw [affine_mono,monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp only [x,inc,Symbol.mon,lat,RingHom.comp_apply,map_mul,map_prod,map_pow,
    zpow_natCast,trunc_apply]

theorem den_sum (t : Col → K) :
    den K F t = ∑ j, inc F (t j) * Symbol.mon (x K F) (col j) := by
  rw [den,family,assemble_apply,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => mono_image _ _ _ _

variable [IsFractionRing (Poly K) F]

theorem x_ne (i : Fin 4) : x K F i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero _)

theorem den_ne {t : Col → K} (h : family t ≠ 0) : den K F t ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affine_ne (assemble_diag t) h)

theorem dx_x (i j : Fin 4) :
    dx K F i (x K F j) = if j=i then 1 else 0 := by
  rw [x,dx_map,partialD_X]
  split <;> simp

theorem log_den (t : Col → K) (i : Fin 4) :
    x K F i * dx K F i (den K F t) =
      ∑ j, ((col j i : ℤ) : F) * inc F (t j) * Symbol.mon (x K F) (col j) := by
  rw [x,den,dx_map,← map_mul,← affine_log,family,assemble_apply,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [logD_mono,mono_image,map_mul,map_natCast]
  simp only [col,lat,Int.cast_natCast]

theorem param_map (D : Derivation ℤ K K) (p : Poly K) :
    param F D (algebraMap (Poly K) F p) = algebraMap (Poly K) F (vertical D p) :=
  extendRingDerivation_apply (vertical D) p

theorem param_x (D : Derivation ℤ K K) (i : Fin 4) : param F D (x K F i) = 0 := by
  rw [x,param_map,vertical_X,map_zero]

theorem param_den (t : Col → K) (j : Col) (D : Derivation ℤ K K)
    (h : ∀ i, D (t i) = if j=i then 1 else 0) :
    param F D (den K F t) = Symbol.mon (x K F) (col j) := by
  rw [den,param_map,← affine_vertical,family_vertical t D j h,mono_image,map_one,one_mul]
  rfl

end Rational
end OffPaired
