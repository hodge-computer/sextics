import Proposal.SheetNorm
import Proposal.Base

/-! Specialization and horizontal clearance on the affine conic. -/

noncomputable section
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

def raw : Poly5 := ringEval (chart (X 0) (X 1) (X 2) (-DX2_5) DY2_5) circuit.1

private lemma integral_sample : ringEval (chart (1 : ℤ) 0 1 100 (-16)) circuit.1 ≠ 0 := by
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

open SheetCalculus K5Field MvPolynomial

def plug {R : Type*} [CommRing R] (s q t n d : R) : MvPolynomial (Fin 5) ℤ →+* R :=
  eval₂Hom (Int.castRingHom R) ![s,q,t,n,d]

def conicValue (p : MvPolynomial (Fin 5) ℤ) : Poly5 :=
  plug (X 0) (X 1) (X 2) (-DX2_5) DY2_5 p

theorem plug_var {R : Type*} [CommRing R] (s q t n d : R) (i : Fin 5) :
    plug s q t n d (X i) = ![s,q,t,n,d] i := by simp [plug]

theorem map_plug {R B : Type*} [CommRing R] [CommRing B] (φ : R →+* B)
    (s q t n d : R) (p : MvPolynomial (Fin 5) ℤ) :
    φ (plug s q t n d p) = plug (φ s) (φ q) (φ t) (φ n) (φ d) p := by
  induction p using MvPolynomial.induction_on with
  | C x => simp [plug]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,plug_var,plug_var]
    fin_cases i <;> rfl

private lemma ray_factor {R : Type*} [CommRing R] (S Q T x y k : R)
    (p : MvPolynomial (Fin 5) ℤ) (hz : plug S Q T (k*y) y p = 0) :
    x - k*y ∣ plug S Q T x y p := by
  let I := Ideal.span {x - k*y}
  let φ := Ideal.Quotient.mk I
  have h : φ x = φ (k*y) := sub_eq_zero.mp (by
    rw [← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _))
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  rw [map_plug φ,h,← map_plug φ,hz,map_zero]

section
variable {L : Type*} [Field L] [Algebra K5 L] [FiniteDimensional K5 L]

omit [FiniteDimensional K5 L] in
private lemma on_chart (p : MvPolynomial (Fin 5) ℤ) :
    ιL (L := L) (toK5 (conicValue p)) =
      plug SL QL TL (-DX2_of SL QL xL) (DY2_of TL yL) p := by
  rw [conicValue,map_plug,map_plug,map_neg,map_neg,DX2_of_L,DY2_of_L]
  have h0 : toK5 (.X 0) = S_K := by simp [toK5]
  have h1 : toK5 (.X 1) = Q_K := by simp [toK5]
  have h2 : toK5 (.X 2) = T_K := by simp [toK5]
  rw [h0,h1,h2]
  rfl

theorem conic_mem (p : MvPolynomial (Fin 5) ℤ) :
    ιL (L := L) (toK5 (conicValue p)) ∈ conicRing L := by
  obtain ⟨hs,hq,ht⟩ := coords (L := L)
  let z := plug (⟨SL,hs⟩ : conicRing L) ⟨QL,hq⟩ ⟨TL,ht⟩
      ⟨-DX2_of SL QL xL,(conicRing L).neg_mem discs.1⟩ ⟨DY2_of TL yL,discs.2⟩ p
  rw [on_chart]
  have h : (z : L) = _ := map_plug (conicRing L).subtype _ _ _ _ _ p
  rw [show plug (SL (L := L)) QL TL (-DX2_of SL QL xL) (DY2_of TL yL) p = (z : L) from h.symm]
  exact z.property

theorem conic_sheet (p : MvPolynomial (Fin 5) ℤ) (a b U V : L)
    (he : ∀ j, E_fn j SL QL TL a b U V = 0)
    (hu : U ≠ 0) (hv : V ≠ 0) (hui : U ≠ 1) (hvi : V ≠ 1)
    (hj : (J_fib SL QL TL a b U V).det ≠ 0)
    (hm : (M_abSQ SL QL TL a b U V).det ≠ 0)
    (hz : ∀ n d : L, d ≠ 0 → d*V = n*U+(d-n) → plug SL QL TL n d p = 0)
    (i : Fin 4) : ιL (toK5 (conicValue p)) * w_horiz a b U V i ∈ conicRing L := by
  refine factor_regular _ a b U V he hu hv hui hvi hj hm ?_ i
  obtain ⟨_,_,du,dv⟩ := (sheet_horiz_data a b U V he hu hv hui hvi hj hm).1.1
  obtain ⟨hs,hq,ht⟩ := coords (L := L)
  let x : conicRing L := ⟨-DX2_of SL QL xL,(conicRing L).neg_mem discs.1⟩
  let y : conicRing L := ⟨DY2_of TL yL,discs.2⟩
  let k : conicRing L := ⟨(V-1)/(U-1),const_mem (by
    simp [Derivation.leibniz_div,Derivation.map_one_eq_zero,du,dv])⟩
  have hy : (y : L) ≠ 0 := by
    change DY2_of TL yL ≠ 0
    rw [DY2_of_L]
    exact (map_ne_zero_iff ιL ιL.injective).mpr DY2_K_ne_zero
  obtain ⟨q,hq'⟩ := ray_factor ⟨SL,hs⟩ ⟨QL,hq⟩ ⟨TL,ht⟩ x y k p (by
    apply (show Function.Injective (conicRing L).subtype from fun _ _ h => Subtype.ext h)
    rw [map_plug,map_zero,map_mul]
    apply hz _ _ hy
    change (y : L)*V = ((V-1)/(U-1)*(y : L))*U+((y : L)-(V-1)/(U-1)*(y : L))
    field_simp [sub_ne_zero.mpr hui]
    ring)
  refine ⟨q,?_⟩
  rw [on_chart]
  have h := congrArg (conicRing L).subtype hq'
  rw [map_plug,map_mul,map_sub,map_mul] at h
  exact h

end
end SymmetricSexticResidual.Slope
