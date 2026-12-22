import Proposal.Conic
import Proposal.VerticalIdentity

/-! Descent of the horizontal clearing and addition of the vertical field. -/
noncomputable section
namespace SymmetricSexticResidual.SheetCalculus
open K5Field VerticalIdentity MvPolynomial
local instance : Algebra ℤ K5 := Ring.toIntAlgebra K5
variable {L : Type*} [Field L] [Algebra K5 L] [FiniteDimensional K5 L]

def chartRing : Subring K5 := Subring.closure {z | δ 3 z = 0 ∨ z = x_K ∨ z = y_K}

private lemma fixed {z : K5} (hz : δ 3 z = 0) : z ∈ chartRing :=
  Subring.subset_closure (Or.inl hz)
private lemma chartX : x_K ∈ chartRing := Subring.subset_closure (Or.inr (Or.inl rfl))
private lemma chartY : y_K ∈ chartRing := Subring.subset_closure (Or.inr (Or.inr rfl))

private lemma trace_scale_aux (a : L) (x : K5) :
    Algebra.normalizedTrace K5 L (a * ιL x) = Algebra.normalizedTrace K5 L a * x := by
  rw [mul_comm a,show ιL x * a = x • a from (Algebra.smul_def x a).symm,map_smul,
    smul_eq_mul,mul_comm]

theorem trace_mem {z : L} (hz : z ∈ conicRing L) :
    Algebra.normalizedTrace K5 L z ∈ chartRing := by
  let good := fun v : L => ∀ c : L, δL 3 c = 0 →
    Algebra.normalizedTrace K5 L (c * v) ∈ chartRing
  have one : good 1 := by
    intro c hc
    rw [mul_one]
    apply fixed
    rw [← ResidueCalculus.finiteNormalizedTrace_derivation (δ 3) (δL 3) (δL_apply 3),hc,map_zero]
  have mul : ∀ r, good r → good (r*z) := by
    unfold conicRing at hz
    induction hz using Subring.closure_induction with
    | mem w hw =>
      intro r hr c hc
      rcases hw with h | h | h
      · rw [← mul_assoc,mul_right_comm]
        exact hr _ (by rw [Derivation.leibniz,h,hc,smul_zero,smul_zero,add_zero])
      · rw [h,← mul_assoc,trace_scale_aux]
        exact chartRing.mul_mem (hr c hc) chartX
      · rw [h,← mul_assoc,trace_scale_aux]
        exact chartRing.mul_mem (hr c hc) chartY
    | zero =>
      intro r hr c hc
      rw [mul_zero,mul_zero,map_zero]
      exact chartRing.zero_mem
    | one => simp
    | add u v _ _ hu hv =>
      intro r hr c hc
      rw [mul_add,mul_add,map_add]
      exact chartRing.add_mem (hu r hr c hc) (hv r hr c hc)
    | neg u _ hu =>
      intro r hr c hc
      rw [mul_neg,mul_neg,map_neg]
      exact chartRing.neg_mem (hu r hr c hc)
    | mul u v _ _ hu hv =>
      intro r hr
      rw [← mul_assoc]
      exact hv _ (hu r hr)
  simpa using mul 1 one 1 (δL 3).map_one_eq_zero

lemma polynomial_mem (p : Poly5) : toK5 p ∈ chartRing := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [toK5,eval₂Hom_C]
    exact fixed (δ_C _ _)
  | add p q hp hq => rw [map_add]; exact chartRing.add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul]
    apply chartRing.mul_mem hp
    rw [toK5,eval₂Hom_X']
    fin_cases j
    · exact fixed (δ_S 3)
    · exact fixed (δ_Q 3)
    · exact fixed (δ_T 3)
    · exact chartX
    · exact chartY

private lemma chartH : H0_K⁻¹ ∈ chartRing := by
  apply fixed
  have h : δ 3 H0_K = 0 := by
    rw [H0_K,δ_poly4]
    have : pderiv (3 : Fin 4) H0_4 = 0 := by
      simp [H0_4,H0_3,poly3ToPoly4,map_ofNat,pderiv_ofNat,pderiv_X]
    rw [this,map_zero]
  rw [Derivation.leibniz_inv,h,smul_zero]

lemma vertical_mem (i : Fin 4) : w_V i ∈ chartRing := by
  have hH := chartH
  fin_cases i <;> simp (config := {maxDischargeDepth := 25}) only
    [w_V,Fx_K,div_eq_mul_inv,← inv_pow,
      chartRing.mul_mem,chartRing.sub_mem,chartRing.add_mem,chartRing.pow_mem,hH,polynomial_mem]

/-- If the product has been identified with a base-defined section up to
a fiber constant, the same section works after normalized trace. -/
theorem descend_mem (P : K5) (u : Fin 4 → L) (i : Fin 4)
    (hp : ιL (L := L) P ∈ conicRing L)
    (hu : ιL P * u i ∈ conicRing L) :
    P * ((Algebra.normalizedTrace K5 L (ιL (w_V i) + u i) -
      (![0,0,0,y_K * MA_K / H0_K] : Fin 4 → K5) i) / 2) ∈ chartRing := by
  have hP := trace_mem hp
  rw [ιL, Algebra.normalizedTrace_algebraMap_apply_eq_self] at hP
  rw [mul_comm] at hu
  have h := trace_mem hu
  rw [trace_scale_aux] at h
  have hH := chartH
  have he : (![0,0,0,y_K * MA_K / H0_K] : Fin 4 → K5) i ∈ chartRing := by
    fin_cases i <;> simp [div_eq_mul_inv,MA_K,hH,chartRing.mul_mem,polynomial_mem,chartY]
  rw [map_add,ιL,Algebra.normalizedTrace_algebraMap_apply_eq_self,div_eq_mul_inv,
    ← mul_assoc,mul_sub,mul_add,mul_comm P (Algebra.normalizedTrace K5 L (u i))]
  refine chartRing.mul_mem (chartRing.sub_mem
    (chartRing.add_mem (chartRing.mul_mem hP (vertical_mem i)) h) (chartRing.mul_mem hP he)) ?_
  apply fixed
  rw [Derivation.leibniz_inv,δ_ofNat,smul_zero]

end SymmetricSexticResidual.SheetCalculus
