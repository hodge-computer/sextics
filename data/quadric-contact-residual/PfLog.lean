import Proposal.PfScale
import Proposal.PfChartSignal

/-! # The logarithmic gradient ideal at the diagonal point -/
set_option autoImplicit false
namespace PfaffianCurrent.Compare
open MvPolynomial Pivot DoubleOctic.Directions Power.Eight
open PfaffianCurrent.Separation.Presentation
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
variable (K : Type) [CommRing K]

def factors : Fin 8 → Poly K := ![1,X 1,1,1,X 4,1,1,1]
def gradient (i : Fin 6) : Poly K := factors K i.castSucc.castSucc * (X i)^5
def ideal : Ideal (Poly K) := Ideal.span (Set.range (gradient K))

theorem product_factors : ∏ i, factors K i = pivot K := by
  simp [factors, Fin.prod_univ_succ, pivot]

theorem factor_power (i : Fin 6) : factors K i.castSucc.castSucc = X i ^ extra i := by
  fin_cases i <;> simp [factors, extra]

theorem gradient_power (i : Fin 6) : gradient K i = X i ^ (extra i + 5) := by
  rw [gradient, factor_power, pow_add]

variable {K} (d e : Diff K)
def logD := rescale (eight d e) (factors K)

theorem log_apply (i : Fin 8) (p : Poly K) :
    logD d e i p = factors K i * eight d e i p := rfl

theorem log_pivot (i : Fin 8) : pivot K ∣ logD d e i (pivot K) := by
  rw [log_apply]
  cases i using Fin.lastCases with
  | last => rw [eight_second]; simp [pivot, Derivation.leibniz]
  | cast j =>
    cases j using Fin.lastCases with
    | last => rw [eight_first]; simp [pivot, Derivation.leibniz]
    | cast k =>
      rw [eight_spatial]
      fin_cases k <;> simp [pivot, factors, Derivation.leibniz, mul_comm]

private theorem vt (d : Diff K) (i : Fin 6) :
    DoubleOctic.Directions.vertical d (term K i) = 0 := by
  rw [term, Derivation.leibniz, vertical_C, Derivation.leibniz_pow, vertical_X]
  simp only [smul_zero, zero_add]
  have hd : d 2 = 0 := by
    rw [show (2 : K) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, zero_add]
  fin_cases i <;> simp [Pivot.diagonal, hd]

theorem log_term (j : Fin 8) (i : Fin 6) :
    logD d e j (term K i) ∈ ideal K := by
  have h : (gradient K i) ∈ ideal K := Ideal.subset_span (Set.mem_range_self i)
  rw [log_apply]
  cases j using Fin.lastCases with
  | last =>
    rw [eight_second]
    simp [vt]
  | cast j =>
    cases j using Fin.lastCases with
    | last =>
      rw [eight_first]
      simp [vt]
    | cast k =>
      rw [eight_spatial]
      by_cases hk : i = k
      · subst k
        convert (ideal K).mul_mem_left (6 * C (Pivot.diagonal K i)) h using 1
        simp [gradient, term, Derivation.leibniz, Derivation.leibniz_pow]
        ring
      · simp [term, Derivation.leibniz, Derivation.leibniz_pow, hk]

theorem log_sum (j : Fin 8) :
    Ideal.Quotient.mk (ideal K) (logD d e j (∑ i, C (Pivot.diagonal K i) * X i ^ 6)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, map_sum]
  exact Ideal.sum_mem _ (fun i _ => log_term d e j i)

variable [CharP K 7] [IsDomain K]
omit [CharP K 7] in
theorem pivot_regular : IsLeftRegular (pivot K) :=
  IsRegular.of_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) |>.left

theorem log_entry (M : Six (Poly K)) (t : K) (ht : M 0 2 * C t = -pivot K)
    (w : K) (hw : w*t = 1) (i : Fin 8) :
    ∃ c, logD d e i (M 0 2) = (c+c) * M 0 2 := by
  obtain ⟨r,hr⟩ := log_pivot d e i
  have hh : (M 0 2) * C t * C w = M 0 2 := by
    rw [mul_assoc, ← map_mul, mul_comm t w, hw, map_one, mul_one]
  have h2 : logD d e i (M 0 2) = M 0 2 * (r - C w * logD d e i (C t)) := by
    have h3 := congrArg (logD d e i) ht
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_neg, hr] at h3
    have hu : IsRightRegular (C (σ := Fin 6) t) := by
      apply (IsRegular.of_ne_zero _).right
      exact fun h => by rw [h, mul_zero] at ht; exact pivot_regular.ne_zero (neg_eq_zero.mp ht.symm)
    apply hu
    change _ * C t = _ * C t
    linear_combination h3 - r * ht + logD d e i (C t) * hh
  obtain ⟨c,hc⟩ : ∃ c : Poly K, c+c = r - C w * logD d e i (C t) := by
    refine ⟨4 * (r - C w * logD d e i (C t)), ?_⟩
    have hh7 : (7 : Poly K) = 0 := CharP.cast_eq_zero _ 7
    linear_combination (r - C w * logD d e i (C t)) * hh7
  exact ⟨c, by rw [hc, h2, mul_comm]⟩

end
end PfaffianCurrent.Compare
