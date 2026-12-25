import Proposal.PfLog
import Proposal.PfChartTransfer

/-! # The marked coefficient of the Pfaffian current -/
set_option autoImplicit false
namespace PfaffianCurrent.Compare
open MvPolynomial Pivot DoubleOctic.Homotopy Power.Eight
open PfaffianCurrent.Separation.Presentation
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {K : Type} [CommRing K]

theorem cutoff (W : Poly K) (h : W ∈ ideal K) :
    (pivot K ^ 24 * W).coeff target = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  rw [Finset.mul_sum, coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [gradient_power]
  apply cut_coeff i 24 (extra i + 5) _ _ (by fin_cases i <;> decide +kernel)
  exact mul_dvd_mul (dvd_refl _) (dvd_mul_left _ _)

theorem keep (U V : Poly K)
    (h : Ideal.Quotient.mk (ideal K) (pivot K ^ 4 * U) =
      Ideal.Quotient.mk (ideal K) ((720 : Poly K) * V)) :
    U.coeff Pivot.mark = 720 * (pivot K ^ 24 * V).coeff target := by
  have h0 := cutoff _ (Ideal.Quotient.eq_zero_iff_mem.mp (show
    Ideal.Quotient.mk (ideal K) (pivot K ^ 4 * U - 720 * V) = 0 by rw [map_sub,h,sub_self]))
  have hc : target = (28 : ℕ) • extra + Pivot.mark := by
    ext i
    fin_cases i <;> decide +kernel
  rw [mul_sub, ← mul_assoc, ← pow_add, show 24+4 = 28 by rfl, mul_left_comm _ 720,
    ← coeffAddMonoidHom_apply, map_sub, sub_eq_zero] at h0
  have h720 : (720 : Poly K) = C (720 : K) := by rw [map_ofNat]
  rw [pivot_power 28, hc, coeffAddMonoidHom_apply, coeff_monomial_mul, one_mul, h720,
    coeffAddMonoidHom_apply, coeff_C_mul] at h0
  rwa [hc]

variable [CharP K 7] [IsDomain K]
variable (d e : Diff K) (M : Six (Poly K)) (t : K) (u v : Poly K)

def jacobian := (jac (eight d e) (schur M (pivot K) (C t) u v)).det

set_option maxRecDepth 4096 in
theorem schur_compare (h : skew M = M) (ht : M 0 2 * C t = -pivot K)
    (c : K) (hc : c*t = 1)
    (hf : pf M + u*v = ∑ i, C (Pivot.diagonal K i) * X i ^ 6) :
    pivot K ^ 24 ∣ jacobian d e M t u v ∧
      (theta (eight d e) M (padj M) u v).coeff Pivot.mark =
        720 * (jacobian d e M t u v).coeff target := by
  have hn : IsLeftRegular (M 0 2) := (IsRegular.of_ne_zero (fun hh => by
    rw [hh, zero_mul] at ht
    exact pivot_regular.ne_zero (neg_eq_zero.mp ht.symm))).left
  choose w hw using log_entry d e M t ht c hc
  let Z := (Four.columns (residual M (logD d e) w) (fun i => logD d e i u)
    (fun i => logD d e i v)).det
  let V := -(C t)^3 * Z
  have hj : jacobian d e M t u v = pivot K ^ 24 * V := by
    apply pivot_regular
    change pivot K * _ = pivot K * _
    have sc := scale_jac (eight d e) (factors K) (schur M (pivot K) (C t) u v)
    rw [product_factors] at sc
    refine sc.symm.trans ?_
    refine (schur_jac (logD d e) M (pivot K) (C t) u v ht hn w hw).trans ?_
    unfold V Z
    ring
  rw [hj]
  refine ⟨dvd_mul_right _ _, keep _ V ?_⟩
  have ht' := marked M h (logD d e) w hw (Ideal.Quotient.mk (ideal K)) u v hn
    (by rw [hf]; exact log_sum d e)
  have he : (C t)^3 * (M 0 2)^3 = -(pivot K)^3 := by
    rw [← mul_pow, mul_comm, ht]
    ring
  erw [show logD d e = rescale (eight d e) (factors K) from rfl, scale_theta (eight d e) (factors K) M (padj M) u v, product_factors] at ht'
  let φ := Ideal.Quotient.mk (ideal K)
  calc
    _ = φ ((-(C t)^3) * ((M 0 2)^3 * (pivot K * theta (eight d e) M (padj M) u v))) := by
      apply congrArg φ
      rw [← mul_assoc, neg_mul, he, neg_neg]
      ring
    _ = φ (-(C t)^3 * (720 * Z)) := by rw [map_mul, map_mul φ _ (720*Z)]; exact congrArg (φ (-(C t)^3) * ·) ht'
    _ = _ := by unfold V; rw [mul_left_comm]
end
end PfaffianCurrent.Compare
