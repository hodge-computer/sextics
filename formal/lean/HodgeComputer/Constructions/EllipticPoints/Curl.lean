import HodgeComputer.Constructions.EllipticPoints.MarkingTrace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# A curl correction for the full-degree fibre

The simple contribution at t = 0 in §8 of Diamond and Burns can be removed
before taking traces. The potential k u / (t z⁵) uses the parameter k with
partial derivatives 0 and 1. Subtracting its curl preserves the divergence.
When the constant coefficient of the cubic is fixed, differentiating the
cubic produces a factor t, so the corrected terms have polynomial numerators.
-/

noncomputable section
namespace EllipticPoints
open Polynomial
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω]
local notation "ι" => algebraMap K Ω

/-- The parameter derivative of the cubic, divided by t. -/
private def slopePoly (d : Derivation ℚ K K) (A b c : K) : K[X] :=
  C (d A) * X^2 + C (d b) * X + C (d c)

private def correctionPoly (d : Derivation ℚ K K) (A b c k u : K) : K[X] :=
  C (5/6 * (k*u)) * slopePoly d A b c

private theorem potential (d : Derivation ℚ K K) (δ : Derivation ℚ Ω Ω)
    (compat : ∀ x, δ (ι x) = ι (d x)) {A b c D : K} {t z : Ω}
    (hz6 : z^6 = MarkingTrace.P (ι A) (ι b) (ι c) (ι D) t)
    (ht : t ≠ 0) (hz : z ≠ 0) (ht' : δ t = 0) (hD : δ (ι D) = 0)
    (k u : K) (hu : d u = 0) :
    δ (ι (k*u) / t / z^5) =
      (ι (d k) * ι u / t - aeval t (correctionPoly d A b c k u) / z^6) / z^5 := by
  have hz' : δ z = t * aeval t (slopePoly d A b c) / (6 * z^5) := by
    have h := congrArg δ hz6
    rw [MarkingTrace.P, map_add, hD] at h
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, ht', compat, mul_zero, add_zero] at h
    norm_num at h
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))]
    simp only [slopePoly, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination h
  have hk : δ (ι (k*u)) = ι (d k) * ι u := by
    rw [compat, Derivation.leibniz, hu, smul_zero, zero_add, smul_eq_mul, map_mul, mul_comm]
  rw [Derivation.leibniz_div, Derivation.leibniz_div, hk]
  simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    ht', hz', correctionPoly, map_mul, aeval_C, map_div₀, map_ofNat]
  field_simp
  ring

/-- Subtract a curl in the first two base coordinates. The replacement
has no explicit t denominator. -/
theorem curl (dK : Fin 3 → Derivation ℚ K K) (B : Fin 3 → Derivation ℚ Ω Ω)
    (comm : Function.Commute (B 0) (B 1)) (compat : ∀ j x, B j (ι x) = ι (dK j x))
    {A b c D : K} {t z : Ω} (hz6 : z^6 = MarkingTrace.P (ι A) (ι b) (ι c) (ι D) t)
    (ht : t ≠ 0) (hz : z ≠ 0) (ht0 : B 0 t = 0) (ht1 : B 1 t = 0)
    (hD0 : B 0 (ι D) = 0) (hD1 : B 1 (ι D) = 0) {k u : K}
    (hk0 : dK 0 k = 0) (hk1 : dK 1 k = 1) (hu0 : dK 0 u = 0) (hu1 : dK 1 u = 0)
    (W : Fin 3 → Ω) :
    ∃ N : Fin 3 → K[X],
      (∑ j, B j ((W j + (if j = 0 then ι u / t else 0)) / z^5)) =
        ∑ j, B j ((W j + aeval t (N j) / z^6) / z^5) := by
  let p := ι (k*u) / t / z^5
  let N (j : Fin 3) := correctionPoly (dK j) A b c k u
  have e0 : (W 0 + aeval t (N 1) / z^6) / z^5 =
      (W 0 + ι u / t) / z^5 - B 1 p := by
    rw [show B 1 p = _ from potential _ _ (compat 1) hz6 ht hz ht1 hD1 k u hu1,
      hk1, map_one, one_mul]
    unfold N
    ring
  have e1 : (W 1 + aeval t (-N 0) / z^6) / z^5 = W 1 / z^5 + B 0 p := by
    rw [show B 0 p = _ from potential _ _ (compat 0) hz6 ht hz ht0 hD0 k u hu0,
      hk0, map_zero, map_neg]
    unfold N
    ring
  refine ⟨![N 1, -N 0, 0], ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    show ![N 1, -N 0, 0] (2 : Fin 3) = 0 from rfl, e0, e1, map_zero, zero_div, add_zero, ite_true,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false,
    map_sub, map_add, comm p]
  ring

end EllipticPoints
