import HodgeComputer.Constructions.EllipticPoints.Criterion
import HodgeComputer.Constructions.EllipticPoints.CubicDegree

/-!
# Differential pullback from the elliptic field

The action on the two elliptic coordinates and the parameter field
determines the action on arbitrary rational functions. In particular these
tests apply to an arbitrary primitive, even one with moving poles.
-/

noncomputable section
namespace EllipticPoints
open Elliptic MarkingTrace
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω]

/-- The chain rule for rational functions, including a variable multiplier. -/
private theorem chain (j : RatFunc K →+* Ω)
    (D : Derivation ℚ (RatFunc K) (RatFunc K)) (E : Derivation ℚ Ω Ω) (c : Ω)
    (hC : ∀ a, E (j (RatFunc.C a)) = c * j (D (RatFunc.C a)))
    (hX : E (j RatFunc.X) = c * j (D RatFunc.X)) (u : RatFunc K) :
    E (j u) = c * j (D u) := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul] at *
    simpa using derivation_intertwines j 0 E (by simpa using hC) (by simpa using hX) u
  have h := derivation_intertwines j D (c⁻¹ • E)
    (fun a => by rw [smul_apply, smul_eq_mul, hC, inv_mul_cancel_left₀ hc])
    (by rw [smul_apply, smul_eq_mul, hX, inv_mul_cancel_left₀ hc]) u
  rw [smul_apply, smul_eq_mul] at h
  rw [← h, mul_inv_cancel_left₀ hc]

private theorem on_field (j : Elliptic K →+* Ω) (D : Derivation ℚ (Elliptic K) (Elliptic K))
    (E : Derivation ℚ Ω Ω)
    (hy : E (j y) = j (D y))
    (h : ∀ u, E (j (algebraMap (RatFunc K) (Elliptic K) u)) =
      j (D (algebraMap (RatFunc K) (Elliptic K) u))) (v : Elliptic K) :
    E (j v) = j (D v) := by
  rw [coordinates v]
  simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul, h, hy]

variable {I : Type} (d : I → Derivation ℚ K K)
  (j : Elliptic K →+* Ω) (E : Derivation ℚ Ω Ω)

theorem along_vertical (hx : E (j x) = 2 * j y) (hy : E (j y) = 3 * (j x)^2)
    (hc : ∀ a, E (j (scalar a)) = 0) (u : Elliptic K) :
    E (j u) = j (vertical (coord K) (canonical d).x u) := by
  apply on_field
  · rw [vertical_y, map_mul, map_pow, map_ofNat, hy]
  intro v
  rw [vertical_scalar, map_mul, map_mul, map_ofNat]
  exact chain (j.comp (algebraMap (RatFunc K) (Elliptic K))) (coord K) E (2 * j y)
    (fun a => by rw [(canonical d).c, map_zero, mul_zero]; exact hc a)
    (by rw [(canonical d).x, map_one, mul_one]; exact hx) v

theorem along_horizontal (i : I) (hx : E (j x) = 0) (hy : E (j y) = 0)
    (hc : ∀ a, E (j (scalar a)) = j (scalar (d i a))) (u : Elliptic K) :
    E (j u) = j (horizontal (base d i) ((canonical d).bx i) u) := by
  apply on_field
  · rw [horizontal_y, map_zero, hy]
  intro v
  rw [horizontal_scalar]
  exact derivation_intertwines (j.comp (algebraMap (RatFunc K) (Elliptic K))) (base d i) E
    (fun a => by rw [(canonical d).bc]; exact hc a)
    (by rw [(canonical d).bx, map_zero]; exact hx) v

end EllipticPoints
