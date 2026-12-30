import HodgeComputer.Constructions.EllipticPoints.ExampleCurve
import HodgeComputer.Constructions.EllipticPoints.Iterated
import HodgeComputer.Constructions.EllipticPoints.Average
import Mathlib.Algebra.BigOperators.Fin

/-!
# A moving point is indispensable in (26)

Use the volume dp/(2q) ∧ dc ∧ dλ, in the order indicated. The fields
below are ℂ(E), ℂ(E)(λ) and ℂ(E)(λ)(c). Removing the simple poles at
c = 0 and λ = 0 would give a rational primitive for p dp/(2q).
-/

noncomputable section
namespace EllipticPoints.ExampleCurve
open RatFunc

abbrev M := RatFunc (RatFunc E)
def p : M := C (C Elliptic.x)
def q : M := C (C Elliptic.y)
def f : M := C (C (Elliptic.x : E) / X) / X
def δ :=
  ![liftD (liftD D 0) 0, coord (RatFunc E), liftD (coord E) 0]

theorem one_point : MovingAt δ f (fun _ : Unit => p) (fun _ => q) := by
  have hq : q ≠ 0 := (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr ny)
  have dp : δ 0 p = 2 * q := by
    change liftD (liftD D 0) 0 (C (C Elliptic.x)) = 2 * C (C Elliptic.y)
    rw [liftD_C, liftD_C, dx, map_mul, map_mul, map_ofNat, map_ofNat]
  refine ⟨fun _ => ?_, fun _ => hq, 0, fun _ => ![C (X : RatFunc E)⁻¹ / X, 0, 0],
    fun _ => ?_, ?_⟩
  · rw [p, q, ← map_pow, ← map_pow, Elliptic.equation]
    simp only [map_add, map_pow, map_one]
  · simp [Fin.sum_univ_three, δ, Derivation.leibniz_div, Derivation.leibniz_inv]
  · simp [pointTerm, Fin.sum_univ_three, dp]
    simp only [f, p, map_div₀]
    field_simp

theorem no_divergence (v : Fin 3 → M) : f ≠ ∑ i, δ i (v i) := by
  intro h
  rw [Fin.sum_univ_three, add_comm (δ 0 _)] at h
  obtain ⟨b,c,he⟩ := remove_variable (liftD D 0) (coord E) (C Elliptic.x / X)
    (v 1) (v 0) (v 2) h
  obtain ⟨u,w,hu⟩ := remove_variable D 0 Elliptic.x c b 0
    (by rw [map_zero, add_zero, add_comm]; exact he)
  exact nonexact u (by simpa using hu.symm)

/-- Exactness on the product, with no zero-point representation even
after extension of the base. -/
theorem indispensable :
    Exact δ f ∧ ∀ (L : Type) [Field L] [CharZero L] [Algebra M L] [FiniteDimensional M L]
      (e : Fin 3 → Derivation ℚ L L),
      (∀ i a, e i (algebraMap M L a) = algebraMap M L (δ i a)) →
      ∀ v : Fin 3 → L, algebraMap M L f ≠ ∑ i, e i (v i) := by
  constructor
  · apply (moving_point_criterion δ f).mpr
    let L : IntermediateField M (AlgebraicClosure M) := ⊥
    choose d hd using fun i => finite_derivation (δ i) L
    exact ⟨L, inferInstance, d, hd, one_point.moving.map _ d hd⟩
  · intro L _ _ _ _ e he v hv
    apply no_divergence (fun i => Algebra.normalizedTrace M L (v i))
    have h := congrArg (Algebra.normalizedTrace M L) hv
    rw [Algebra.normalizedTrace_algebraMap_apply_eq_self, map_sum] at h
    exact h.trans (Finset.sum_congr rfl fun i _ => algebraicTrace_derivation _ _ (he i) (v i))

end EllipticPoints.ExampleCurve
