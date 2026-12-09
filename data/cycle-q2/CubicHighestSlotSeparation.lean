import Proposal.CubicHighestSlotAlgebra
import Proposal.GeometricHodgeTwistTorus

/-!
# Highest-slot separation in the actual localized monic cubic

SOURCE-ONLY: the native binding has not yet been elaborated or kernel checked.

The underlying algebra is in the small Mathlib-only CubicHighestSlotAlgebra
module. These declarations instantiate its concrete b.coord 2 coefficient
with the original native topCoefficient and original localized power basis.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2TorusCubicTrace

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)

variable {R : Type} [CommRing R] [Nontrivial R]
    (φ : CoeffRing →+* R) (i : Fin 4) (h : IsUnit (φ vertexCoefficient))
    (S : Finset (Fin 3))

/-- Highest-slot separation in the original moving localized cubic. -/
theorem native_top_complementaryPower (x : Cubic φ i h S) (j : Fin 3)
    (hx : ∀ l : Fin 3, j.val < l.val → (powerBasis φ i h S).repr x l = 0) :
    topCoefficient φ i h S ((root φ i h S)^(2 - j.val) * x) =
      (powerBasis φ i h S).repr x j :=
  CycleQ2CubicHighestSlotSeparation.top_complementaryPower
    (powerBasis φ i h S) (root φ i h S) (powerBasis_apply φ i h S) x j hx

theorem native_top_scalar_complementaryPower (a : Coefficients (R := R) S)
    (x : Cubic φ i h S) (j : Fin 3)
    (hx : ∀ l : Fin 3, j.val < l.val → (powerBasis φ i h S).repr x l = 0) :
    topCoefficient φ i h S
        ((algebraMap (Coefficients (R := R) S) (Cubic φ i h S) a *
          (root φ i h S)^(2 - j.val)) * x) =
      a * (powerBasis φ i h S).repr x j :=
  CycleQ2CubicHighestSlotSeparation.top_scalar_complementaryPower
    (powerBasis φ i h S) (root φ i h S) (powerBasis_apply φ i h S) a x j hx

end CycleQ2TorusCubicTrace

#print axioms CycleQ2TorusCubicTrace.native_top_complementaryPower
