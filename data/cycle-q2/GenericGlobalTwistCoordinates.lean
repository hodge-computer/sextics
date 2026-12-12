import Proposal.NativeTwistCoordinatesLinear

/-! The original global Laurent coordinates are unchanged by restriction
onto the common torus. Exact declaration extraction, retaining its original
namespace and scalar-independent additive statement. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeGlobalTwistPairing
open AlgebraicGeometry CategoryTheory
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2SeedSectionSheafLocal (moduleRes)
open CycleQ2HodgeTwistTorusChart (globalSections)
open CycleQ2HodgeTwistCech (restrict)
open CycleQ2NativeTwistCoordinatesLinear
variable {R : Type} [CommRing R] [Nontrivial R]
    (φ : CoeffRing →+* R) (h : IsUnit (φ vertexCoefficient))

/-- The original global gluing equivalence restricts to the original torus
coordinate equivalence; its normal form is unchanged by restriction. -/
theorem torusCoordinates_global (n : ℤ) (p : Γ(twist φ n,⊤)) :
    torusCoordinates φ h n (moduleRes (twist φ n) le_top p) =
      restrict (Finset.empty_subset Finset.univ) (globalSections φ h n p) := by
  apply Subtype.ext
  rfl

end CycleQ2NativeGlobalTwistPairing

#print axioms CycleQ2NativeGlobalTwistPairing.torusCoordinates_global
