import Proposal.GenericTwistTorusChart
import Proposal.GeometricHodgeTwistCoordinates

/-! Derived ordinary vanishing retained above the pure original torus sections. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2HodgeTwistTorusChart

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient coordinateOpen)
open CycleQ2HodgeThreefoldTwist (twist chartFrame chartFrame_transition)
open CycleQ2HodgeTwistMonomials (evaluate evaluate_change)
open CycleQ2HodgeTwistRatios (transition)
open CycleQ2HodgeTwistCubicFaces (twistCoordinates)
open CycleQ2HodgeTwistCoordinates (Chart read HasLaurentSections)
open CycleQ2HodgeTwistCech (Vertex NormalForm sections restrict)
open CycleQ2GeometricSheafLocalIso (res res_self)
open CycleQ2GeometricModuleLocalIso (addSheaf)
open CycleQ2HodgeTwistAnchor (torus torus_le torus_le_face commonCoefficient face_frame_evaluation)

local instance (X : TopCat.{0}) : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf X) := HasExt.standard _

variable {R : Type} [CommRing R] [Nontrivial R] (φ : CoeffRing →+* R)
  (h : IsUnit (φ vertexCoefficient)) (k : ℤ)

include h in
/-- Both intermediate cohomology groups of every integral twist vanish on the actual threefold. -/
theorem ordinary_vanishing :
    Subsingleton ((F φ k).H 1) ∧ Subsingleton ((F φ k).H 2) := by
  have ha (S : Finset Vertex) (i : Vertex) (hi : i ∈ S) :
      IsAffineOpen (S.inf (coordinateOpen φ)) := by
    rw [← CycleQ2HodgeTwistFaces.face_inf φ i S hi]
    exact CycleQ2HodgeTwistFaces.face_affine φ i _
  apply CycleQ2HodgeTwistCoordinates.ordinary_vanishing (nativeLaurentSections φ h k)
    (CycleQ2GeometricHodgeThreefold.coordinateOpens_cover φ h)
  · intro i
    simpa using ha {i} i (by simp)
  · intro i j
    simpa using ha {i,j} i (by simp)
  · intro i
    refine { app := fun V hV => (chartFrame φ k i V hV).toAddEquiv, naturality := ?_ }
    intro V W hW hV s
    exact (CycleQ2HodgeAtlasLine.coordinate_restrict (CycleQ2HodgeThreefoldTwist.cocycle φ k) i hV hW s).symm

end CycleQ2HodgeTwistTorusChart

#print axioms CycleQ2HodgeTwistTorusChart.ordinary_vanishing
