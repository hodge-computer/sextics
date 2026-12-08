import Proposal.GeometricMarkedNativeColumn
import Proposal.GeometricMarkedGermComparison

/-! The traced marked representative on the native projective column.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry
open CycleQ2MarkedGradientCover (Vertex idx point)
open CycleQ2LiteralThreefoldHodgeCech (Threefold RingOn realize)
open CycleQ2MarkedColumnSpread (positive seedCoefficients markedCochain positive_eq markedCochain_eq)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen)
open CycleQ2FiniteInjectiveCech (edgeValue)
attribute [local instance] CycleQ2LiteralThreefoldHodgeCech.complexOn

theorem marked_positive_pullback (u v : Vertex) (huv : u.1 ≤ v.1)
    (O : (threefold coefficients).Opens) (hO : O ≤ coordinateOpen coefficients v.1)
    (W : Threefold.Opens) (hu : W ≤ CycleQ2MarkedGradientCover.patch u)
    (hv : W ≤ CycleQ2MarkedGradientCover.patch v) (hWO : W ≤ markedToProjective ⁻¹ᵁ O) :
    positive u v huv W hu hv = realize W (chartEdge (B := RingOn W) seedCoefficients.toRingHom
      (projectiveCoords v O hO W hWO) 0 (idx u) (idx v)) :=
  (positive_eq u v huv W hu hv).trans (projective_value_pullback u v O hO W hu hv hWO)

/-- The marked cochain uses the same native fiber edge in both orientations. -/
abbrev fixedEdgeComparison (u v : Vertex) :=
  (congrFun (congrFun markedCochain_eq u) v).trans (fixed_projective_column u v)

end CycleQ2RelativeColumn
end
#print axioms CycleQ2RelativeColumn.fixedEdgeComparison
