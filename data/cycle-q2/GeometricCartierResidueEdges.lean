import Proposal.GeometricCartierAffineResidueComparison
import Proposal.GeometricCartierResidueClasses
import Proposal.GeometricCartierAffineEdgeDescent

/-! Identification of the moving cochain by its original divided poles, and the
signed graph comparison on every framed affine overlap. Prepared for fqlx with
OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierResidueComparison
open CategoryTheory AlgebraicGeometry
open CycleQ2CartierCommonCover (Index closedOpen graphResidue)
open CycleQ2FirstOrderSurface (firstOrderSurface)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2CartierFaceEvaluation (overlap)
open CycleQ2CartierMovingPoles (poleOn)
open CycleQ2LiteralMovingResidueExact (residueComplex)
open CycleQ2SeedSectionDivisorTransitions (FrameData)
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2CechTwoToDerived (app)
open CycleQ2FiniteInjectiveCech (One edgeValue)
open CycleQ2GeometricSheafLocalIso (res)
variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) (reg : ∀ a, ChartRegular t a)

section Affine
variable (α : Fin 3 → Index) {O : firstOrderSurface.Opens} (hO : IsAffineOpen O)
  (h : O ≤ overlap (movingCharts α)) (f : FrameData (fiberOpen O)) (a k : Fin 3)
  (ha : fiberOpen O ≤ closedOpen (α a)) (hk : fiberOpen O ≤ closedOpen (α k))

/-- On every framed affine pair the quotient of the divided pole plus the signed
graph coefficient is the difference of the two restricted vertex sections. -/
theorem poleOn_add_graph :
    app (residueComplex t).g (fiberOpen O) (poleOn (movingCharts α) hO h t reg f a k) +
        graphResidue t reg ht V hV (α a) (α k) (fiberOpen O) ha hk =
      res (residueComplex t).X₃ ha (vertexSections t ht V hV reg (α a)) -
        res (residueComplex t).X₃ hk (vertexSections t ht V hV reg (α k)) := by
  rw [CycleQ2CartierCommonCover.graphResidue_native]
  exact poleOn_add_nativeTest t ht V hV α h a k ha hk reg hO f

theorem movingResidue_on_affine :
    edgeValue (residueComplex t).X₃ closedOpen (movingResidue t ht V hV reg) (α a) (α k) _ ha hk =
      app (residueComplex t).g _ (poleOn (movingCharts α) hO h t reg f a k) :=
  affineMovingResidue t ht V hV α h a k ha hk reg hO f

end Affine

/-- The actual divided poles determine the global overlap sections uniquely.
Any difference would survive on an affine open, where either endpoint
provides a native Cartier frame. -/
theorem movingResidue_unique (c : One (residueComplex t).X₃ closedOpen)
    (local_poles : ∀ (α : Fin 3 → Index) {O : firstOrderSurface.Opens} (hO : IsAffineOpen O)
      (h : O ≤ overlap (fun l => (α l).1)) (f : FrameData (signedInclusion ⁻¹ᵁ O)) (a k : Fin 3)
      (ha : signedInclusion ⁻¹ᵁ O ≤ closedOpen (α a)) (hk : signedInclusion ⁻¹ᵁ O ≤ closedOpen (α k)),
      edgeValue _ closedOpen c (α a) (α k) _ ha hk =
        app (residueComplex t).g _ (poleOn (fun l => (α l).1) hO h t reg f a k)) :
    c = movingResidue t ht V hV reg := by
  refine CycleQ2CartierAffineEdgeDescent.detectFramedTriples (F := (residueComplex t).X₃)
    signedInclusion CycleQ2CartierMarkedSurfaceFiber.signed_homeomorph
    CycleQ2ProjectiveCartierSpecialization.markedAtlas CycleQ2LiteralMovingDivisorChern.pivotCover
    closedOpen CycleQ2CartierCommonCover.closedOpen.eq_def (fun α => overlap (fun k => (α k).1))
    (fun α => CycleQ2CartierFaceEvaluation.overlap.eq_def _) FrameData CycleQ2LiteralMovingDivisorChern.frameAt
    c (movingResidue t ht V hV reg) ?_
  intro α O hO h f a k ha hk
  exact (local_poles α hO h f a k ha hk).trans (movingResidue_on_affine t ht V hV reg α hO h f a k ha hk).symm

end CycleQ2CartierResidueComparison
end
#print axioms CycleQ2CartierResidueComparison.poleOn_add_graph
#print axioms CycleQ2CartierResidueComparison.movingResidue_unique
