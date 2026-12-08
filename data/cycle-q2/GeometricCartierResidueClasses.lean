import Proposal.GeometricCartierGraphResidue
import Proposal.GeometricProjectiveMarkedCartierCover

/-! The signed comparison in first sheaf cohomology on the marked surface.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierCommonCover
open AlgebraicGeometry
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2FiniteCechRefinement (commonRefinement_cover)
open CycleQ2LiteralMovingDivisorChern (pivotCover pivotCover_covers)
open CycleQ2ProjectiveCartierSpecialization (markedAtlas)
open CycleQ2ProjectiveMarkedCartierCover (markedAtlas_cover)

theorem closed_cover : iSup closedOpen = ⊤ := by
  apply commonRefinement_cover (fun i => signedInclusion ⁻¹ᵁ markedAtlas i) pivotCover _ pivotCover_covers
  rw [← Scheme.Hom.preimage_iSup, markedAtlas_cover, Scheme.Hom.preimage_top]

end CycleQ2CartierCommonCover

namespace CycleQ2CartierResidueComparison
open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2FiniteInjectiveCech (One IsOneCocycle)
open CycleQ2FiniteCechHOne (cechOneClass restrictOne_closed)
open CycleQ2FiniteCechDescent (mapOne_closed)
open CycleQ2SignedResidueCech (chartEdge)
open CycleQ2GeometricSheafLocalIso (AddSheaf)
open CycleQ2CechTwoToDerived (app)
open CycleQ2CartierCommonCover (closedOpen closed_cover)
open CycleQ2LiteralMovingResidueCurve (curveForms curveResidue)
open CycleQ2LiteralMovingResidueExact (residueComplex)
open CycleQ2LiteralAbelJacobiEvaluationDerived (testCover evaluatedTest evaluatedTest_closed)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2SeedSectionAffineInjective (ChartRegular)

private theorem chart_image_closed {X Y : TopCat.{0}} (f : X ⟶ Y) (F : AddSheaf X) (Q : AddSheaf Y)
    (J : (TopCat.Sheaf.pushforward AddCommGrpCat f).obj F ⟶ Q) {ι κ : Type}
    (T : κ → Opens X) (c : One F T) (hc : IsOneCocycle F T c)
    (U : ι → Opens Y) (a : ι → κ) (ha : ∀ i, (Opens.map f).obj (U i) ≤ T (a i)) :
    IsOneCocycle Q U (fun i j => app J _ (chartEdge f F T c U a ha i j)) := by
  let d : One ((TopCat.Sheaf.pushforward AddCommGrpCat f).obj F) U := chartEdge f F T c U a ha
  have h := restrictOne_closed T (fun i => (Opens.map f).obj (U i)) a ha c hc
  apply mapOne_closed U J d
  intro i j k W hi hj hk
  exact h i j k ((Opens.map f).obj W) (fun _ hx => hi hx) (fun _ hx => hj hx) (fun _ hx => hk hx)

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) (reg : ∀ i, ChartRegular t i)

theorem signedGraphResidue_closed : IsOneCocycle (residueComplex t).X₃ closedOpen
    (signedGraphResidue t ht V hV reg) := by
  rw [graphResidue_eq_signedNative]
  exact chart_image_closed (curveToSurface t).base (curveForms t) (residueComplex t).X₃ (curveResidue t reg)
    (testCover t V hV) (evaluatedTest t ht V hV) (evaluatedTest_closed t ht V hV)
    closedOpen nativeChart (withinNative t V hV)

local instance (X : TopCat.{0}) : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf X) := HasExt.standard _

/-- On the common cover of the marked surface, the two closed residues have
opposite classes with the chosen sign for the graph numerator. -/
theorem movingResidue_class_eq_neg_graph :
    let m := movingResidue t ht V hV reg
    let g := signedGraphResidue t ht V hV reg
    ∃ (hm : IsOneCocycle _ closedOpen m) (hg : IsOneCocycle _ closedOpen g),
      cechOneClass closedOpen closed_cover m hm = -cechOneClass closedOpen closed_cover g hg := by
  have hg := signedGraphResidue_closed t ht V hV reg
  obtain ⟨hm, he⟩ := CycleQ2MarkedHodgeGauge.class_eq_neg_of_sum closedOpen
    (residuePrimitive t ht V hV reg) closed_cover (movingResidue t ht V hV reg) (signedGraphResidue t ht V hV reg)
    hg (signedResidue_coboundary t ht V hV reg)
  exact ⟨hm, hg, he⟩

end CycleQ2CartierResidueComparison
end
#print axioms CycleQ2CartierResidueComparison.movingResidue_class_eq_neg_graph
