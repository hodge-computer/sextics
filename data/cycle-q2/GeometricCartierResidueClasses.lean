import Proposal.GeometricCartierGraphResidue
import Proposal.GeometricProjectiveMarkedCartierCover
import Proposal.GeometricClosedEmbeddingCechOne
import Proposal.GeometricMarkedProjectiveTest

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

open CycleQ2ClosedEmbeddingCohomology (pushHEquiv)
open CycleQ2FiniteCechOrbitPullback (cover cover_top)
open CycleQ2FiniteCechHOne (cechOneClass_naturality cechOneClass_refinement)
open CycleQ2FiniteCechRefinement (restrictOne)
open CycleQ2LiteralAbelJacobiEvaluationDerived (timeHodge testEvaluation_class testCover_top)
open CycleQ2LiteralAbelJacobiQPullbackDerived (qHodge)
open CycleQ2MarkedGradientCover (projectiveTestClass projectiveTestClass_eq)

/-- Refine the curve cocycle to the preimages of the ambient opens, push it
along the closed embedding and apply adjunction on each overlap. -/
private theorem chart_image_class {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f)
    (F : AddSheaf X) (Q : AddSheaf Y) (J : (TopCat.Sheaf.pushforward AddCommGrpCat f).obj F ⟶ Q)
    {ι κ : Type} [Fintype ι] [Fintype κ] (T : κ → Opens X) (hT : iSup T = ⊤)
    (c : One F T) (hc : IsOneCocycle F T c)
    (U : ι → Opens Y) (hU : iSup U = ⊤) (a : ι → κ) (ha : ∀ i, (Opens.map f).obj (U i) ≤ T (a i)) :
    (pushHEquiv f hf F 1 (cechOneClass T hT c hc)).comp (CategoryTheory.Abelian.Ext.mk₀ J) (add_zero 1) =
      cechOneClass U hU (fun i j => app J _ (chartEdge f F T c U a ha i j))
        (chart_image_closed f F Q J T c hc U a ha) := by
  let V := cover f U
  let d := restrictOne T V a ha c
  have hd := restrictOne_closed T V a ha c hc
  have hs : IsOneCocycle ((TopCat.Sheaf.pushforward AddCommGrpCat f).obj F) U d := by
    intro i j k W hi hj hk
    exact hd i j k ((Opens.map f).obj W) (fun _ hx => hi hx) (fun _ hx => hj hx) (fun _ hx => hk hx)
  rw [← cechOneClass_refinement T V a ha hT (cover_top f U hU) c hc,
    CycleQ2ClosedEmbeddingCechTwo.pushHEquiv_cechOneClass f hf U hU d hd hs,
    cechOneClass_naturality U hU J d hs]
  rfl

private theorem same_one_class {X : TopCat.{0}} (F : AddSheaf X) {ι : Type} [Fintype ι]
    (U : ι → Opens X) (hU : iSup U = ⊤) {a b : One F U} (ha : IsOneCocycle F U a) (h : a = b) :
    cechOneClass U hU a ha = cechOneClass U hU b (h ▸ ha) := by
  subst b
  rfl

/-- The signed graph class is the marked projective column, evaluated on
the curve tangent and then carried to the surface by residue adjunction. -/
theorem signedGraphResidue_class_eq_marked_column :
    cechOneClass closedOpen closed_cover (signedGraphResidue t ht V hV reg)
        (signedGraphResidue_closed t ht V hV reg) =
      (pushHEquiv (curveToSurface t).base (curveToSurface t).isClosedEmbedding (curveForms t) 1
        (timeHodge t ht V hV (qHodge V t projectiveTestClass))).comp
          (CategoryTheory.Abelian.Ext.mk₀ (curveResidue t reg)) (add_zero 1) := by
  rw [projectiveTestClass_eq, testEvaluation_class]
  have he := chart_image_class (curveToSurface t).base (curveToSurface t).isClosedEmbedding
    (curveForms t) (residueComplex t).X₃ (curveResidue t reg) (testCover t V hV) (testCover_top t V hV)
    (evaluatedTest t ht V hV) (evaluatedTest_closed t ht V hV) closedOpen closed_cover
    nativeChart (withinNative t V hV)
  exact (same_one_class (residueComplex t).X₃ closedOpen closed_cover
    (signedGraphResidue_closed t ht V hV reg) (graphResidue_eq_signedNative t ht V hV reg)).trans he.symm

/-- The original moving residue has the opposite of the adjunction image
of the marked projective column in surface cohomology. -/
theorem movingResidue_class_eq_neg_marked_column :
    ∃ hm : IsOneCocycle _ closedOpen (movingResidue t ht V hV reg),
      cechOneClass closedOpen closed_cover (movingResidue t ht V hV reg) hm =
        -(pushHEquiv (curveToSurface t).base (curveToSurface t).isClosedEmbedding (curveForms t) 1
          (timeHodge t ht V hV (qHodge V t projectiveTestClass))).comp
            (CategoryTheory.Abelian.Ext.mk₀ (curveResidue t reg)) (add_zero 1) := by
  obtain ⟨hm, _, he⟩ := movingResidue_class_eq_neg_graph t ht V hV reg
  exact ⟨hm, he.trans (congrArg Neg.neg (signedGraphResidue_class_eq_marked_column t ht V hV reg))⟩

end CycleQ2CartierResidueComparison
end
#print axioms CycleQ2CartierResidueComparison.movingResidue_class_eq_neg_graph

#print axioms CycleQ2CartierResidueComparison.movingResidue_class_eq_neg_marked_column
