import Proposal.GeometricMarkedGraphCochain
import Proposal.GeometricCartierNativeResidueVertices
import Proposal.GeometricProjectiveMarkedCartierCover
import Proposal.GeometricClosedEmbeddingCechOne
import Proposal.GeometricMarkedProjectiveTest
import Proposal.GeometricLiteralThreefoldCurvePairing
import Proposal.GeometricLiteralThreefoldSurfaceAdjunction

/-!
# The marked coefficient of the signed graph residue

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-! The graph-numerator cochain in the actual marked residue quotient and
its signed comparison with the evaluated projective edge.
-/
noncomputable section
namespace CycleQ2CartierCommonCover
open CategoryTheory AlgebraicGeometry
open CycleQ2LiteralMovingResidueCurve (curveForms curveResidue)
open CycleQ2LiteralMovingResidueExact (residueComplex)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2LiteralNativeGaugeSections
open CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralThreefoldCurveEvaluationRefinement
open CycleQ2LiteralThreefoldSurfaceTestLifts (chartIndex)
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2InjectiveCech (Sections)
open CycleQ2CechTwoToDerived (app)
open CycleQ2FiniteInjectiveCech (edgeValue)
open CycleQ2MarkedGysinNumerator.ProjectiveEdge (numeratorCochain numerator_cochain_eq)
open CycleQ2LiteralAbelJacobiEvaluationDerived (testCover evaluatedTest)
private abbrev S := CycleQ2LiteralNativeDifferentialSections.Surface
private abbrev original (i : Index) := i.2.1
private theorem withinNative (i : Index) : closedOpen i ≤ cover (original i) :=
  inf_le_right.trans inf_le_left
variable (t : Fin 3 → ℂ) (reg : ∀ i, ChartRegular t i) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
private abbrev curveSub {U W : S.Opens} (h : W ≤ U) := (curveToSurface t).preimage_mono h
private abbrev curveWithin (i : Index) (W : S.Opens) (hi : W ≤ closedOpen i) :=
  (curveSub t (hi.trans (withinNative i))).trans (vertex_le_test t V hV (original i))

/-- The coefficient obtained directly from the moving graph numerator, with adjunction
taken on the actual closed surface overlap. -/
def graphOn (a b : CycleQ2LiteralProjectiveIntersections.Vertex) (W : S.Opens)
    (ha : W ≤ cover a) (hb : W ≤ cover b) : Sections (residueComplex t).X₃ W :=
  app (curveResidue t reg) W (edgeValue (curveForms t) (vertexOpen t) (numeratorCochain t V hV ht)
    a b ((curveToSurface t) ⁻¹ᵁ W) (curveSub t ha) (curveSub t hb))

/-- Adjunction of the computed native graph numerator on the common cover. -/
def graphResidue (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    Sections (residueComplex t).X₃ W :=
  graphOn t reg ht V hV (original i) (original j) W (hi.trans (withinNative i)) (hj.trans (withinNative j))

/-- On the marked vertex opens the original graph numerator has the native test residue. -/
theorem graphResidue_vertex (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    graphResidue t reg ht V hV i j W hi hj = app (curveResidue t reg) W
      (edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) (original i) (original j) ((curveToSurface t) ⁻¹ᵁ W)
        (curveSub t (hi.trans (withinNative i))) (curveSub t (hj.trans (withinNative j)))) :=
  congrArg (app (curveResidue t reg) W) (congrArg (fun c => edgeValue (curveForms t) (vertexOpen t) c
    (original i) (original j) ((curveToSurface t) ⁻¹ᵁ W) (curveSub t (hi.trans (withinNative i)))
      (curveSub t (hj.trans (withinNative j)))) (numerator_cochain_eq t V hV ht))

/-- The edge obtained from the graph numerator, in the evaluated native test
charts on this surface overlap. -/
theorem graphResidue_native (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    graphResidue t reg ht V hV i j W hi hj = app (curveResidue t reg) W
      (edgeValue (curveForms t) (testCover t V hV) (evaluatedTest t ht V hV) (chartIndex (original i))
        (chartIndex (original j)) ((curveToSurface t) ⁻¹ᵁ W) (curveWithin t V hV i W hi) (curveWithin t V hV j W hj)) := by
  let Z := (curveToSurface t) ⁻¹ᵁ W
  let hu := curveSub t (hi.trans (withinNative i))
  let hv := curveSub t (hj.trans (withinNative j))
  exact (graphResidue_vertex t reg ht V hV i j W hi hj).trans (congrArg (app (curveResidue t reg) W)
    (nativeTest_edge t V hV ht (original i) (original j) Z hu hv))

open CycleQ2LiteralMovingDivisorChern (pivotCover)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2ProjectiveCartierSpecialization (markedAtlas)

private theorem mixed_bound {M N L : Type} [SemilatticeInf L] (A : M → L) (B : N → L) (U : M × N → L)
    (e : ∀ i, U i = A i.1 ⊓ B i.2) (i j : M × N) (W : L) (hi : W ≤ U i) (hj : W ≤ U j) : W ≤ U (i.1, j.2) :=
  (le_inf ((hi.trans (e i).le).trans inf_le_left) ((hj.trans (e j).le).trans inf_le_right)).trans (e (i.1, j.2)).ge

private theorem within_mixed (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    W ≤ closedOpen (i.1, j.2) :=
  mixed_bound (fun m => signedInclusion ⁻¹ᵁ markedAtlas m) pivotCover closedOpen
    CycleQ2CartierCommonCover.closedOpen.eq_def i j W hi hj

private theorem graph_same_native (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i)
    (hj : W ≤ closedOpen j) (hk : W ≤ closedOpen (i.1, j.2)) :
    graphResidue t reg ht V hV i (i.1, j.2) W hi hk = graphResidue t reg ht V hV i j W hi hj :=
  (CycleQ2CartierCommonCover.graphResidue.eq_def t reg ht V hV i (i.1, j.2) W hi hk).trans
    (CycleQ2CartierCommonCover.graphResidue.eq_def t reg ht V hV i j W hi hj).symm

/-- Keep the native endpoints and replace the second moving chart by the first.
The graph residue has the same value on the same open. -/
theorem same_moving_of_graph_nonzero (h : ∃ i j W hi hj, graphResidue t reg ht V hV i j W hi hj ≠ 0) :
    ∃ (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j),
      i.1 = j.1 ∧ graphResidue t reg ht V hV i j W hi hj ≠ 0 := by
  obtain ⟨i, j, W, hi, hj, hn⟩ := h
  let hk := within_mixed i j W hi hj
  exact ⟨i, (i.1, j.2), W, hi, hk, rfl, fun hz => hn ((graph_same_native t reg ht V hV i j W hi hj hk).symm.trans hz)⟩

end CycleQ2CartierCommonCover

namespace CycleQ2CartierResidueComparison
open CycleQ2CartierCommonCover (Index closedOpen graphResidue)
open CycleQ2LiteralMovingResidueCurve (curveResidue)
open CycleQ2LiteralMovingResidueExact (residueComplex)
open CycleQ2CechTwoToDerived (app)
open CycleQ2GeometricSheafLocalIso (res)
open CycleQ2FiniteInjectiveCech (One)
open CycleQ2LiteralNativeDifferentialSections (Surface)
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2SeedSectionAffineInjective (ChartRegular)
variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) (reg : ∀ i, ChartRegular t i)

/-- Adjunction of the negative time-evaluated projective edge plus the signed graph
is the first vertex section minus the second on every common subopen. -/
theorem evaluatedProjective_add_graph (i j : Index) (W : Surface.Opens)
    (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    (show CycleQ2InjectiveCech.Sections (residueComplex t).X₃ W from
      -app (curveResidue t reg) W (evaluatedProjective t ht V hV i j W hi hj)) +
        graphResidue t reg ht V hV i j W hi hj =
      res (residueComplex t).X₃ hi (vertexSections t ht V hV reg i) -
        res (residueComplex t).X₃ hj (vertexSections t ht V hV reg j) := by
  rw [CycleQ2CartierCommonCover.graphResidue_native]
  exact evaluated_native_sum t ht V hV reg i j W hi hj

/-- The graph numerator as a one-cochain on the common surface cover. -/
def signedGraphResidue : One (residueComplex t).X₃ closedOpen :=
  fun i j => graphResidue t reg ht V hV i j _ inf_le_left inf_le_right

theorem graphResidue_eq_signedNative : signedGraphResidue t ht V hV reg = signedNativeResidue t ht V hV reg := by
  funext i j
  exact CycleQ2CartierCommonCover.graphResidue_native t reg ht V hV i j _ inf_le_left inf_le_right

/-- The sum of the moving and signed graph residues is the Čech differential
of the surface zero-cochain with entries minus the adjunction of the two vertex forms. -/
theorem signedResidue_coboundary :
    movingResidue t ht V hV reg + signedGraphResidue t ht V hV reg =
      CycleQ2MarkedHodgeGauge.correction closedOpen (residuePrimitive t ht V hV reg) :=
  (congrArg (fun g => movingResidue t ht V hV reg + g) (graphResidue_eq_signedNative t ht V hV reg)).trans
    (evaluated_native_coboundary t ht V hV reg)

end CycleQ2CartierResidueComparison
end

/-! The signed comparison in first sheaf cohomology on the marked surface.
-/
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

/-!
## The marked coefficient of the signed graph residue

Evaluate the first projective test class on the marked tangent. The boundary
of the resulting graph residue on the common Cartier cover is the negative
of the moving Chern class paired with the retained cubic. Taking the next
boundary on the threefold gives a nonzero ambient Laurent coefficient.
-/

noncomputable section
namespace CycleQ2MarkedCoefficient

open CategoryTheory AlgebraicGeometry
open CycleQ2CartierResidueComparison CycleQ2CartierCommonCover
open CycleQ2FiniteCechHOne (cechOneClass)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2LiteralAbelJacobiEvaluationDerived (timeHodge)
open CycleQ2LiteralAbelJacobiQPullbackDerived (qHodge)
open CycleQ2MarkedGradientCover (projectiveTestClass projectiveTestClass_eq)
open CycleQ2LiteralThreefoldCurvePairing (signed_class trace_of_signed_class)
open CycleQ2LiteralMovingCurveDifferentialNonzero
open CycleQ2LiteralMovingResidueExact (residueConnecting)
open CycleQ2LiteralMovingResidueConnecting (residueConnecting_contracted)
open CycleQ2LiteralMovingDivisorChern (movingClass)
open CycleQ2LiteralCotangentShortExact (cotangentAdditiveShortExact)
open CycleQ2CanonicalCubicDiagram (cubicH2)
open CycleQ2IncidenceFirstOrderCanonicalH2 (firstOrderWeightedCubic)
open CycleQ2LiteralCubicCanonicalRestriction (surfaceGysin)
open CycleQ2LiteralCubicProjectiveCocycle (ambientResidueTrace marked_surfaceGysin_ne_zero)

local instance (X : TopCat.{0}) : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf X) := HasExt.standard _

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) (reg : ∀ i, ChartRegular t i)

theorem marked_trace :
    differentialTrace t reg (timeHodge t ht V hV (qHodge V t projectiveTestClass)) =
      -differentialTrace t reg (curveClass t) ∧
    differentialTrace t reg (timeHodge t ht V hV (qHodge V t projectiveTestClass)) ≠ 0 := by
  rw [projectiveTestClass_eq]
  exact trace_of_signed_class t ht V hV reg (signed_class t ht V hV)

/-- The surface class of the signed residue on the marked Cartier cover. -/
def markedBoundary :=
  residueConnecting t reg ⊤
    (cechOneClass closedOpen closed_cover (signedGraphResidue t ht V hV reg)
      (signedGraphResidue_closed t ht V hV reg))

theorem markedBoundary_eq :
    markedBoundary t ht V hV reg =
      -cubicH2 firstOrderWeightedCubic
        ((movingClass t reg).comp cotangentAdditiveShortExact.extClass rfl) := by
  have h := signedGraphResidue_class_eq_marked_column t ht V hV reg
  rw [projectiveTestClass_eq, signed_class t ht V hV, map_neg] at h
  erw [CategoryTheory.Abelian.Ext.neg_comp, curveClass_residue t reg] at h
  exact (congrArg (residueConnecting t reg ⊤) h).trans
    ((map_neg (residueConnecting t reg ⊤) _).trans
      (congrArg Neg.neg (residueConnecting_contracted t reg)))

/-- The ordered Laurent coefficient after the curve and surface residue boundaries. -/
def markedCoefficient : ℂ :=
  ambientResidueTrace (surfaceGysin (markedBoundary t ht V hV reg))

theorem markedCoefficient_ne_zero : markedCoefficient t ht V hV reg ≠ 0 := by
  unfold markedCoefficient
  erw [markedBoundary_eq, map_neg surfaceGysin, map_neg ambientResidueTrace]
  apply neg_ne_zero.mpr
  intro hz
  exact marked_surfaceGysin_ne_zero t reg
    (ambientResidueTrace.injective (hz.trans (map_zero _).symm))

end CycleQ2MarkedCoefficient
end
