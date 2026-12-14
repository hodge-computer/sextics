import Proposal.GeometricLiteralThreefoldMixedRestriction
import Proposal.GeometricLiteralThreefoldSurfaceTestTransport
import Proposal.GeometricLiteralThreefoldCurveTestSections
import Proposal.GeometricLiteralThreefoldVertexPointBinding
import Proposal.GeometricLiteralAbelJacobiEvaluationNormalized

/-!
# The vertex correction for the velocity of the moving curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The adapted vertex lifts on the original central curve

The native surface splittings give actual dual-number chart coordinates
over every open in the twelve-vertex cover of the original curve. They
commute with restriction of the curve open and refinement of the surface
intersection used to express them.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldCurveVertexLifts

open CategoryTheory AlgebraicGeometry TopologicalSpace
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldLiftDifference CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldTriangleLifts CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldMixedRestriction CycleQ2LiteralThreefoldSurfaceTestLifts
  CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2LiteralProjectiveIntersectionRestrictions
  CycleQ2LiteralProjectiveIntersectionSplittings
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2SeedSectionSheafCurveBinding

attribute [local instance] closedComplexAlgebra closedComplexSMul closedComplexModule
  CycleQ2LiteralThreefoldCurveTestSections.curveComplexOn

variable (t : Fin 3 → ℂ) (s : Finset Vertex) (v : Vertex) (hv : v ∈ s)
  (W : (Curve t).Opens) (hW : W ≤ (curveToSurface t) ⁻¹ᵁ closedOpen s)

abbrev curvePoint : T (chartIndex v) →ₐ[ℂ] CurveRingOn t W :=
  (nativeToCurve t s ⟨v,hv⟩ W hW).comp (fixedPoint s v hv)

def curveLift (a : Fin 4) (ha : Admissible s a) : Lift (chartIndex v) (CurveRingOn t W) :=
  mapLift (nativeToCurve t s ⟨v,hv⟩ W hW) (surfaceLift s v hv a ha)

theorem curveLift_over (a : Fin 4) (ha : Admissible s a) :
    LiesOver (curveLift t s v hv W hW a ha) (curvePoint t s v hv W hW) :=
  mappedSurfaceLift_liesOver s v hv a ha _

theorem curvePoint_restrict {Z : (Curve t).Opens} (hZ : Z ≤ W) :
    (curveRestriction t hZ).comp (curvePoint t s v hv W hW) =
      curvePoint t s v hv Z (hZ.trans hW) := by
  unfold curvePoint
  rw [← AlgHom.comp_assoc, nativeToCurve_restrict]

theorem curveLift_restrict (a : Fin 4) (ha : Admissible s a) {Z : (Curve t).Opens} (hZ : Z ≤ W) :
    mapLift (curveRestriction t hZ) (curveLift t s v hv W hW a ha) =
      curveLift t s v hv Z (hZ.trans hW) a ha := by
  unfold curveLift
  rw [mapLift_comp, nativeToCurve_restrict]

theorem curveLift_refine {s u : Finset Vertex} (hsu : s ⊆ u) (v : Vertex) (hv : v ∈ s)
    (W : (Curve t).Opens) (hW : W ≤ (curveToSurface t) ⁻¹ᵁ closedOpen u)
    (a : Fin 4) (ha : Admissible s a) :
    curveLift t u v (hsu hv) W hW a (admissible_mono hsu ha) =
      curveLift t s v hv W (hW.trans ((Opens.map (curveToSurface t).base).map (homOfLE (closedOpen_mono hsu))).le) a ha := by
  unfold curveLift
  rw [← surfaceLift_restrict hsu v hv a ha, mapLift_comp, nativeToCurve_refine]

theorem curveLift_normalizes (u : Vertex) (hu : u ∈ s) (a : Fin 4) (ha : Admissible s a) :
    Normalizes (curveLift t s u hu W hW a ha) (curveLift t s v hv W hW a ha) := by
  let g := nativeToCurve t s ⟨u,hu⟩ W hW
  obtain ⟨b,hb,he⟩ := surfaceLift_normalizes s u v hu hv a ha
  refine ⟨jetMap g b, mapLift_change_inverse g _ _ b hb, ?_⟩
  exact (mapLift_change g _ _ b hb).symm.trans (congrArg (mapLift g) he)

theorem same_chart_lift {C : Type} [CommRing C] [Algebra ℂ C]
    {i : Fin 4} {x y : Lift i C} (h : Normalizes x y) : x = y := by
  obtain ⟨b,hb,rfl⟩ := h
  have hb' : b = 1 := by simpa only [linearValues, Fin.insertNth_apply_same, mul_one] using hb
  subst b
  apply lift_ext
  funext j
  cases j <;> simp [change, changedCoordinate]

/-- Restriction for two chart presentations with explicitly identified
coefficients and lifts. The velocities may use the native coefficient
structures belonging to their respective opens. -/
theorem vertexForm_restrict_to {C D : Type} [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D]
    {i : Fin 4} (f : T i →ₐ[ℂ] C) (g : C →ₐ[ℂ] D) (f' : T i →ₐ[ℂ] D) (hf : g.comp f = f')
    (x y : Lift i C) (x' y' : Lift i D) (hx : LiesOver x f) (hy : LiesOver y f)
    (hx' : LiesOver x' f') (hy' : LiesOver y' f') (ex : mapLift g x = x') (ey : mapLift g y = y') :
    letI := f.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    letI := f'.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f'
    ∀ (ν : Derivation ℂ (T i) C) (ν' : Derivation ℂ (T i) D), (∀ p, g (ν p) = ν' p) →
      CycleQ2GeometricAffineOverlap.differentialMap g (vertexForm f x y hx hy ν) =
        vertexForm f' x' y' hx' hy' ν' := by
  subst f'
  subst x'
  subst y'
  exact vertexForm_restrict f g x y hx hy

/-- The actual lifted chart attached to each vertex gives an ordinary
one-form after insertion of any ambient velocity along this curve open. -/
def curveVertex :
    let f := curvePoint t s v hv W hW
    letI := f.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    Derivation ℂ (T (chartIndex v)) (CurveRingOn t W) → KaehlerDifferential ℂ (CurveRingOn t W) :=
  vertexForm (curvePoint t s v hv W hW)
    (canonical _ (curvePoint t s v hv W hW)) (curveLift t s v hv W hW v.1 ⟨v.2,hv⟩)
    (canonical_liesOver _ _) (curveLift_over t s v hv W hW v.1 ⟨v.2,hv⟩)

end CycleQ2LiteralThreefoldCurveVertexLifts
end

/-!
## The vertex one-cochain correction for the genuine curve velocity

Each original surface vertex carries an ordinary differential on its
central curve open. It uses the same normalized time velocity as the
sheaf evaluation of the pulled ambient test. Its restrictions to smaller
opens can be computed in the actual homogeneous intersection rings.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldCurveVertexCochain

open CycleQ2GeometricSheafLocalIso CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
  CycleQ2LiteralThreefoldCurveVertexLifts CycleQ2LiteralThreefoldCurveTestSections
  CycleQ2LiteralThreefoldVertexMotion CycleQ2LiteralThreefoldVertexPointBinding
  CycleQ2LiteralThreefoldSurfaceTestLifts CycleQ2LiteralThreefoldMixedRestriction
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiEvaluationChart
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2SeedSectionSheafCurveBinding
  CycleQ2LiteralNativeGaugeSections CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
  CycleQ2FiniteInjectiveCech CycleQ2InjectiveCech CycleQ2LiteralMovingResidueCurve
  CycleQ2GeometricSectionDifferentials

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower fixedAlgebra fixedTower reductionAlgebra fixedCurveTower familyReductionTower
  curveComplexOn

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (s : Finset Vertex)
  (v : Vertex) (hv : v ∈ s) (W : (Curve t).Opens) (hW : W ≤ (curveToSurface t) ⁻¹ᵁ closedOpen s)

private abbrev p := ambientPoint t v W (withinVertex t s v hv W hW)
private abbrev x := curveLift t s v hv W hW v.1 ⟨v.2,hv⟩

private theorem lies : LiesOver (x t s v hv W hW) (p t s v hv W hW) := by
  rw [p, ← ambientPoint_eq_native t s ⟨v,hv⟩ v hv W hW]
  exact curveLift_over t s v hv W hW v.1 ⟨v.2,hv⟩

def rawVertex : KaehlerDifferential ℂ (CurveRingOn t W) :=
  vertexForm (p t s v hv W hW) (canonical _ (p t s v hv W hW)) (x t s v hv W hW)
    (canonical_liesOver _ _) (lies t s v hv W hW)
    (ambientMotion t v W (withinVertex t s v hv W hW) (normalizedVelocity t (chartIndex v) ht))

theorem rawVertex_restrict {Z : (Curve t).Opens} (hZ : Z ≤ W) :
    CycleQ2GeometricAffineOverlap.differentialMap (curveRestriction t hZ) (rawVertex t ht s v hv W hW) =
      rawVertex t ht s v hv Z (hZ.trans hW) := by
  have eqp : (curveRestriction t hZ).comp (p t s v hv W hW) = p t s v hv Z (hZ.trans hW) := by
    apply AlgHom.ext
    intro a
    exact AlgHom.congr_fun (seedSections_restrict t v W (withinVertex t s v hv W hW) hZ) (toCurve t (chartIndex v) a)
  exact vertexForm_restrict_to _ _ _ eqp _ _ _ _ _ _ _ _
    ((mapLift_canonical _ _ _).trans (congrArg (canonical (chartIndex v)) eqp))
    (curveLift_restrict t s v hv W hW v.1 ⟨v.2,hv⟩ hZ) _ _
    (ambientMotion_restrict t v W (withinVertex t s v hv W hW) hZ (normalizedVelocity t (chartIndex v) ht))

def sectionOn : (curveDifferentials t).val.obj (op W) :=
  toSheaf (Curve t).sheaf (curveCoefficient t) W (rawVertex t ht s v hv W hW)

theorem sectionOn_restrict {Z : (Curve t).Opens} (hZ : Z ≤ W) :
    (curveDifferentials t).val.map (homOfLE hZ).op (sectionOn t ht s v hv W hW) =
      sectionOn t ht s v hv Z (hZ.trans hW) := by
  exact (toSheaf_restrict _ _ hZ _).trans
    (congrArg (toSheaf (Curve t).sheaf (curveCoefficient t) Z) (rawVertex_restrict t ht s v hv W hW hZ))

private theorem vertexForm_congr {C : Type} [CommRing C] [Algebra ℂ C] {i : Fin 4}
    (f : T i →ₐ[ℂ] C) {a b c : Lift i C} (ha : LiesOver a f) (hb : LiesOver b f) (hc : LiesOver c f)
    (e : b = c) : vertexForm f a b ha hb = vertexForm f a c ha hc := by
  subst c
  rfl

theorem rawVertex_refine {s u : Finset Vertex} (hsu : s ⊆ u) (v : Vertex) (hv : v ∈ s)
    (W : (Curve t).Opens) (hW : W ≤ (curveToSurface t) ⁻¹ᵁ closedOpen u) :
    rawVertex t ht u v (hsu hv) W hW = rawVertex t ht s v hv W
      (hW.trans ((TopologicalSpace.Opens.map (curveToSurface t).base).map
        (homOfLE (CycleQ2LiteralProjectiveIntersectionRestrictions.closedOpen_mono hsu))).le) := by
  unfold rawVertex
  apply congrFun
  apply vertexForm_congr
  exact curveLift_refine t hsu v hv W hW v.1 ⟨v.2,hv⟩

theorem sectionOn_refine {s u : Finset Vertex} (hsu : s ⊆ u) (v : Vertex) (hv : v ∈ s)
    (W : (Curve t).Opens) (hW : W ≤ (curveToSurface t) ⁻¹ᵁ closedOpen u) :
    sectionOn t ht u v (hsu hv) W hW = sectionOn t ht s v hv W
      (hW.trans ((TopologicalSpace.Opens.map (curveToSurface t).base).map
        (homOfLE (CycleQ2LiteralProjectiveIntersectionRestrictions.closedOpen_mono hsu))).le) :=
  congrArg (toSheaf (Curve t).sheaf (curveCoefficient t) W) (rawVertex_refine t ht hsu v hv W hW)

private theorem singletonWithin (t : Fin 3 → ℂ) (v : Vertex) :
    vertexOpen t v ≤ (curveToSurface t) ⁻¹ᵁ closedOpen {v} := by
  change (curveToSurface t) ⁻¹ᵁ cover v ≤ (curveToSurface t) ⁻¹ᵁ closedOpen {v}
  simp [closedOpen_eq, cover]

def corrections : CycleQ2FiniteCechDescent.Zero (curveForms t) (vertexOpen t) := fun v =>
  sectionOn t ht {v} v (by simp) (vertexOpen t v) (singletonWithin t v)

theorem corrections_on_intersection :
    res (curveForms t) (withinVertex t s v hv W hW) (corrections t ht v) = sectionOn t ht s v hv W hW := by
  have sub : ({v} : Finset Vertex) ⊆ s := Finset.singleton_subset_iff.mpr hv
  exact (sectionOn_restrict t ht {v} v (by simp) (vertexOpen t v) (singletonWithin t v) (withinVertex t s v hv W hW)).trans
    (sectionOn_refine t ht sub v (by simp) W hW).symm

end CycleQ2LiteralThreefoldCurveVertexCochain
end
