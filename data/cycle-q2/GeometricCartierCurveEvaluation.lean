import Proposal.GeometricCartierSurfaceOneForm
import Proposal.GeometricCartierCurveVelocity
import Proposal.GeometricLiteralAbelJacobiEvaluationGlobal
import Proposal.GeometricNativeTwoRealization

/-! Evaluation of the pulled moving two-form in the curve differential sheaf.
Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierCurveEvaluation

open CategoryTheory Opposite AlgebraicGeometry HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2CartierAffineTime (signedBase nativeOne)
open CycleQ2CartierContractedEdges (toCurve curveBase toCurve_eq_app)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2CartierCurveVelocity (germOpen closedOpenOnCurve coefficient covector)
open CycleQ2FirstOrderSurface (firstOrderSurface)
open CycleQ2FirstOrderCurve (firstOrderCurve firstOrderCurveToSurface)
open CycleQ2FirstOrderCurveCharts (firstOrderCurveCoordinateOpen)
open CycleQ2FirstOrderCurveSeedFiber (seedCurveToFirstOrderCurve)
open CycleQ2ProjectiveCartierSpecialization (markedBase)
open CycleQ2LiteralNativeDifferentialSections (Surface globalCoefficient)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame (Curve curveCoefficient)
open CycleQ2LiteralMovingResidueCurve (curveDifferentials pullbackForms)
open CycleQ2LiteralAbelJacobiEvaluationGerm (germCoefficient germTwoForms germStructure)
open CycleQ2LiteralAbelJacobiEvaluationGlobal (germEvaluation germEvaluation_on)
open CycleQ2LiteralAbelJacobiEvaluationWedge (exactWedge)
open CycleQ2LiteralAbelJacobiEvaluationFormula (evaluation_exact)
open CycleQ2LiteralAbelJacobiQPullback (onSections)
open CycleQ2GeometricSheafKaehlerMap (sectionLift_D)
open CycleQ2GeometricDifferentialSheaf (differentialSheaf universalDifferential coefficientOn)
open CycleQ2GeometricExteriorSheaf (wedgeSection)
open CycleQ2ExteriorSectionNaturality (sectionLiftSemilinear exteriorSectionLift exteriorSectionLift_wedge exteriorDifferentialMap)
open CycleQ2ThreefoldContractionAlongMap (along one_map)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2CechTwoToDerived (app)
open CycleQ2RelativeColumn (nativeTwoRealization)

variable (t : Fin 3 → ℂ)

attribute [local instance] curveModule curveSectionModule
  CycleQ2LiteralAbelJacobiEvaluationVelocity.germAlgebra
  CycleQ2LiteralAbelJacobiEvaluationVelocity.seedSectionAlgebra
  CycleQ2LiteralAbelJacobiEvaluationVelocity.reductionOn
  CycleQ2LiteralAbelJacobiEvaluationFiberVelocity.sectionTower

local instance germSectionModule (U : (firstOrderCurve t).Opens) :
    Module Γ(firstOrderCurve t,U) ((germTwoForms t).val.obj (op U)) :=
  ((germTwoForms t).val.obj (op U)).isModule

variable (O : firstOrderSurface.Opens) (ht : AlgebraicIndependent ℚ t) (p : Fin 4)
  (hp : germOpen t O ≤ firstOrderCurveCoordinateOpen t p)

private abbrev thickPull := secPullback (f := firstOrderCurveToSurface t) (CycleQ2CartierCurveVelocity.over_germ t)
  (U := O) le_rfl

private abbrev W := signedInclusion ⁻¹ᵁ O
private abbrev Z := germOpen t O
private abbrev D₀ := closedOpenOnCurve t O
private abbrev ψ := coefficient t O
private abbrev v := covector t O ht p hp

private def liftOnGerm : deRhamSec markedBase O 2 →ₛₗ[(CycleQ2CartierCurveVelocity.toGerm t O).toRingHom]
    (germTwoForms t).val.obj (op (Z t O)) :=
  exteriorSectionLift (firstOrderCurve t).sheaf (germCoefficient t) (differentialSheaf (firstOrderCurve t).sheaf (germCoefficient t))
    (universalDifferential _ _) (Z t O) (CycleQ2CartierCurveVelocity.toGerm t O).toRingHom
    ((CycleQ2CartierCurveVelocity.toGerm t O).commutes) 2

private theorem realize_pull (ω : deRhamSec markedBase O 2) :
    nativeTwoRealization (germStructure t) (Z t O) (deRhamMap (thickPull t O) 2 ω) = liftOnGerm t O ω := by
  refine (congrArg (nativeTwoRealization (germStructure t) (Z t O))
    (CycleQ2CechThreeForms.map_forms (thickPull t O) 2 ω)).trans ?_
  exact CycleQ2ChartExteriorBinding.exteriorSectionLift_differentialMap _ _ _ _ _ _ _ _ _
    (thickPull t O) (fun x => congrArg (fun k : Γ(firstOrderSurface,O) ⟶ Γ(firstOrderCurve t,Z t O) => k.hom x)
      (firstOrderCurveToSurface t).appLE_eq_app) 2 ω

private abbrev evaluateGerm := onSections (seedCurveToFirstOrderCurve t) (germEvaluation t ht) (Z t O)
private abbrev restrictSeed := (curveDifferentials t).val.restrictₛₗ (homOfLE (CycleQ2CartierCurveVelocity.closed_square t O).le).op

private abbrev thickRing := Sec markedBase O
private abbrev q := CycleQ2CartierCurveVelocity.toGerm t O
private abbrev vOn (x : thickRing O) := CycleQ2CartierCurveVelocity.velocity t O ht p hp (q t O x)
private abbrev seedDifferential (x : thickRing O) :=
  (universalDifferential (Curve t).sheaf (curveCoefficient t)).d
    (X := op ((seedCurveToFirstOrderCurve t) ⁻¹ᵁ Z t O)) ((seedCurveToFirstOrderCurve t).app _ (q t O x))

private theorem restrict_differential (z : thickRing O) :
    restrictSeed t O (seedDifferential t O z) =
      curveLift t (W O) (D ℂ (Sec (curveBase t) (D₀ t O)) (ψ t O z)) := by
  let δ := universalDifferential (Curve t).sheaf (curveCoefficient t)
  refine (δ.d_map (homOfLE (CycleQ2CartierCurveVelocity.closed_square t O).le).op
    ((seedCurveToFirstOrderCurve t).app _ (q t O z))).symm.trans ?_
  refine (congrArg δ.d (CycleQ2CartierCurveVelocity.section_square t O z)).trans ?_
  exact (sectionLift_D (Curve t).sheaf (curveCoefficient t) (curveDifferentials t) δ (D₀ t O)
    (RingHom.id (Sec (curveBase t) (D₀ t O))) (curve_scalar t (W O)) (ψ t O z)).symm

private abbrev pair (x y : thickRing O) : Fin 2 → Γ(firstOrderCurve t,Z t O) := ![q t O x, q t O y]
private abbrev exactPair (x y : thickRing O) :=
  exteriorPower.ιMulti (thickRing O) 2 ![D ℂ (thickRing O) x,D ℂ (thickRing O) y]

private theorem lift_exact (x y : thickRing O) :
    liftOnGerm t O (exactPair O x y) = exactWedge _ (germCoefficient t) (Z t O) (pair t O x y) := by
  refine (exteriorSectionLift_wedge (firstOrderCurve t).sheaf (germCoefficient t)
    (differentialSheaf (firstOrderCurve t).sheaf (germCoefficient t))
    (universalDifferential _ _) (Z t O) (q t O).toRingHom (q t O).commutes 2
    ![D ℂ (thickRing O) x,D ℂ (thickRing O) y]).trans ?_
  apply congrArg (wedgeSection _ _ 2 _)
  funext i
  fin_cases i <;> exact sectionLift_D _ _ _ _ _ _ _ _

private theorem evaluate_exact (x y : thickRing O) :
    evaluateGerm t O ht (liftOnGerm t O (exactPair O x y)) =
      vOn t O ht p hp x • seedDifferential t O y - vOn t O ht p hp y • seedDifferential t O x := by
  refine (congrArg (evaluateGerm t O ht) (lift_exact t O x y)).trans ?_
  exact (germEvaluation_on t ht p _ hp _).trans (evaluation_exact t p
    (CycleQ2LiteralAbelJacobiEvaluationChart.normalizedVelocity t p ht) _ hp (pair t O x y))

private theorem evaluate_lift (ω : deRhamSec markedBase O 2) :
    restrictSeed t O (evaluateGerm t O ht (liftOnGerm t O ω)) =
      curveOne t (W O) (along 1 (ψ t O) (v t O ht p hp) ω) :=
  CycleQ2ThreefoldContractionAlongMap.along_one_on_subopen
    (R := thickRing O) (S := Sec (curveBase t) (D₀ t O))
    (B := Γ(firstOrderCurve t,Z t O)) (C := Γ(Curve t,(seedCurveToFirstOrderCurve t) ⁻¹ᵁ Z t O))
    (M := (germTwoForms t).val.obj (op (Z t O)))
    (N := (curveDifferentials t).val.obj (op ((seedCurveToFirstOrderCurve t) ⁻¹ᵁ Z t O)))
    (P := (curveDifferentials t).val.obj (op (D₀ t O)))
    (q := (q t O).toRingHom) (π := ((seedCurveToFirstOrderCurve t).app (Z t O)).hom)
    (r := CycleQ2CartierCurveVelocity.toClosed t O)
    (ψ t O) (v t O ht p hp) (liftOnGerm t O) (evaluateGerm t O ht) (restrictSeed t O) (curveLift t (W O))
    (CycleQ2CartierCurveVelocity.section_square t O) (vOn t O ht p hp) (seedDifferential t O)
    (CycleQ2CartierCurveVelocity.covector_D t O ht p hp) (restrict_differential t O) (evaluate_exact t O ht p hp) ω

/-- The global germ evaluation, restricted to the actual closed-curve open,
agrees with Cartan insertion in the section rings on every input two-form. -/
theorem evaluate_form (ω : deRhamSec markedBase O 2) :
    restrictSeed t O (evaluateGerm t O ht
      (nativeTwoRealization (germStructure t) (Z t O) (deRhamMap (thickPull t O) 2 ω))) =
      curveOne t (W O) (along 1 (ψ t O) (v t O ht p hp) ω) :=
  (congrArg (fun z => restrictSeed t O (evaluateGerm t O ht z)) (realize_pull t O ω)).trans
    (evaluate_lift t O ht p hp ω)

open CycleQ2CartierFaceEvaluation (overlap)
open CycleQ2ProjectiveColumnFaces (N)
open CycleQ2CartierContractedEdges (affineEquation affineEdge affineNumerator)
open CycleQ2CartierAffineTime (reduction)

/-- Pull a two-form on the first-order surface to the curve, realize it in
the exterior sheaf, and evaluate it there against the time tangent. -/
def evaluatedOnCurve (ω : deRhamSec markedBase O 2) :
    (curveDifferentials t).val.obj (op (D₀ t O)) :=
  restrictSeed t O (evaluateGerm t O ht (nativeTwoRealization (germStructure t) (Z t O)
    (deRhamMap (thickPull t O) 2 ω)))

include hp in
/-- The surface lift of the divided pole restricts to the time evaluation of
the actual moving edge on the first-order curve. The same lift gives the
conormal numerator identity on the surface. -/
theorem exists_evaluated_coefficient (α : Fin 3 → Fin N) (hO : IsAffineOpen O)
    (h : O ≤ overlap α) (a k : Fin 3) :
    let g := reduction O (affineEquation α h t k)
    ∃ (b : deRhamSec signedBase (W O) 1) (z : deRhamSec signedBase (W O) 2),
      app (pullbackForms t) (W O) (nativeOne (W O) b) =
        evaluatedOnCurve t O ht (affineEdge α h a k) ∧
      affineNumerator α hO h t a k - g • z =
        -(deRhamWedge ℂ _ 1 1 (CycleQ2ColumnCartierFaces.embedOne (D ℂ _ g)) b) := by
  obtain ⟨b, z, hc, hn⟩ := exists_curve_coefficient t O ht p hp α hO h a k
  exact ⟨b, z, hc.trans (evaluate_form t O ht p hp (affineEdge α h a k)).symm, hn⟩

end CycleQ2CartierCurveEvaluation
end

#print axioms CycleQ2CartierCurveEvaluation.exists_evaluated_coefficient
