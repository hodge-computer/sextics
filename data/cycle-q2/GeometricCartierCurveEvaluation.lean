import Proposal.GeometricCartierGermEdge
import Proposal.GeometricLiteralAbelJacobiEvaluationFormula

/-! Evaluation of the pulled moving two-form in the curve differential sheaf.
Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierCurveEvaluation

open CategoryTheory Opposite AlgebraicGeometry HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2CartierAffineTime (signedBase nativeOne reduction)
open CycleQ2CartierContractedEdges (toCurve curveBase toCurve_eq_app)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2CartierCurveVelocity (germOpen closedOpenOnCurve coefficient covector)
open CycleQ2FirstOrderSurface (firstOrderSurface)
open CycleQ2FirstOrderCurve (firstOrderCurve firstOrderCurveToSurface)
open CycleQ2FirstOrderCurveCharts (firstOrderCurveCoordinateOpen)
open CycleQ2FirstOrderCurveSeedFiber (seedCurveToFirstOrderCurve)
open CycleQ2ProjectiveCartierSpecialization (markedBase)
open CycleQ2LiteralNativeDifferentialSections (Surface DifferentialSheaf globalCoefficient)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame (Curve curveCoefficient)
open CycleQ2LiteralMovingResidueCurve (curveForms curveDifferentials pullbackForms)
open CycleQ2LiteralAbelJacobiEvaluationGerm (germCoefficient germTwoForms germStructure)
open CycleQ2LiteralAbelJacobiEvaluationGlobal (germEvaluation germEvaluation_on onChart)
open CycleQ2LiteralAbelJacobiEvaluationWedge (exactWedge)
open CycleQ2LiteralAbelJacobiEvaluationFormula (evaluation_exact)
open CycleQ2LiteralAbelJacobiQPullback (onSections)
open CycleQ2GeometricSheafKaehlerMap (sectionLift sectionLift_D)
open CycleQ2GeometricDifferentialSheaf (universalDifferential coefficientOn)
open CycleQ2GeometricExteriorSheaf (wedgeSection)
open CycleQ2GeometricAffineOverlap (differentialMap differentialMap_smul differentialMap_D)
open CycleQ2ExteriorSectionNaturality (sectionLiftSemilinear exteriorSectionLift exteriorSectionLift_wedge exteriorDifferentialMap)
open CycleQ2GeometricSchemeDifferentialMap (schemeDifferentialMap schemeDifferentialMap_D)
open CycleQ2ThreefoldContractionAlongMap (along along_exact_pair one_map)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2CechTwoToDerived (app)
open CycleQ2GeometricSheafLocalIso (res)
open CycleQ2RelativeColumn (nativeTwoRealization)

variable (t : Fin 3 → ℂ)

local instance curveModule (U : (Curve t).Opens) :
    Module (Sec (curveBase t) U) ((curveDifferentials t).val.obj (op U)) :=
  ((curveDifferentials t).val.obj (op U)).isModule

local instance curveSectionModule (U : (Curve t).Opens) :
    Module Γ(Curve t,U) ((curveDifferentials t).val.obj (op U)) :=
  ((curveDifferentials t).val.obj (op U)).isModule

local instance germSectionModule (U : (firstOrderCurve t).Opens) :
    Module Γ(firstOrderCurve t,U) ((germTwoForms t).val.obj (op U)) :=
  ((germTwoForms t).val.obj (op U)).isModule

private abbrev underCurve (W : Surface.Opens) := (curveToSurface t) ⁻¹ᵁ W

private theorem curve_scalar (W : Surface.Opens) (z : ℂ) :
    algebraMap ℂ (Sec (curveBase t) (underCurve t W)) z =
      coefficientOn (Curve t).sheaf (curveCoefficient t) (underCurve t W) z := by
  change algebraMap ℂ (Sec (curveToSurface t ≫ signedBase) (underCurve t W)) z = _
  rw [CycleQ2CartierAffineTime.signed_structure]
  rfl

private def curveLift (W : Surface.Opens) : Ω[Sec (curveBase t) (underCurve t W)⁄ℂ] →ₗ[Sec (curveBase t) (underCurve t W)]
    (curveDifferentials t).val.obj (op (underCurve t W)) :=
  sectionLiftSemilinear (Curve t).sheaf (curveCoefficient t) (curveDifferentials t)
    (universalDifferential _ _) (underCurve t W)
    (RingHom.id (Sec (curveBase t) (underCurve t W))) (curve_scalar t W)

private theorem surface_scalar (W : Surface.Opens) (z : ℂ) :
    algebraMap ℂ (Sec signedBase W) z = coefficientOn Surface.sheaf globalCoefficient W z := by
  rw [CycleQ2CartierAffineTime.signed_structure]
  rfl

/-- Pulling back the realized surface lift realizes its algebraic restriction
in the original curve differential sheaf. -/
theorem pull_nativeOne (W : Surface.Opens) (b : deRhamSec signedBase W 1) :
    app (pullbackForms t) W (nativeOne W b) =
      curveLift t W (exteriorPower.oneEquiv _ _ (exteriorDifferentialMap (toCurve t W) 1 b)) := by
  rw [one_map]
  let j := curveToSurface t
  let q := (exteriorPower.oneEquiv (Sec signedBase W) _) b
  let c := curveCoefficient t
  refine (CycleQ2GeometricSchemeDifferentialMap.schemeDifferentialMap_sectionLift j c globalCoefficient
    (fun _ z => CycleQ2LiteralMovingResidueAdjunction.AffineFrame.curveMap_constants t z) W
    (RingHom.id (Sec signedBase W)) (surface_scalar W) q).trans ?_
  exact (CycleQ2GeometricSheafKaehlerMap.sectionLift_differentialMap (Curve t).sheaf c
    (curveDifferentials t) (universalDifferential _ _) (underCurve t W)
    ((j.app W).hom.comp (RingHom.id (Sec signedBase W))) _
    (RingHom.id (Sec (curveBase t) (underCurve t W))) (curve_scalar t W)
    (toCurve t W) (fun r => RingHom.congr_fun (toCurve_eq_app t W) r) q).symm

variable (O : firstOrderSurface.Opens) (ht : AlgebraicIndependent ℚ t) (p : Fin 4)
  (hp : germOpen t O ≤ firstOrderCurveCoordinateOpen t p)

private abbrev thickPull := secPullback (f := firstOrderCurveToSurface t) (CycleQ2CartierGermEdge.over_germ t)
  (U := O) le_rfl

private abbrev W := signedInclusion ⁻¹ᵁ O
private abbrev Z := germOpen t O
private abbrev D₀ := closedOpenOnCurve t O
private abbrev ψ := coefficient t O
private abbrev v := covector t O ht p hp

private def liftOnGerm : deRhamSec markedBase O 2 →ₛₗ[(CycleQ2CartierCurveVelocity.toGerm t O).toRingHom]
    (germTwoForms t).val.obj (op (Z t O)) :=
  exteriorSectionLift (firstOrderCurve t).sheaf (germCoefficient t) (CycleQ2GeometricDifferentialSheaf.differentialSheaf (firstOrderCurve t).sheaf (germCoefficient t))
    (universalDifferential _ _) (Z t O) (CycleQ2CartierCurveVelocity.toGerm t O).toRingHom
    ((CycleQ2CartierCurveVelocity.toGerm t O).commutes) 2

private theorem realize_pull (ω : deRhamSec markedBase O 2) :
    nativeTwoRealization (germStructure t) (Z t O) (deRhamMap (thickPull t O) 2 ω) = liftOnGerm t O ω := by
  rw [CycleQ2CechThreeForms.map_forms]
  exact CycleQ2ExteriorSectionNaturality.exteriorSectionLift_differentialMap _ _ _ _ _ _ _ _ _
    (thickPull t O) (fun x => congrArg (fun k : Γ(firstOrderSurface,O) ⟶ Γ(firstOrderCurve t,Z t O) => k.hom x)
      (firstOrderCurveToSurface t).appLE_eq_app) 2 ω

private abbrev evaluateGerm := onSections (seedCurveToFirstOrderCurve t) (germEvaluation t ht) (Z t O)
private abbrev restrictSeed := (curveDifferentials t).val.restrictₛₗ (homOfLE (CycleQ2CartierCurveVelocity.closed_square t O).le).op

private def evaluateLine : deRhamSec markedBase O 2 →ₛₗ[(ψ t O).toRingHom]
    (curveDifferentials t).val.obj (op (D₀ t O)) where
  toFun x := restrictSeed t O (evaluateGerm t O ht (liftOnGerm t O x))
  map_add' _ _ := by rw [map_add, map_add, map_add]
  map_smul' r x := by
    let u := liftOnGerm t O x
    let E := evaluateGerm t O ht
    let L := restrictSeed t O
    let q := CycleQ2CartierCurveVelocity.toGerm t O
    refine (congrArg (fun z => L (E z)) ((liftOnGerm t O).map_smulₛₗ r x)).trans ?_
    refine (congrArg L (E.map_smulₛₗ (q r) u)).trans ?_
    refine (L.map_smulₛₗ ((seedCurveToFirstOrderCurve t).app _ (q r)) (E u)).trans ?_
    exact congrArg (fun c : Γ(Curve t,D₀ t O) => c • L (E u)) (CycleQ2CartierCurveVelocity.section_square t O r)

/-- The global germ evaluation, restricted to the actual closed-curve open,
agrees with Cartan insertion in the section rings on every input two-form. -/
theorem evaluate_form (ω : deRhamSec markedBase O 2) :
    restrictSeed t O (evaluateGerm t O ht
      (nativeTwoRealization (germStructure t) (Z t O) (deRhamMap (thickPull t O) 2 ω))) =
      curveLift t (W O) (exteriorPower.oneEquiv _ _ (along 1 (ψ t O) (v t O ht p hp) ω)) := by
  rw [realize_pull]
  let R := Sec markedBase O
  refine CycleQ2ThreefoldContractionAlongMap.along_one_characterization (ψ t O) (v t O ht p hp)
    (evaluateLine t O ht) (curveLift t (W O)) ?_ ω
  intro x y
  let q := CycleQ2CartierCurveVelocity.toGerm t O
  let a : Fin 2 → Γ(firstOrderCurve t,Z t O) := ![q x, q y]
  have hL : liftOnGerm t O (exteriorPower.ιMulti R 2 ![D ℂ R x,D ℂ R y]) =
      exactWedge _ (germCoefficient t) (Z t O) a := by
    refine (exteriorSectionLift_wedge (firstOrderCurve t).sheaf (germCoefficient t)
      (CycleQ2GeometricDifferentialSheaf.differentialSheaf (firstOrderCurve t).sheaf (germCoefficient t))
      (universalDifferential _ _) (Z t O) q.toRingHom q.commutes 2 ![D ℂ R x, D ℂ R y]).trans ?_
    apply congrArg (wedgeSection _ _ 2 _)
    funext i
    fin_cases i <;> exact sectionLift_D _ _ _ _ _ _ _ _
  change restrictSeed t O (evaluateGerm t O ht (liftOnGerm t O _)) = _
  rw [hL]
  change restrictSeed t O ((germEvaluation t ht).val.app _ _) = _
  rw [germEvaluation_on t ht p _ hp, onChart, evaluation_exact]
  let δ := universalDifferential (Curve t).sheaf (curveCoefficient t)
  have hd (z : R) :
      restrictSeed t O (δ.d (X := op ((seedCurveToFirstOrderCurve t) ⁻¹ᵁ Z t O))
        ((seedCurveToFirstOrderCurve t).app _ (q z))) = curveLift t (W O) (D ℂ _ (ψ t O z)) := by
    refine (δ.d_map (homOfLE (CycleQ2CartierCurveVelocity.closed_square t O).le).op
      ((seedCurveToFirstOrderCurve t).app _ (q z))).symm.trans ?_
    refine (congrArg δ.d (CycleQ2CartierCurveVelocity.section_square t O z)).trans ?_
    exact (sectionLift_D (Curve t).sheaf (curveCoefficient t) (curveDifferentials t) δ (D₀ t O)
      (RingHom.id (Sec (curveBase t) (D₀ t O))) (curve_scalar t (W O)) (ψ t O z)).symm
  let vel := CycleQ2CartierCurveVelocity.velocity t O ht p hp
  have oneTerm (r z : R) : restrictSeed t O (vel (q r) •
      δ.d (X := op ((seedCurveToFirstOrderCurve t) ⁻¹ᵁ Z t O)) ((seedCurveToFirstOrderCurve t).app _ (q z))) =
      v t O ht p hp (D ℂ R r) • curveLift t (W O) (D ℂ _ (ψ t O z)) := by
    refine ((restrictSeed t O).map_smulₛₗ (vel (q r)) _).trans ?_
    exact congrArg₂ (fun (c : Sec (curveBase t) (D₀ t O)) (b : (curveDifferentials t).val.obj (op (D₀ t O))) =>
      c • b) (CycleQ2CartierCurveVelocity.covector_D t O ht p hp r).symm (hd z)
  exact (map_sub (restrictSeed t O) _ _).trans (congrArg₂ (· - ·) (oneTerm x y) (oneTerm y x))

end CycleQ2CartierCurveEvaluation
end
