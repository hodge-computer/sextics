import Proposal.GeometricCartierCurveVelocity
import Proposal.GeometricMarkedCurveForms
import Proposal.GeometricCartierDerivedClass

/-! Pullback of the native surface realization to the marked curve.
Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierCurveEvaluation

open CategoryTheory Opposite AlgebraicGeometry HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2CartierAffineTime (signedBase nativeOne)
open CycleQ2CartierContractedEdges (toCurve curveBase toCurve_eq_app)
open CycleQ2LiteralNativeDifferentialSections (Surface globalCoefficient)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame (Curve curveCoefficient)
open CycleQ2LiteralMovingResidueCurve (curveDifferentials pullbackForms)
open CycleQ2GeometricDifferentialSheaf (differentialSheaf universalDifferential coefficientOn)
open CycleQ2ExteriorSectionNaturality (sectionLiftSemilinear exteriorSectionLift exteriorSectionLift_wedge exteriorDifferentialMap)
open CycleQ2ThreefoldContractionAlongMap (along one_map)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2CechTwoToDerived (app)

variable (t : Fin 3 → ℂ)

local instance curveModule (U : (Curve t).Opens) :
    Module (Sec (curveBase t) U) ((curveDifferentials t).val.obj (op U)) :=
  ((curveDifferentials t).val.obj (op U)).isModule

local instance curveSectionModule (U : (Curve t).Opens) :
    Module Γ(Curve t,U) ((curveDifferentials t).val.obj (op U)) :=
  ((curveDifferentials t).val.obj (op U)).isModule

abbrev underCurve (W : Surface.Opens) := (curveToSurface t) ⁻¹ᵁ W

theorem curve_scalar (W : Surface.Opens) (z : ℂ) :
    algebraMap ℂ (Sec (curveBase t) (underCurve t W)) z =
      coefficientOn (Curve t).sheaf (curveCoefficient t) (underCurve t W) z := by
  change algebraMap ℂ (Sec (curveToSurface t ≫ signedBase) (underCurve t W)) z = _
  rw [CycleQ2CartierAffineTime.signed_structure]
  rfl

/-- Realize an ordinary algebraic one-form in the marked curve differential sheaf. -/
def curveLift (W : Surface.Opens) : Ω[Sec (curveBase t) (underCurve t W)⁄ℂ] →ₗ[Sec (curveBase t) (underCurve t W)]
    (curveDifferentials t).val.obj (op (underCurve t W)) :=
  sectionLiftSemilinear (Curve t).sheaf (curveCoefficient t) (curveDifferentials t)
    (universalDifferential _ _) (underCurve t W)
    (RingHom.id (Sec (curveBase t) (underCurve t W))) (curve_scalar t W)

private theorem surface_scalar (W : Surface.Opens) (z : ℂ) :
    algebraMap ℂ (Sec signedBase W) z = coefficientOn Surface.sheaf globalCoefficient W z := by
  rw [CycleQ2CartierAffineTime.signed_structure]
  rfl

/-- Realize a degree-one exterior section in the marked curve's Kähler sheaf. -/
abbrev curveOne (W : Surface.Opens)
    (ω : deRhamSec (curveBase t) ((CycleQ2CartierEdgeDivisor.markedDivisor t) ⁻¹ᵁ W) 1) :=
  curveLift t W (exteriorPower.oneEquiv
    (Sec (curveBase t) ((CycleQ2CartierEdgeDivisor.markedDivisor t) ⁻¹ᵁ W))
    (Ω[Sec (curveBase t) ((CycleQ2CartierEdgeDivisor.markedDivisor t) ⁻¹ᵁ W)⁄ℂ]) ω)

/-- Pulling back the realized surface lift realizes its algebraic restriction
in the original curve differential sheaf. -/
theorem pull_nativeOne (W : Surface.Opens) (b : deRhamSec signedBase W 1) :
    app (pullbackForms t) W (nativeOne W b) =
      curveOne t W (exteriorDifferentialMap (toCurve t W) 1 b) := by
  unfold curveOne
  rw [one_map (toCurve t W) b]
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

open CycleQ2FirstOrderSurface (firstOrderSurface)
open CycleQ2FirstOrderCurveCharts (firstOrderCurveCoordinateOpen)
open CycleQ2CartierCurveVelocity (germOpen coefficient covector affine_residue_coefficient)
open CycleQ2CartierContractedEdges (affineEquation affineEdge affineNumerator)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2CartierAffineTime (reduction)
open CycleQ2CartierFaceEvaluation (overlap)
open CycleQ2ProjectiveColumnFaces (N)

/-- The coefficient of a surface lift, in the actual marked curve differential
sheaf. The same lift gives the signed conormal wedge modulo the Cartier equation. -/
theorem exists_curve_coefficient (O : firstOrderSurface.Opens) (ht : AlgebraicIndependent ℚ t)
    (p : Fin 4) (hp : germOpen t O ≤ firstOrderCurveCoordinateOpen t p)
    (α : Fin 3 → Fin N) (hO : IsAffineOpen O) (h : O ≤ overlap α) (a k : Fin 3) :
    let W := signedInclusion ⁻¹ᵁ O
    let g := reduction O (affineEquation α h t k)
    ∃ (b : deRhamSec signedBase W 1) (z : deRhamSec signedBase W 2),
      app (pullbackForms t) W (nativeOne W b) =
        curveOne t W (along 1 (coefficient t O) (covector t O ht p hp) (affineEdge α h a k)) ∧
      affineNumerator α hO h t a k - g • z =
        -(deRhamWedge ℂ _ 1 1 (CycleQ2ColumnCartierFaces.embedOne (D ℂ _ g)) b) := by
  obtain ⟨b, z, hb, hz⟩ := affine_residue_coefficient t O ht p hp α hO h a k
  exact ⟨b, z, (pull_nativeOne t _ b).trans (congrArg (curveOne t _) hb), hz⟩

end CycleQ2CartierCurveEvaluation
end
#print axioms CycleQ2CartierCurveEvaluation.pull_nativeOne

#print axioms CycleQ2CartierCurveEvaluation.exists_curve_coefficient
