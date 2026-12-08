import Proposal.GeometricCartierContractedEdges
import Proposal.GeometricCartierCommonCover
import Proposal.GeometricLiteralAbelJacobiEvaluationOverlapSections
import Proposal.GeometricLiteralAbelJacobiEvaluationNormalized

/-! Restrict the normalized velocity of the first-order curve along the moving
Cartier immersion. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierCurveVelocity

open CategoryTheory Opposite AlgebraicGeometry HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2FirstOrderSurface CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts
open CycleQ2FirstOrderCurveSeedFiber CycleQ2CartierMarkedSurfaceFiber
open CycleQ2CartierEdgeDivisor (markedDivisor markedDivisor_inclusion)
open CycleQ2CartierContractedEdges (curveBase toCurve affineEquation affineEquation_on_curve)
open CycleQ2CartierAffineTime (signedBase reduction timeSection)
open CycleQ2ProjectiveCartierSpecialization (markedBase)
open CycleQ2CartierCommonCover (Index closedOpen)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame (Curve)
open CycleQ2LiteralAbelJacobiEvaluationVelocity
open CycleQ2LiteralAbelJacobiEvaluationFiber (germ_preimage_coordinate)
open CycleQ2LiteralAbelJacobiEvaluationGerm (germCoefficient germStructure)
open CycleQ2LiteralAbelJacobiEvaluationChart (normalizedVelocity normalizedVelocity_epsilon)
open CycleQ2LiteralAbelJacobiEvaluationVelocityEpsilon (epsilonSection coefficientSection_app)
open CycleQ2GeometricAffineChartSections (coefficientOn_app schemeCoefficient)
open CycleQ2GeometricDifferentialSheaf (coefficientOn)
open CycleQ2GeometricAffineOverlap (differentialMap differentialMap_smul differentialMap_D)
open CycleQ2ThreefoldContractionAlongMap (alongCovector alongCovector_D)
open scoped DualNumber

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  CycleQ2LiteralCylinderEvaluation.familyRing CycleQ2LiteralCylinderEvaluation.closedRing
  CycleQ2CurveParameterTangent.chartComplexAlgebra CycleQ2LiteralCylinderEvaluation.familyComplexSMul
  CycleQ2LiteralCylinderEvaluation.familyComplexModule CycleQ2LiteralCylinderEvaluation.reductionAlgebra
  CycleQ2LiteralCylinderEvaluation.familyReductionTower chartReductionModule germAlgebra
  seedSectionAlgebra reductionOn CycleQ2LiteralAbelJacobiEvaluationFiberVelocity.sectionTower

variable (t : Fin 3 → ℂ) (O : firstOrderSurface.Opens)
abbrev germOpen := (firstOrderCurveToSurface t) ⁻¹ᵁ O
abbrev closedOpenOnCurve := (markedDivisor t) ⁻¹ᵁ (signedInclusion ⁻¹ᵁ O)
abbrev targetRing := Sec (curveBase t) (closedOpenOnCurve t O)

theorem closed_square : closedOpenOnCurve t O = (seedCurveToFirstOrderCurve t) ⁻¹ᵁ (germOpen t O) :=
  congrArg (fun g : Curve t ⟶ firstOrderSurface => g ⁻¹ᵁ O) (markedDivisor_inclusion t)

theorem on_coordinate (i : Index) (h : signedInclusion ⁻¹ᵁ O ≤ closedOpen i) :
    germOpen t O ≤ firstOrderCurveCoordinateOpen t i.2.1.2.succ := by
  have h₁ : closedOpenOnCurve t O ≤ CycleQ2LiteralThreefoldCurveTestSections.vertexOpen t i.2.1 :=
    (markedDivisor t).preimage_mono (h.trans (inf_le_right.trans inf_le_left))
  have h₂ := h₁.trans (CycleQ2LiteralThreefoldVertexMotion.vertexWithin t i.2.1)
  rw [closed_square, ← germ_preimage_coordinate] at h₂
  intro x hx
  obtain ⟨y, rfl⟩ := (seedCurveToFirstOrderCurve t).surjective x
  exact h₂ (show y ∈ (seedCurveToFirstOrderCurve t) ⁻¹ᵁ (germOpen t O) from hx)

def toGerm : Sec markedBase O →ₐ[ℂ] GermRing t (germOpen t O) where
  toRingHom := ((firstOrderCurveToSurface t).app O).hom
  commutes' z := by
    have h : firstOrderCurveToSurface t ≫ markedBase = germStructure t := (Category.assoc _ _ _).symm
    change (firstOrderCurveToSurface t).app O (coefficientOn _ (schemeCoefficient markedBase) O z) =
      coefficientOn _ (germCoefficient t) _ z
    rw [coefficientOn_app, h]

def toClosed : SeedRing t (germOpen t O) →+* targetRing t O :=
  ((Curve t).presheaf.map (homOfLE (closed_square t O).le).op).hom

theorem section_square (x : Sec markedBase O) :
    toClosed t O ((seedCurveToFirstOrderCurve t).app _ (toGerm t O x)) =
      toCurve t _ (reduction O x) := by
  change ((seedCurveToFirstOrderCurve t ≫ firstOrderCurveToSurface t).appLE O _ (closed_square t O).le).hom x =
    (signedInclusion.appLE O _ le_rfl ≫ (markedDivisor t).appLE _ _ le_rfl).hom x
  rw [Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun q : Γ(firstOrderSurface,O) ⟶ Γ(Curve t,closedOpenOnCurve t O) => q.hom x)
    (CycleQ2RelativeHodgePullback.appLE_of_eq (markedDivisor_inclusion t).symm _ _)

abbrev coefficient := (toCurve t (signedInclusion ⁻¹ᵁ O)).comp (reduction O)
variable (ht : AlgebraicIndependent ℚ t) (p : Fin 4) (hp : germOpen t O ≤ firstOrderCurveCoordinateOpen t p)

abbrev velocity := onOpen t p (normalizedVelocity t p ht) (germOpen t O) hp

/-- The normalized curve tangent acting on the functions of the thick surface.
It takes values in the actual quotient ring of the closed Cartier curve. -/
def covector : Ω[Sec markedBase O⁄ℂ] →ₛₗ[(coefficient t O).toRingHom] targetRing t O where
  toFun x := toClosed t O (alongCovector (velocity t O ht p hp) (differentialMap (toGerm t O) x))
  map_add' _ _ := by rw [map_add, map_add, map_add]
  map_smul' a x := by
    let q := toGerm t O
    let π := toClosed t O
    let u := alongCovector (velocity t O ht p hp)
    refine (congrArg (fun y => π (u y)) (differentialMap_smul q a x)).trans ?_
    refine (congrArg π (u.map_smulₛₗ (q a) (differentialMap q x))).trans ?_
    refine (map_mul π ((seedCurveToFirstOrderCurve t).app _ (q a)) (u (differentialMap q x))).trans ?_
    exact congrArg (fun s : targetRing t O => s * π (u (differentialMap q x))) (section_square t O a)

theorem covector_D (x : Sec markedBase O) :
    covector t O ht p hp (D ℂ _ x) = toClosed t O (velocity t O ht p hp (toGerm t O x)) := by
  let w := velocity t O ht p hp
  refine (congrArg (fun y => toClosed t O (alongCovector w y)) (differentialMap_D (toGerm t O) x)).trans ?_
  exact congrArg (toClosed t O) (alongCovector_D w (toGerm t O x))

theorem unit_time : covector t O ht p hp (D ℂ _ (timeSection O)) = 1 := by
  have he : toGerm t O (timeSection O) = epsilonSection t (germOpen t O) :=
    coefficientSection_app (firstOrderCurveToSurface t) firstOrderSurfaceToBase O ε
  rw [covector_D, he, velocity, onOpen_epsilon _ _ _ (normalizedVelocity_epsilon t p ht), map_one]

theorem tangent (α : Fin 3 → Fin CycleQ2ProjectiveColumnFaces.N) (hO : IsAffineOpen O)
    (h : O ≤ CycleQ2CartierFaceEvaluation.overlap α) (k : Fin 3) :
    covector t O ht p hp (D ℂ _ (affineEquation α h t k)) = 0 := by
  rw [covector_D]
  change toClosed t O (velocity t O ht p hp ((firstOrderCurveToSurface t).app O _)) = 0
  rw [affineEquation_on_curve α hO h t k, map_zero, map_zero]

end CycleQ2CartierCurveVelocity
end
