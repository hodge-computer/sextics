import Proposal.GeometricCartierContractedEdges
import Proposal.GeometricCartierClosedCover
import Proposal.GeometricLiteralAbelJacobiEvaluationVelocity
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
abbrev targetRing := Sec (curveBase t) (closedOpenOnCurve t O)

theorem over_germ : firstOrderCurveToSurface t ≫ markedBase = germStructure t := (Category.assoc _ _ _).symm

def toGerm : Sec markedBase O →ₐ[ℂ] GermRing t (germOpen t O) where
  toRingHom := ((firstOrderCurveToSurface t).app O).hom
  commutes' z := by
    change (firstOrderCurveToSurface t).app O (coefficientOn firstOrderSurface.sheaf (schemeCoefficient markedBase) O z) =
      coefficientOn (firstOrderCurve t).sheaf (germCoefficient t) (germOpen t O) z
    rw [coefficientOn_app, over_germ t]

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

/-- The contraction of the actual moving numerator has a surface lift with
the specified curve coefficient for the normalized velocity of this chart. -/
theorem affine_residue_coefficient (α : Fin 3 → Fin CycleQ2ProjectiveColumnFaces.N)
    (hO : IsAffineOpen O) (h : O ≤ CycleQ2CartierFaceEvaluation.overlap α) (a k : Fin 3) :
    ∃ (b : deRhamSec signedBase (signedInclusion ⁻¹ᵁ O) 1)
      (z : deRhamSec signedBase (signedInclusion ⁻¹ᵁ O) 2),
      CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap (toCurve t (signedInclusion ⁻¹ᵁ O)) 1 b =
        CycleQ2ThreefoldContractionAlongMap.along 1 (coefficient t O) (covector t O ht p hp)
          (CycleQ2CartierContractedEdges.affineEdge α h a k) ∧
      CycleQ2CartierContractedEdges.affineNumerator α hO h t a k -
        reduction O (affineEquation α h t k) • z =
          -(deRhamWedge ℂ _ 1 1 (CycleQ2ColumnCartierFaces.embedOne
            (D ℂ _ (reduction O (affineEquation α h t k)))) b) :=
  CycleQ2CartierContractedEdges.affineNumerator_residue_lift α hO h t a k (covector t O ht p hp)
    (unit_time t O ht p hp) (tangent t O ht p hp α hO h k)

end CycleQ2CartierCurveVelocity
end

#print axioms CycleQ2CartierCurveVelocity.affine_residue_coefficient
