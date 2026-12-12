import Proposal.GeometricCartierEdgeDivisor
import Proposal.GeometricFirstOrderCurveCoordinateFiber
import Proposal.GeometricProjectiveCartierSpecialization
import Proposal.GeometricLiteralMovingDivisorCover
import Proposal.GeometricCartierContractedEdges
import Proposal.GeometricLiteralAbelJacobiEvaluationVelocity
import Proposal.GeometricLiteralAbelJacobiEvaluationNormalized

/-!
# The first-order velocity on the marked Cartier cover

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-! The common vertices on the marked surface pair a moving projective chart
with a native Cartier chart. Prepared for fqlx with OpenAI ChatGPT assistance. -/
noncomputable section
namespace CycleQ2CartierCommonCover

open AlgebraicGeometry CycleQ2CartierMarkedSurfaceFiber CycleQ2ProjectiveCartierSpecialization
  CycleQ2ProjectiveColumnFaces CycleQ2LiteralMovingDivisorChern CycleQ2SeedProjectiveImageCocycle

abbrev Index := Fin N × VertexIndex

def closedOpen (i : Index) : Surface.Opens := signedInclusion ⁻¹ᵁ markedAtlas i.1 ⊓ pivotCover i.2

theorem closedOpen_le_coordinate (i : Index) : closedOpen i ≤ CycleQ2SeedProjectiveImageCocycle.Patch i.2.1.2 :=
  (show closedOpen i ≤ CycleQ2LiteralNativeGaugeSections.cover i.2.1 from inf_le_right.trans inf_le_left).trans
    (cover_le_patch i.2.1)

end CycleQ2CartierCommonCover

namespace CycleQ2CartierResidueComparison

open CycleQ2ProjectiveColumnFaces (N grad)
open CycleQ2GenericDoublePoleAtlas (indices)
open CycleQ2IncidenceChartDerivatives (chartIndex)

/-- The native coordinate chart of a vertex of the common cover. -/
abbrev nativeChart (i : CycleQ2CartierCommonCover.Index) : Fin 4 := i.2.1.2.succ

private def gradientCoordinate : Fin 4 → Option (Fin 3) := Fin.lastCases none some

private theorem gradientCoordinate_index (i j : Fin 4) :
    i.predAbove (chartIndex i (gradientCoordinate j)) = j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The first three gradient indices on each coordinate chart denote the
remaining weight-one coordinates. The fourth denotes the weight-two coordinate. -/
def movingVertex (m : Fin N) : Fin 4 × Option (Fin 3) :=
  let d := indices (grad m)
  (d.1, gradientCoordinate d.2)

theorem movingVertex_gradient (m : Fin N) :
    indices.symm ((movingVertex m).1, (movingVertex m).1.predAbove
      (chartIndex (movingVertex m).1 (movingVertex m).2)) = grad m := by
  apply indices.injective
  rw [Equiv.apply_symm_apply]
  let d := indices (grad m)
  change (d.1, d.1.predAbove (chartIndex d.1 (gradientCoordinate d.2))) = d
  rw [gradientCoordinate_index]

end CycleQ2CartierResidueComparison

namespace CycleQ2CartierCurveVelocity

open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2FirstOrderSurface CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts
  CycleQ2FirstOrderCurveSeedFiber CycleQ2CartierMarkedSurfaceFiber CycleQ2CartierEdgeDivisor
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2SpecializedCurveCoordinateChart
  CycleQ2SpecializedProjectiveCurve CycleQ2GeometricSurfaceAdjunction CycleQ2SeedProjectiveImageCocycle
open CycleQ2LiteralAbelJacobiEvaluationFiber (germ_preimage_coordinate)

private abbrev seedPt := seedPoint (57 : ℂ) Complex.I

/-- Pullback along the original closed marked divisor sends each surface coordinate
patch to the corresponding affine coordinate patch of the marked curve. -/
theorem markedDivisor_preimage_coordinate (t : Fin 3 → ℂ) (i : Fin 3) :
    (markedDivisor t) ⁻¹ᵁ Patch i = specializedCoordinatePatch seedPt t i.succ := by
  rw [markedDivisor, Scheme.Hom.comp_preimage, specializedCoordinatePatch_eq_preimage]
  apply congrArg (fun U => (specializedCurveToSurface seedPt t) ⁻¹ᵁ U)
  change Proj.map literalFromCartierGraded literalOriginal_irrelevant_le_map ⁻¹ᵁ
    Proj.basicOpen LiteralCartierGrade (CycleQ2GeometricSurfaceOverlap.coordinateDen 57 1 i.succ) = _
  rw [Proj.map_preimage_basicOpen]
  exact congrArg (Proj.basicOpen _) (literalFromCartierGraded_polynomial (X i.succ.castSucc))

variable (t : Fin 3 → ℂ) (O : firstOrderSurface.Opens)

abbrev germOpen := (firstOrderCurveToSurface t) ⁻¹ᵁ O
abbrev closedOpenOnCurve := (markedDivisor t) ⁻¹ᵁ (signedInclusion ⁻¹ᵁ O)

theorem closed_square : closedOpenOnCurve t O = (seedCurveToFirstOrderCurve t) ⁻¹ᵁ (germOpen t O) :=
  congrArg (fun g : specializedCurve seedPt t ⟶ firstOrderSurface => g ⁻¹ᵁ O) (markedDivisor_inclusion t)

/-- Containment in a coordinate patch on the closed surface determines
where the normalized velocity can be evaluated on the first-order curve. -/
theorem coordinate_of_patch (j : Fin 3) (h : signedInclusion ⁻¹ᵁ O ≤ CycleQ2SeedProjectiveImageCocycle.Patch j) :
    germOpen t O ≤ firstOrderCurveCoordinateOpen t j.succ := by
  have h₂ : closedOpenOnCurve t O ≤ (markedDivisor t) ⁻¹ᵁ
      CycleQ2SeedProjectiveImageCocycle.Patch j := (markedDivisor t).preimage_mono h
  rw [closed_square, markedDivisor_preimage_coordinate,
    ← germ_preimage_coordinate t j.succ] at h₂
  intro x hx
  obtain ⟨y, rfl⟩ := (seedCurveToFirstOrderCurve t).surjective x
  exact h₂ (show y ∈ (seedCurveToFirstOrderCurve t) ⁻¹ᵁ (germOpen t O) from hx)

theorem on_coordinate (i : CycleQ2CartierCommonCover.Index) (h : signedInclusion ⁻¹ᵁ O ≤ CycleQ2CartierCommonCover.closedOpen i) :
    germOpen t O ≤ firstOrderCurveCoordinateOpen t i.2.1.2.succ :=
  coordinate_of_patch t O i.2.1.2 (h.trans (CycleQ2CartierCommonCover.closedOpen_le_coordinate i))

end CycleQ2CartierCurveVelocity
end

/-! Restrict the normalized velocity of the first-order curve along the moving
Cartier immersion. Prepared for fqlx with OpenAI ChatGPT assistance. -/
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
