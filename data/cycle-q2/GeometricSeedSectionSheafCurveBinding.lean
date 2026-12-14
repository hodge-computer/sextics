import Proposal.GeometricSeedSectionSheafLocal
import Proposal.GeometricSeedSectionSheafGlobal
import Proposal.GeometricMarkedCurveStructure
import Proposal.GeometricSpecializedCurveCoordinateChart
import Proposal.GeometricLiteralProjectiveBinding
import Proposal.GeometricSurfaceCurveCharts

/-!
# The image of section evaluation is the seed curve ideal on each chart

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The global evaluation has the original row image on every chart open

The finite dual frame reconstructs an arbitrary section of each original
ideal sheaf from its three literal generators. The unchanged functional
evaluates those generators to the original rows M*t. Thus its image on
every chart subopen is exactly the span of those actual row sections.

The native chart projection of the fixed twisted source is already an
isomorphism on every such subopen. Its surjectivity identifies the image
of the genuine global evaluation with the same original row span. The
curve parameter remains the same complex vector throughout.

Comparison with the structure-map kernel of the already defined
specialized projective curve is a subsequent, distinct step.
-/

noncomputable section

namespace CycleQ2SeedSectionSheafImage

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Matrix
open CycleQ2SegreFactorSequence CycleQ2SegreLinkageDuality
  CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2SeedSectionInverse
  CycleQ2SeedSectionBalance CycleQ2SeedSectionIdealComparison
  CycleQ2SeedSectionSheaf CycleQ2SeedSectionSheafSections
  CycleQ2SeedSectionSheafEvaluation CycleQ2SeedSectionSheafMono
  CycleQ2SeedSectionSheafIdealOverlap CycleQ2SeedSectionSheafLocal
  CycleQ2SeedSectionSheafGlobal

attribute [local instance] CycleQ2SeedSectionSheafSections.patchSectionsCommRing

/-- The literal original matrix rows, with the original complex vector. -/
def sectionRows (t : Fin 3 → ℂ) (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) : Fin 3 → Γ(Surface, V) :=
  fun a => chartSectionMap i V hi
    (((chartFactorData i).matrix *ᵥ
      (fun b => algebraMap ℂ (AffineRing i) (t b))) a)

theorem sectionRows_eq_mulVec (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) :
    sectionRows t i V hi =
      sectionMatrix i V hi *ᵥ (fun b => sectionConstant i V hi (t b)) := by
  funext a
  simp only [sectionRows, Matrix.mulVec, dotProduct, map_sum, map_mul,
    sectionMatrix, sectionConstant, RingHom.mapMatrix_apply]
  rfl

theorem sectionRows_span_eq_map (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) :
    Ideal.span (Set.range (sectionRows t i V hi)) =
      (rowIdeal (chartFactorData i)
        (fun b => algebraMap ℂ (AffineRing i) (t b))).map (chartSectionMap i V hi) := by
  rw [rowIdeal, Ideal.map_span, ← Set.range_comp] <;> rfl

section Generator

variable {R : Type} [CommRing R]

theorem leftGeneratorMap_functional (F : FactorData R) (t : Fin 3 → R) (a : Fin 3) :
    leftGeneratorMap F a ≫ functionalMap F t = scalarMap ((F.matrix *ᵥ t) a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change sectionFunctional F t (r • leftElement F a) = (F.matrix *ᵥ t) a * r
  rw [map_smul, sectionFunctional_left, smul_eq_mul, mul_comm]

theorem tilde_leftGeneratorMap_functional (F : FactorData R) (t : Fin 3 → R) (a : Fin 3) :
    tilde.map (R := CommRingCat.of R)
        (M := ModuleCat.of R R) (N := ModuleCat.of R F.leftIdeal) (leftGeneratorMap F a) ≫
      tilde.map (R := CommRingCat.of R)
        (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R) (functionalMap F t) =
      tilde.map (R := CommRingCat.of R)
        (M := ModuleCat.of R R) (N := ModuleCat.of R R) (scalarMap ((F.matrix *ᵥ t) a)) := by
  exact (tilde.map_comp (R := CommRingCat.of R)
    (M := ModuleCat.of R R) (N := ModuleCat.of R F.leftIdeal) (P := ModuleCat.of R R)
    (leftGeneratorMap F a) (functionalMap F t)).symm.trans
      (congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R =>
        tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R R) (N := ModuleCat.of R R) f)
        (leftGeneratorMap_functional F t a))

end Generator

private theorem generatorEvaluationOnSpec {R : Type} [CommRing R] (F : FactorData R)
    (v : Fin 3 → R) (a : Fin 3) :
    tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R R) (N := ModuleCat.of R F.leftIdeal)
        (leftGeneratorMap F a) ≫
      (tilde.map (R := CommRingCat.of R) (M := ModuleCat.of R F.leftIdeal) (N := ModuleCat.of R R)
        (functionalMap F v) ≫ (tildeSelf (R := CommRingCat.of R)).hom) =
      structureScalar (Spec (CommRingCat.of R)) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ((F.matrix *ᵥ v) a)) := by
  simp only [tildeSelf, Iso.refl_hom, Category.comp_id]
  exact (tilde_leftGeneratorMap_functional F v a).trans (tilde_scalarMap_structure ((F.matrix *ᵥ v) a))

private abbrev evaluationOnChart {R : Type} [CommRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) [IsOpenImmersion f] (F : FactorData R) (v : Fin 3 → R) (a : Fin 3) :=
  generatorAfterRestriction f _ _ _ (generatorEvaluationOnSpec F v a)

private abbrev originalChartEvaluation (t : Fin 3 → ℂ) (i a : Fin 3) :=
  evaluationOnChart (R := AffineRing i) (coordinateAffineChart 57 1 i.succ).hom
    (chartFactorData i) (fun b => algebraMap ℂ (AffineRing i) (t b)) a

/-- Restriction of the original affine generator evaluates to the indicated matrix row. -/
theorem chartLeftGenerator_evaluation (t : Fin 3 → ℂ) (i a : Fin 3) :
    type_of% (originalChartEvaluation t i a) := originalChartEvaluation t i a

private abbrev evaluationOnPatch {R : Type} [CommRing R] {Y : Scheme.{0}} (U : Y.Opens)
    (f : U.toScheme ⟶ Spec (CommRingCat.of R)) [IsOpenImmersion f] (F : FactorData R) (v : Fin 3 → R) (a : Fin 3) :=
  pushGenerator (Scheme.Modules.pushforward U.ι) _ _ _ (evaluationOnChart f F v a)

private abbrev originalPatchEvaluation (t : Fin 3 → ℂ) (i a : Fin 3) :=
  evaluationOnPatch (R := AffineRing i) (Patch i) (coordinateAffineChart 57 1 i.succ).hom
    (chartFactorData i) (fun b => algebraMap ℂ (AffineRing i) (t b)) a

theorem patchLeftGenerator_evaluation (t : Fin 3 → ℂ) (i a : Fin 3) :
    type_of% (originalPatchEvaluation t i a) := originalPatchEvaluation t i a

/-- The actual chart evaluation, normalized in the original section ring. -/
def evaluationCoordinate (t : Fin 3 → ℂ) (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) :
    Γ(idealPatch i, V) →ₗ[Γ(Surface, V)] Γ(Surface, V) :=
  patchMap (patchEvaluation t i) V hi

theorem generatorSection_evaluation (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (a : Fin 3) :
    evaluationCoordinate t i V hi (generatorSection i V hi a) = sectionRows t i V hi a := by
  have h := congrArg
    (fun f : patchStructure (Patch i) ⟶ patchStructure (Patch i) =>
      patchSectionsEquiv (Patch i) V hi
        (f.app V ((patchSectionsEquiv (Patch i) V hi).symm 1)))
    (patchLeftGenerator_evaluation t i a)
  change evaluationCoordinate t i V hi (generatorSection i V hi a) =
    patchSectionsEquiv (Patch i) V hi
      ((patchScalar i (((chartFactorData i).matrix *ᵥ
        (fun b => algebraMap ℂ (AffineRing i) (t b))) a)).app V
          ((patchSectionsEquiv (Patch i) V hi).symm 1)) at h
  rw [patchScalar_coordinate, RingEquiv.apply_symm_apply, mul_one] at h
  exact h

/-- Injectivity of the literal inclusion lifts its coordinate
reconstruction to an equality of original ideal-sheaf sections. -/
theorem idealSection_reconstruction (i : Fin 3) (V : Surface.Opens)
    (hi : V ≤ Patch i) (s : Γ(idealPatch i, V)) :
    s = ∑ q : Fin 3 × Fin 3,
      patchMap (patchFrameCoefficient i q) V hi s • generatorSection i V hi q.1 := by
  apply idealCoordinate_injective i V hi
  rw [map_sum]
  simp only [map_smul, generatorSection_coordinate, smul_eq_mul]
  rw [idealCoordinate_reconstruction]
  apply Finset.sum_congr rfl
  intro q _
  exact mul_comm _ _

theorem evaluationCoordinate_reconstruction (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (s : Γ(idealPatch i, V)) :
    evaluationCoordinate t i V hi s = ∑ q : Fin 3 × Fin 3,
      patchMap (patchFrameCoefficient i q) V hi s * sectionRows t i V hi q.1 := by
  conv_lhs => rw [idealSection_reconstruction i V hi s]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_smul, generatorSection_evaluation] <;> rfl

/-- No regularity or image premise is needed for this actual image computation. -/
theorem evaluationCoordinate_range (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) :
    LinearMap.range (evaluationCoordinate t i V hi) =
      Ideal.span (Set.range (sectionRows t i V hi)) := by
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    rw [evaluationCoordinate_reconstruction]
    apply Ideal.sum_mem
    intro q _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨q.1, rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact ⟨generatorSection i V hi a, generatorSection_evaluation t i V hi a⟩

/-- The section map of the already constructed genuine global morphism. -/
def globalEvaluationLinear (t : Fin 3 → ℂ) (V : Surface.Opens) :
    Γ(twistedIdeal, V) →ₗ[Γ(Surface, V)] Γ(Surface, V) :=
  ((globalEvaluation t).val.app (op V)).hom

theorem globalEvaluationLinear_on_patch (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (s : Γ(twistedIdeal, V)) :
    globalEvaluationLinear t V s =
      evaluationCoordinate t i V hi ((chartProjection i).app V s) :=
  globalEvaluation_on_patch t i V hi s

/-- CLOSED SOURCE-LEVEL ENDPOINT: the actual global evaluation has
exactly the original matrix-row image on every original chart subopen. -/
theorem globalEvaluationLinear_range (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) :
    LinearMap.range (globalEvaluationLinear t V) =
      Ideal.span (Set.range (sectionRows t i V hi)) := by
  have h : LinearMap.range (globalEvaluationLinear t V) =
      LinearMap.range (evaluationCoordinate t i V hi) := by
    apply le_antisymm
    · rintro _ ⟨s, rfl⟩
      exact ⟨(chartProjection i).app V s,
        (globalEvaluationLinear_on_patch t i V hi s).symm⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨s, rfl⟩ := chartProjection_app_surjective i V hi x
      exact ⟨s, globalEvaluationLinear_on_patch t i V hi s⟩
  rw [h, evaluationCoordinate_range]

theorem globalEvaluationLinear_range_matrix (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) :
    LinearMap.range (globalEvaluationLinear t V) =
      Ideal.span (Set.range
        (sectionMatrix i V hi *ᵥ (fun b => sectionConstant i V hi (t b)))) := by
  rw [globalEvaluationLinear_range t i V hi, sectionRows_eq_mulVec]

end CycleQ2SeedSectionSheafImage

end

/-!
## The existing specialized-curve rows in the original surface sections

The existing identity-on-polynomials graded equivalence carries the
normalized row fractions of the existing specialized curve to the
original Cartier coordinate fractions. Their actual projective sections
are exactly the rows already obtained as the global evaluation image.

Both the projective surface isomorphism and the specialized curve are the
previously defined objects. No second curve or surface model is introduced.
-/

noncomputable section

namespace CycleQ2SeedSectionCurveRows

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry MvPolynomial Matrix
open CycleQ2SeedTrace CycleQ2GeometricSurfaceAdjunction
  CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2SeedSectionBalance CycleQ2SeedSectionSheafImage
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2SurfaceCoordinateSections
  CycleQ2RelativeConstantSection CycleQ2RelativeCurveChart

/-- The existing graded equivalence sends each literal homogeneous
fraction to the fraction with the same numerator and denominator. -/
theorem literalCartierLocalizationEquiv_fraction (i : Fin 4) (n : ℕ)
    (p : WeightedPoly) (hp : p.IsWeightedHomogeneous CycleQ2CartierSurfaceGrading.weight n) :
    literalCartierLocalizationEquiv (X i.castSucc)
        (CycleQ2IncidenceDehomogenizedChart.homogeneousFraction seed i n p hp) =
      CycleQ2GeometricSurfaceDehomogenizedCharts.homogeneousFraction 57 1 i n p hp := by
  have hpoly (q : WeightedPoly) :
      literalToCartierGraded (CycleQ2IncidenceDehomogenizedChart.surfaceQuotient seed q) =
        CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1 q :=
    literalToCartierGraded_polynomial q
  apply HomogeneousLocalization.val_injective _
  change Localization.mk
      (literalToCartierGraded
        (CycleQ2IncidenceDehomogenizedChart.surfaceQuotient seed p))
      (⟨literalToCartierGraded
        ((CycleQ2IncidenceDehomogenizedChart.surfaceQuotient seed (X i.castSucc)) ^ n),
        ⟨n, by simp only [map_pow, hpoly]⟩⟩ :
        Submonoid.powers (CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1
          (X i.castSucc))) =
    Localization.mk (CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1 p)
      (⟨(CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1
        (X i.castSucc)) ^ n, ⟨n, rfl⟩⟩ :
        Submonoid.powers (CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1
          (X i.castSucc)))
  simp only [map_pow, hpoly]

/-- The unchanged original affine matrix evaluates the same specialized
row polynomial as the already defined curve quotient. -/
theorem affinePolynomial_relativeSection (t : Fin 3 → ℂ) (i a : Fin 3) :
    affinePolynomial i (relativeSectionPolynomial seed t a) =
      ((chartFactorData i).matrix *ᵥ
        (fun b => algebraMap ℂ (AffineRing i) (t b))) a := by
  simp only [relativeSectionPolynomial, map_sum, map_mul,
    Algebra.algebraMap_self, RingHom.id_apply,
    CycleQ2SeedConeSection.pointMatrixPolynomial_seed,
    affinePolynomial_constant, ← chartMatrix_polynomial, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro b _
  exact mul_comm _ _

theorem sectionRows_polynomial (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (a : Fin 3) :
    sectionRows t i V hi a =
      polynomialSection i V hi (relativeSectionPolynomial seed t a) :=
  congrArg (chartSectionMap i V hi) (affinePolynomial_relativeSection t i a).symm

/-- The actual seed coordinate ring, read in the original Cartier
structure sheaf through the existing graded localization equivalence. -/
def seedCoordinateSectionsEquiv (i : Fin 3) :
    CycleQ2IncidenceDehomogenizedChart.CoordinateRing seed i.succ ≃+*
      Γ(Surface, Patch i) :=
  (literalCartierLocalizationEquiv (X i.succ.castSucc)).trans
    (Proj.basicOpenIsoAway (CycleQ2CartierSurfaceGrading.surfaceGrade 57 1)
      (CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1
        (X i.succ.castSucc))
      (CycleQ2GeometricSurfaceDehomogenizedCharts.coordinate_mem_grade 57 1 i.succ)
      (by decide)).commRingCatIsoToRingEquiv

/-- The existing specialized normalized row is precisely the original
global-evaluation row section, with the same fixed complex vector. -/
theorem seedCoordinateSectionsEquiv_normalizedSection
    (t : Fin 3 → ℂ) (i a : Fin 3) :
    seedCoordinateSectionsEquiv i (normalizedSection seed t i.succ a) =
      sectionRows t i (Patch i) le_rfl a := by
  change (Proj.basicOpenIsoAway (CycleQ2CartierSurfaceGrading.surfaceGrade 57 1)
      (CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1
        (X i.succ.castSucc))
      (CycleQ2GeometricSurfaceDehomogenizedCharts.coordinate_mem_grade 57 1 i.succ)
      (by decide)).hom
    (literalCartierLocalizationEquiv (X i.succ.castSucc)
      (CycleQ2IncidenceDehomogenizedChart.homogeneousFraction seed i.succ 14
        (relativeSectionPolynomial seed t a)
        (relativeSectionPolynomial_homogeneous seed t a))) = _
  rw [literalCartierLocalizationEquiv_fraction, sectionRows_polynomial]
  have h := coordinatePolynomialSection_fraction 57 1 i.succ (Patch i) le_rfl 14
    (relativeSectionPolynomial seed t a) (relativeSectionPolynomial_homogeneous seed t a)
  simpa only [homOfLE_refl, op_id, Surface.presheaf.map_id,
    ConcreteCategory.id_apply, polynomialSection, chartSectionMap,
    affinePolynomial, coordinatePolynomialSection] using h.symm

/-- The kernel generators of the actual specialized quotient map become
exactly the original row-image ideal in the actual surface section ring. -/
theorem normalizedSectionIdeal_map_to_sections (t : Fin 3 → ℂ) (i : Fin 3) :
    (normalizedSectionIdeal seed t i.succ).map (seedCoordinateSectionsEquiv i).toRingHom =
      Ideal.span (Set.range (sectionRows t i (Patch i) le_rfl)) := by
  rw [normalizedSectionIdeal, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext a
  exact seedCoordinateSectionsEquiv_normalizedSection t i a

end CycleQ2SeedSectionCurveRows

end

/-!
## The evaluation image is the existing curve's actual chart kernel

The curve is the previously defined specialized projective curve. Its
existing closed immersion is composed with the already constructed
literalCartierProjectiveIso, so its target is exactly the surface carrying
the global evaluation. The original homogeneous quotient and actual Proj
structure map commute on each unchanged coordinate chart.

The resulting chart kernel is the same original row ideal as the image
of globalEvaluation. No replacement zero locus is defined.
-/

noncomputable section

namespace CycleQ2SeedSectionSheafCurveBinding

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry MvPolynomial
open CycleQ2GeometricSurfaceAdjunction CycleQ2SeedProjectiveImageCocycle
  CycleQ2SeedSectionSheafImage CycleQ2SeedSectionCurveRows
  CycleQ2SpecializedProjectiveCurve CycleQ2SpecializedCurveCoordinateChart
  CycleQ2RelativeCurveChart

attribute [local instance] CycleQ2SpecializedProjectiveCurve.nativePointSurfaceCommRing
  CycleQ2SpecializedProjectiveCurve.nativeSpecializedCurveCommRing

def curveGradedMap (t : Fin 3 → ℂ) :
    LiteralCartierGrade →+*ᵍ specializedCurveGrade seed t :=
  (specializedCurveRingMap seed t).comp literalFromCartierGraded

theorem curveGradedMap_irrelevant (t : Fin 3 → ℂ) :
    HomogeneousIdeal.irrelevant (specializedCurveGrade seed t) ≤
      (HomogeneousIdeal.irrelevant LiteralCartierGrade).map (curveGradedMap t) :=
  HomogeneousIdeal.irrelevant_le_map_comp
    (f := literalFromCartierGraded) (g := specializedCurveRingMap seed t)
    literalOriginal_irrelevant_le_map
    (irrelevant_le_map_specializedCurveRingMap seed t)

theorem curveToSurface_eq_map (t : Fin 3 → ℂ) :
    curveToSurface t = Proj.map (curveGradedMap t) (curveGradedMap_irrelevant t) :=
  (Proj.map_comp literalFromCartierGraded (specializedCurveRingMap seed t)
    literalOriginal_irrelevant_le_map (irrelevant_le_map_specializedCurveRingMap seed t)).symm

theorem curveGradedMap_coordinate (t : Fin 3 → ℂ) (i : Fin 3) :
    curveGradedMap t
        (CycleQ2GeometricSurfaceOverlap.coordinateDen 57 1 i.succ) =
      specializedCurveRingMap seed t
        (CycleQ2IncidenceDehomogenizedChart.surfaceQuotient seed (X i.succ.castSucc)) := by
  change specializedCurveRingMap seed t
      (literalFromCartierGraded
        (CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1 (X i.succ.castSucc))) = _
  rw [literalFromCartierGraded_polynomial] <;> rfl

theorem curveToSurface_preimage_patch (t : Fin 3 → ℂ) (i : Fin 3) :
    curveToSurface t ⁻¹ᵁ Patch i = specializedCoordinatePatch seed t i.succ := by
  rw [curveToSurface_eq_map]
  change Proj.map (curveGradedMap t) (curveGradedMap_irrelevant t) ⁻¹ᵁ
    Proj.basicOpen LiteralCartierGrade
      (CycleQ2GeometricSurfaceOverlap.coordinateDen 57 1 i.succ) = _
  rw [Proj.map_preimage_basicOpen, curveGradedMap_coordinate] <;> rfl

/-- The actual quotient map of homogeneous coordinate rings, with its
denominator named by the unchanged specialized curve coordinate. -/
def curveCoordinateMap (t : Fin 3 → ℂ) (i : Fin 3) :
    CycleQ2GeometricSurfaceDehomogenizedCharts.CoordinateRing 57 1 i.succ →+*
      SpecializedCoordinateRing seed t i.succ :=
  CycleQ2GeometricSurfaceCurveCharts.gradedAwayMapTo LiteralCartierGrade
    (specializedCurveGrade seed t) (curveGradedMap t)
    (CycleQ2GeometricSurfaceOverlap.coordinateDen 57 1 i.succ)
    (specializedCurveRingMap seed t
      (CycleQ2IncidenceDehomogenizedChart.surfaceQuotient seed (X i.succ.castSucc)))
    (curveGradedMap_coordinate t i)

theorem curveCoordinateMap_factor (t : Fin 3 → ℂ) (i : Fin 3) :
    curveCoordinateMap t i =
      (specializedCoordinateMap seed t i.succ).toRingHom.comp
        (literalCartierLocalizationEquiv (X i.succ.castSucc)).symm.toRingHom := by
  apply RingHom.ext
  intro z
  have hpoly : literalFromCartierGraded
      (CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1 (X i.succ.castSucc)) =
      CycleQ2IncidenceDehomogenizedChart.surfaceQuotient seed (X i.succ.castSucc) :=
    literalFromCartierGraded_polynomial (X i.succ.castSucc)
  have hfrom : Submonoid.powers
      (CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1 (X i.succ.castSucc)) ≤
      (Submonoid.powers
        (CycleQ2IncidenceDehomogenizedChart.surfaceQuotient seed (X i.succ.castSucc))).comap
          literalFromCartierGraded := by
    rintro _ ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    change (CycleQ2IncidenceDehomogenizedChart.surfaceQuotient seed (X i.succ.castSucc)) ^ n =
      literalFromCartierGraded
        ((CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1 (X i.succ.castSucc)) ^ n)
    rw [map_pow, hpoly]
  have hcurve : Submonoid.powers
      (CycleQ2IncidenceDehomogenizedChart.surfaceQuotient seed (X i.succ.castSucc)) ≤
      (Submonoid.powers (specializedCurveRingMap seed t
        (CycleQ2IncidenceDehomogenizedChart.surfaceQuotient seed (X i.succ.castSucc)))).comap
          (specializedCurveRingMap seed t) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    exact (map_pow (specializedCurveRingMap seed t) _ n).symm
  change HomogeneousLocalization.map (𝒜 := LiteralCartierGrade)
      (ℬ := specializedCurveGrade seed t)
      ((specializedCurveRingMap seed t).comp literalFromCartierGraded)
      (hfrom.trans (Submonoid.monotone_comap hcurve)) z =
    HomogeneousLocalization.map (𝒜 := LiteralOriginalGrade)
      (ℬ := specializedCurveGrade seed t) (specializedCurveRingMap seed t) hcurve
      (HomogeneousLocalization.map (𝒜 := LiteralCartierGrade) (ℬ := LiteralOriginalGrade)
        literalFromCartierGraded hfrom z)
  exact (HomogeneousLocalization.map_map
    (𝒜 := LiteralCartierGrade) (ℬ := LiteralOriginalGrade) (𝒞 := specializedCurveGrade seed t)
    (f := literalFromCartierGraded)
    (g := specializedCurveRingMap seed t) hfrom hcurve z).symm

def curveCoordinateSectionsEquiv (t : Fin 3 → ℂ) (i : Fin 3) :
    SpecializedCoordinateRing seed t i.succ ≃+*
      Γ(specializedCurve seed t, specializedCoordinatePatch seed t i.succ) :=
  (Proj.basicOpenIsoAway (specializedCurveGrade seed t)
    (specializedCurveRingMap seed t
      (CycleQ2IncidenceDehomogenizedChart.surfaceQuotient seed (X i.succ.castSucc)))
    ((specializedCurveRingMap seed t).2
      (CycleQ2IncidenceDehomogenizedChart.coordinate_mem_grade seed i.succ))
    (by decide)).commRingCatIsoToRingEquiv

def curveChartSectionMap (t : Fin 3 → ℂ) (i : Fin 3) :
    Γ(Surface, Patch i) →+*
      Γ(specializedCurve seed t, specializedCoordinatePatch seed t i.succ) :=
  ((curveToSurface t).appLE (Patch i) (specializedCoordinatePatch seed t i.succ)
    (curveToSurface_preimage_patch t i).symm.le).hom

/-- The structure-map component is the original specialized quotient
map under exactly the section equivalence used to bind the original rows. -/
theorem curveChartSectionMap_coordinate (t : Fin 3 → ℂ) (i : Fin 3)
    (z : CycleQ2IncidenceDehomogenizedChart.CoordinateRing seed i.succ) :
    curveChartSectionMap t i (seedCoordinateSectionsEquiv i z) =
      curveCoordinateSectionsEquiv t i (specializedCoordinateMap seed t i.succ z) := by
  have h := ConcreteCategory.congr_hom
    (CycleQ2GeometricSurfaceCurveCharts.gradedAwayMapTo_section LiteralCartierGrade
      (specializedCurveGrade seed t) (curveGradedMap t) (curveGradedMap_irrelevant t)
      (CycleQ2GeometricSurfaceOverlap.coordinateDen 57 1 i.succ)
      (specializedCurveRingMap seed t
        (CycleQ2IncidenceDehomogenizedChart.surfaceQuotient seed (X i.succ.castSucc)))
      (curveGradedMap_coordinate t i)
      (CycleQ2GeometricSurfaceDehomogenizedCharts.coordinate_mem_grade 57 1 i.succ))
    (literalCartierLocalizationEquiv (X i.succ.castSucc) z)
  simp only [← curveToSurface_eq_map] at h
  change curveChartSectionMap t i (seedCoordinateSectionsEquiv i z) =
    curveCoordinateSectionsEquiv t i (curveCoordinateMap t i
      (literalCartierLocalizationEquiv (X i.succ.castSucc) z)) at h
  rw [curveCoordinateMap_factor] at h
  exact h.trans (congrArg
    (fun w : CycleQ2IncidenceDehomogenizedChart.CoordinateRing seed i.succ =>
      curveCoordinateSectionsEquiv t i (specializedCoordinateMap seed t i.succ w))
    ((literalCartierLocalizationEquiv (X i.succ.castSucc)).symm_apply_apply z))

/-- Renaming the actual preimage open does not change the structure-map kernel. -/
theorem curveChartSectionMap_ker_eq (t : Fin 3 → ℂ) (i : Fin 3) :
    RingHom.ker (curveChartSectionMap t i) =
      RingHom.ker ((curveToSurface t).app (Patch i)).hom := by
  let h : specializedCoordinatePatch seed t i.succ ≤ curveToSurface t ⁻¹ᵁ Patch i :=
    (curveToSurface_preimage_patch t i).symm.le
  have he : homOfLE h = eqToHom (curveToSurface_preimage_patch t i).symm :=
    Subsingleton.elim _ _
  letI : IsIso (homOfLE h) := by rw [he]; infer_instance
  have hinj := (ConcreteCategory.bijective_of_isIso
    ((specializedCurve seed t).presheaf.map (homOfLE h).op)).injective
  ext a
  change (specializedCurve seed t).presheaf.map (homOfLE h).op
      ((curveToSurface t).app (Patch i) a) = 0 ↔
    (curveToSurface t).app (Patch i) a = 0
  constructor
  · intro ha
    apply hinj
    simpa only [map_zero] using ha
  · intro ha
    rw [ha, map_zero]

/-- CLOSED SOURCE-LEVEL ENDPOINT: this is the kernel of the actual
existing curve's structure map on the original surface coordinate open. -/
theorem curve_section_kernel (t : Fin 3 → ℂ) (i : Fin 3) :
    RingHom.ker ((curveToSurface t).app (Patch i)).hom =
      Ideal.span (Set.range (sectionRows t i (Patch i) le_rfl)) := by
  have hk : (RingHom.ker (curveChartSectionMap t i)).comap
      (seedCoordinateSectionsEquiv i).toRingHom = normalizedSectionIdeal seed t i.succ := by
    ext a
    change curveChartSectionMap t i (seedCoordinateSectionsEquiv i a) = 0 ↔ _
    rw [curveChartSectionMap_coordinate,
      (curveCoordinateSectionsEquiv t i).map_eq_zero_iff]
    rw [← specializedCoordinateMap_ker seed t i.succ] <;> rfl
  calc
    _ = RingHom.ker (curveChartSectionMap t i) := (curveChartSectionMap_ker_eq t i).symm
    _ = ((RingHom.ker (curveChartSectionMap t i)).comap
        (seedCoordinateSectionsEquiv i).toRingHom).map
          (seedCoordinateSectionsEquiv i).toRingHom :=
      (Ideal.map_comap_of_surjective (seedCoordinateSectionsEquiv i).toRingHom
        (seedCoordinateSectionsEquiv i).surjective _).symm
    _ = _ := by rw [hk, normalizedSectionIdeal_map_to_sections]

theorem globalEvaluation_range_eq_curve_kernel (t : Fin 3 → ℂ) (i : Fin 3) :
    LinearMap.range (globalEvaluationLinear t (Patch i)) =
      RingHom.ker ((curveToSurface t).app (Patch i)).hom := by
  rw [globalEvaluationLinear_range t i (Patch i) le_rfl, curve_section_kernel]

end CycleQ2SeedSectionSheafCurveBinding

end
