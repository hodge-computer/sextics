import Proposal.GeometricLiteralGradedReduction
import Proposal.GeometricGradedAwaySpecialization
import Proposal.GeometricDualNumberFlatness
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Flatness of the projective deformation over the dual numbers

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The original deformation on the actual projective Cartier charts

The fixed-coordinate graded presentation gives a projective scheme.
Its actual reduction is a closed immersion of the original projective
surface. The twelve original Cartier-by-coordinate chart rings receive
surjective reduction maps from homogeneous chart rings of this scheme.
Their affine scheme squares commute with the actual closed-fibre map.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveDeformation

open MvPolynomial CategoryTheory AlgebraicGeometry HomogeneousLocalization
  CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2ConormalJacobian
  CycleQ2GeometricSeedNormalIdeals CycleQ2GeometricCartierNormalLift
  CycleQ2CartierSurfaceGrading CycleQ2CartierProjectiveCover
  CycleQ2LiteralGradedDeformation CycleQ2LiteralGradedDeformationEquiv
  CycleQ2LiteralGradedReduction CycleQ2GradedAwaySpecialization
  CycleQ2ProjectiveCartierIdeal

/-- The projectivization of the original F - epsilon B* deformation. -/
def projectiveDeformation : Scheme := Proj deformationGrade

theorem reduction_irrelevant_le :
    HomogeneousIdeal.irrelevant (surfaceGrade 57 1) ≤
      (HomogeneousIdeal.irrelevant deformationGrade).map reductionGraded := by
  change (HomogeneousIdeal.irrelevant (surfaceGrade 57 1)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant deformationGrade).map reductionGraded).toIdeal
  apply (HomogeneousIdeal.toIdeal_irrelevant_le (surfaceGrade 57 1)).mpr
  intro n hn x hx
  obtain ⟨y,hy,rfl⟩ := reduction_homogeneous_surjective n x hx
  exact Ideal.mem_map_of_mem reductionGraded
    (HomogeneousIdeal.mem_irrelevant_of_mem deformationGrade hn hy)

/-- This is induced by the original reduction, with its literal surface. -/
def closedFiber : projectiveSurface 57 1 ⟶ projectiveDeformation :=
  Proj.map reductionGraded reduction_irrelevant_le

instance closedFiber_isClosedImmersion : IsClosedImmersion closedFiber :=
  CycleQ2GeometricLiteralSurface.projMap_isClosedImmersion deformationGrade
    (surfaceGrade 57 1) reductionGraded reduction_irrelevant_le
    reduction_homogeneous_surjective

@[simp] theorem closedFiber_preimage_basicOpen (p : GradedDeformation) :
    closedFiber ⁻¹ᵁ Proj.basicOpen deformationGrade p =
      Proj.basicOpen (surfaceGrade 57 1) (reduction p) := rfl

def cartierElement (a : Fin 4) : GradedDeformation :=
  polynomialInGraded (CycleQ2LiteralCartierSplittings.coverPolynomial a)

theorem cartierElement_homogeneous (a : Fin 4) :
    cartierElement a ∈ deformationGrade (coverDegree a) := by
  have hp : CycleQ2LiteralCartierSplittings.coverPolynomial a ∈ PolynomialGrade (coverDegree a) := by
    fin_cases a
    · exact originalG1_homogeneous 57
    · exact originalG2_homogeneous
    · exact originalF1_homogeneous 57
    · exact originalF2_homogeneous
  exact quotientMap_mem_grade (includePolynomial_homogeneous hp)

theorem reduction_cartierElement (a : Fin 4) :
    reduction (cartierElement a) = coverElement 57 1 a := by
  rw [cartierElement, reduction_polynomial]
  fin_cases a <;> rfl

def coordinateElement (l : Fin 3) : GradedDeformation :=
  coordinate (CycleQ2SeedQuotientFiniteFree.remainingIndex l)

theorem coordinateElement_homogeneous (l : Fin 3) :
    coordinateElement l ∈ deformationGrade 1 := by
  have h := coordinate_mem_grade (CycleQ2SeedQuotientFiniteFree.remainingIndex l)
  fin_cases l <;> exact h

theorem reduction_coordinateElement (l : Fin 3) :
    reduction (coordinateElement l) =
      CycleQ2GeometricSurfaceCoordinates.coordinateElement 57 1 l := by
  have hc (i : Fin 5) : coordinate i = polynomialInGraded (X i) := by
    simp [coordinate, polynomialInGraded, includePolynomial]
  change reduction (coordinate _) = _
  rw [hc, reduction_polynomial]
  rfl

def chartDenominator (a : Fin 4) (l : Fin 3) : GradedDeformation :=
  cartierElement a * coordinateElement l

theorem chartDenominator_homogeneous (a : Fin 4) (l : Fin 3) :
    chartDenominator a l ∈ deformationGrade (coverDegree a + 1) :=
  SetLike.mul_mem_graded (cartierElement_homogeneous a) (coordinateElement_homogeneous l)

theorem reduction_chartDenominator (a : Fin 4) (l : Fin 3) :
    reductionGraded (chartDenominator a l) = refinedDenominator 57 1 a l := by
  change reduction (cartierElement a * coordinateElement l) = _
  rw [map_mul, reduction_cartierElement, reduction_coordinateElement]
  rfl

abbrev ChartRing (a : Fin 4) (l : Fin 3) :=
  Away deformationGrade (chartDenominator a l)

def chartOpen (a : Fin 4) (l : Fin 3) : projectiveDeformation.Opens :=
  Proj.basicOpen deformationGrade (chartDenominator a l)

/-- Reduction targets the exact existing native Cartier chart ring. -/
def chartReduction (a : Fin 4) (l : Fin 3) :
    ChartRing a l →+* RefinedRing 57 1 a l :=
  awayMapOfEq reductionGraded (chartDenominator a l)
    (refinedDenominator 57 1 a l) (reduction_chartDenominator a l)

theorem chartReduction_mk (a : Fin 4) (l : Fin 3) (n : ℕ)
    (p : GradedDeformation) (hp : p ∈ deformationGrade (n • (coverDegree a + 1))) :
    chartReduction a l (Away.mk deformationGrade (chartDenominator_homogeneous a l) n p hp) =
      Away.mk (surfaceGrade 57 1) (refinedDenominator_homogeneous 57 1 a l) n
        (reduction p) (reductionGraded.2 hp) :=
  awayMapOfEq_mk reductionGraded _ _ (reduction_chartDenominator a l)
    (chartDenominator_homogeneous a l) (refinedDenominator_homogeneous 57 1 a l) n p hp

theorem chartReduction_surjective (a : Fin 4) (l : Fin 3) :
    Function.Surjective (chartReduction a l) := by
  intro x
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective (surfaceGrade 57 1)
    (refinedDenominator_homogeneous 57 1 a l) x
  obtain ⟨q,hq,rfl⟩ := reduction_homogeneous_surjective _ p hp
  exact ⟨Away.mk deformationGrade (chartDenominator_homogeneous a l) n q hq,
    chartReduction_mk a l n q hq⟩

theorem closedFiber_preimage_chartOpen (a : Fin 4) (l : Fin 3) :
    closedFiber ⁻¹ᵁ chartOpen a l = refinedOpen 57 1 a l := by
  change Proj.basicOpen (surfaceGrade 57 1) (reductionGraded (chartDenominator a l)) = _
  rw [reduction_chartDenominator]
  rfl

/-- The affine reduction is the ring map of the genuine Proj square. -/
@[reassoc] theorem chartReduction_scheme_square (a : Fin 4) (l : Fin 3) :
    Proj.awayι (surfaceGrade 57 1) (refinedDenominator 57 1 a l)
        (refinedDenominator_homogeneous 57 1 a l) (by omega) ≫ closedFiber =
      Spec.map (CommRingCat.ofHom (chartReduction a l)) ≫
        Proj.awayι deformationGrade (chartDenominator a l)
          (chartDenominator_homogeneous a l) (by omega) :=
  awayι_comp_map_of_eq reductionGraded reduction_irrelevant_le _ _
    (reduction_chartDenominator a l) (by omega)
    (chartDenominator_homogeneous a l) (refinedDenominator_homogeneous 57 1 a l)

instance chartReduction_isClosedImmersion (a : Fin 4) (l : Fin 3) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (chartReduction a l))) :=
  IsClosedImmersion.spec_of_surjective _ (chartReduction_surjective a l)

end CycleQ2LiteralProjectiveDeformation

end

/-!
## Faithful epsilon kernels on the twelve actual projective charts

These are kernels of the native chart reductions of the original
projective deformation. Their generator is the original weight-zero
epsilon. Localization torsion is retained in both kernel and annihilator
calculations. The resulting coefficient equivalence uses the genuine
reduced multiplication action, with no flatness assumption supplied.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveKernel

open HomogeneousLocalization CycleQ2CartierSurfaceGrading CycleQ2ProjectiveCartierIdeal
  CycleQ2GeometricSeedNormalIdeals CycleQ2LiteralGradedDeformation
  CycleQ2LiteralGradedReduction CycleQ2LiteralProjectiveDeformation

/-- The original epsilon is already homogeneous of degree zero. -/
def chartEpsilon (a : Fin 4) (l : Fin 3) : ChartRing a l :=
  fromZeroRingHom deformationGrade (Submonoid.powers (chartDenominator a l))
    ⟨epsilonElement, epsilonElement_mem_grade⟩

theorem chartEpsilon_val (a : Fin 4) (l : Fin 3) :
    (chartEpsilon a l).val =
      algebraMap GradedDeformation (Localization.Away (chartDenominator a l)) epsilonElement := rfl

theorem chartReduction_mk_eq_zero_iff (a : Fin 4) (l : Fin 3) (n : ℕ)
    (p : GradedDeformation) (hp : p ∈ deformationGrade (n • (coverDegree a + 1))) :
    chartReduction a l (Away.mk deformationGrade (chartDenominator_homogeneous a l) n p hp) = 0 ↔
      ∃ k : ℕ, reduction (chartDenominator a l ^ k * p) = 0 := by
  rw [chartReduction_mk, HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero,
    Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨⟨b,hb⟩,hz⟩
    obtain ⟨k,rfl⟩ := hb
    refine ⟨k, ?_⟩
    rw [map_mul, map_pow]
    change reductionGraded (chartDenominator a l) ^ k * reduction p = 0
    rw [reduction_chartDenominator]
    exact hz
  · rintro ⟨k,hk⟩
    refine ⟨⟨refinedDenominator 57 1 a l ^ k,
      Submonoid.pow_mem _ (Submonoid.mem_powers _) _⟩, ?_⟩
    rw [map_mul, map_pow] at hk
    change reductionGraded (chartDenominator a l) ^ k * reduction p = 0 at hk
    rwa [reduction_chartDenominator] at hk

theorem chartKernel_eq_comap (a : Fin 4) (l : Fin 3) :
    RingHom.ker (chartReduction a l) =
      ((RingHom.ker reduction.toRingHom).map
        (algebraMap GradedDeformation (Localization.Away (chartDenominator a l)))).comap
        (algebraMap (ChartRing a l) (Localization.Away (chartDenominator a l))) := by
  ext x
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective deformationGrade (chartDenominator_homogeneous a l) x
  change chartReduction a l (Away.mk deformationGrade (chartDenominator_homogeneous a l) n p hp) = 0 ↔ _
  rw [chartReduction_mk_eq_zero_iff]
  change (∃ k : ℕ, reduction (chartDenominator a l ^ k * p) = 0) ↔
    (Away.mk deformationGrade (chartDenominator_homogeneous a l) n p hp).val ∈
      (RingHom.ker reduction.toRingHom).map
        (algebraMap GradedDeformation (Localization.Away (chartDenominator a l)))
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_mem_map_algebraMap_iff]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨chartDenominator a l ^ k, ⟨k,rfl⟩, hk⟩
  · rintro ⟨t,⟨k,rfl⟩,hk⟩
    exact ⟨k,hk⟩

/-- The actual native kernel is generated by the original epsilon. -/
theorem chartKernel_principal (a : Fin 4) (l : Fin 3) :
    RingHom.ker (chartReduction a l) = Ideal.span ({chartEpsilon a l} : Set (ChartRing a l)) := by
  rw [chartKernel_eq_comap, reduction_kernel_principal, Ideal.map_span, Set.image_singleton,
    ← chartEpsilon_val]
  exact CycleQ2GradedLocalizationProjection.principalIdeal_comap_val deformationGrade
    (chartDenominator_homogeneous a l) (chartEpsilon a l)

/-- No cancellation of chart denominators is assumed: the two sides use
exactly the same surviving localization torsion. -/
theorem chartEpsilon_mul_eq_zero_iff (a : Fin 4) (l : Fin 3) (x : ChartRing a l) :
    chartEpsilon a l * x = 0 ↔ chartReduction a l x = 0 := by
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective deformationGrade (chartDenominator_homogeneous a l) x
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_zero, chartEpsilon_val, Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff,
    chartReduction_mk_eq_zero_iff]
  constructor
  · rintro ⟨⟨b,hb⟩,hz⟩
    obtain ⟨k,rfl⟩ := hb
    refine ⟨k, (epsilon_mul_eq_zero_iff _).mp ?_⟩
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hz
  · rintro ⟨k,hk⟩
    refine ⟨⟨chartDenominator a l ^ k,
      Submonoid.pow_mem _ (Submonoid.mem_powers _) _⟩, ?_⟩
    have hz := (epsilon_mul_eq_zero_iff _).mpr hk
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hz

theorem chartReduction_epsilon (a : Fin 4) (l : Fin 3) :
    chartReduction a l (chartEpsilon a l) = 0 := by
  apply (chartEpsilon_mul_eq_zero_iff a l _).mp
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_zero, chartEpsilon_val,
    ← map_mul, epsilonElement_square, map_zero]

theorem chartKernel_mul_zero (a : Fin 4) (l : Fin 3) (x y : ChartRing a l)
    (hx : chartReduction a l x = 0) (hy : chartReduction a l y = 0) : x * y = 0 := by
  have hx' : x ∈ Ideal.span ({chartEpsilon a l} : Set (ChartRing a l)) := by
    rw [← chartKernel_principal]
    exact hx
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton'.mp hx'
  rw [mul_assoc, (chartEpsilon_mul_eq_zero_iff a l y).mpr hy, mul_zero]

/-- A lift is used only to define the coefficient map. Its independence
is proved from the actual annihilator identity below. -/
def chartLift (a : Fin 4) (l : Fin 3) (x : RefinedRing 57 1 a l) : ChartRing a l :=
  (chartReduction_surjective a l x).choose

theorem chartLift_reduction (a : Fin 4) (l : Fin 3) (x : RefinedRing 57 1 a l) :
    chartReduction a l (chartLift a l x) = x := (chartReduction_surjective a l x).choose_spec

def epsilonCoefficient (a : Fin 4) (l : Fin 3) (x : RefinedRing 57 1 a l) : ChartRing a l :=
  chartEpsilon a l * chartLift a l x

theorem epsilonCoefficient_of_reduction (a : Fin 4) (l : Fin 3) (x : ChartRing a l) :
    epsilonCoefficient a l (chartReduction a l x) = chartEpsilon a l * x := by
  apply sub_eq_zero.mp
  rw [epsilonCoefficient, ← mul_sub, chartEpsilon_mul_eq_zero_iff,
    map_sub, chartLift_reduction, sub_self]

theorem reduction_epsilonCoefficient (a : Fin 4) (l : Fin 3) (x : RefinedRing 57 1 a l) :
    chartReduction a l (epsilonCoefficient a l x) = 0 := by
  rw [epsilonCoefficient, map_mul, chartReduction_epsilon, zero_mul]

local instance chartReductionAlgebra (a : Fin 4) (l : Fin 3) :
    Algebra (ChartRing a l) (RefinedRing 57 1 a l) := (chartReduction a l).toAlgebra

def epsilonLinear (a : Fin 4) (l : Fin 3) : RefinedRing 57 1 a l →ₗ[ChartRing a l] ChartRing a l where
  toFun := epsilonCoefficient a l
  map_add' x y := by
    obtain ⟨u,rfl⟩ := chartReduction_surjective a l x
    obtain ⟨v,rfl⟩ := chartReduction_surjective a l y
    rw [← map_add, epsilonCoefficient_of_reduction, epsilonCoefficient_of_reduction,
      epsilonCoefficient_of_reduction, mul_add]
  map_smul' z x := by
    obtain ⟨u,rfl⟩ := chartReduction_surjective a l x
    change epsilonCoefficient a l (chartReduction a l z * chartReduction a l u) =
      z * epsilonCoefficient a l (chartReduction a l u)
    rw [← map_mul, epsilonCoefficient_of_reduction, epsilonCoefficient_of_reduction]
    ring

theorem epsilonCoefficient_injective (a : Fin 4) (l : Fin 3) :
    Function.Injective (epsilonCoefficient a l) := by
  intro x y hxy
  apply sub_eq_zero.mp
  obtain ⟨u,hu⟩ := chartReduction_surjective a l (x - y)
  rw [← hu]
  apply (chartEpsilon_mul_eq_zero_iff a l u).mp
  rw [← epsilonCoefficient_of_reduction, hu]
  change epsilonLinear a l (x - y) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hxy

/-- The faithful coefficient module is the original reduced chart ring,
with exactly the scalar action induced by the original reduction. -/
def epsilonKernelEquiv (a : Fin 4) (l : Fin 3) :
    RefinedRing 57 1 a l ≃ₗ[ChartRing a l] RingHom.ker (chartReduction a l) :=
  LinearEquiv.ofBijective
    ((epsilonLinear a l).codRestrict _ (reduction_epsilonCoefficient a l)) (by
      constructor
      · intro x y hxy
        exact epsilonCoefficient_injective a l (congrArg Subtype.val hxy)
      · rintro ⟨z,hz⟩
        have hm : z ∈ Ideal.span ({chartEpsilon a l} : Set (ChartRing a l)) := by
          rw [← chartKernel_principal]
          exact hz
        obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.mp hm
        refine ⟨chartReduction a l u, Subtype.ext ?_⟩
        change epsilonCoefficient a l (chartReduction a l u) = z
        rw [epsilonCoefficient_of_reduction, mul_comm, hu])

end CycleQ2LiteralProjectiveKernel

end

/-!
## Reduction commutes with the actual degree-zero chart projection

The map on ordinary localizations and the map on native projective
chart rings are induced by the same original graded reduction. Their
square with the actual degree-zero projections commutes. The ordinary
localization kernel is also the original principal square-zero ideal.
Consequently projection is multiplicative on elements whose reductions
are genuine native chart fractions.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveProjection

open HomogeneousLocalization CycleQ2CartierSurfaceGrading CycleQ2ProjectiveCartierIdeal
  CycleQ2GeometricSeedNormalIdeals CycleQ2LiteralGradedDeformation
  CycleQ2LiteralGradedReduction CycleQ2LiteralProjectiveDeformation
  CycleQ2LiteralProjectiveKernel CycleQ2GradedLocalizationProjection

abbrev OrdinaryThick (a : Fin 4) (l : Fin 3) := Localization.Away (chartDenominator a l)
abbrev OrdinaryClosed (a : Fin 4) (l : Fin 3) := Localization.Away (refinedDenominator 57 1 a l)

def ordinaryReduction (a : Fin 4) (l : Fin 3) : OrdinaryThick a l →+* OrdinaryClosed a l :=
  IsLocalization.map (M := Submonoid.powers (chartDenominator a l))
    (T := Submonoid.powers (refinedDenominator 57 1 a l))
    (OrdinaryClosed a l) reduction.toRingHom (by
    rintro y ⟨n,rfl⟩
    change reduction (chartDenominator a l ^ n) ∈ Submonoid.powers (refinedDenominator 57 1 a l)
    rw [map_pow]
    change reductionGraded (chartDenominator a l) ^ n ∈ _
    rw [reduction_chartDenominator]
    exact ⟨n,rfl⟩)

theorem ordinaryReduction_fraction (a : Fin 4) (l : Fin 3) (n : ℕ) (p : GradedDeformation) :
    ordinaryReduction a l (fraction (chartDenominator a l) n p) =
      fraction (refinedDenominator 57 1 a l) n (reduction p) := by
  unfold ordinaryReduction fraction
  rw [IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  change reduction (chartDenominator a l ^ n) = refinedDenominator 57 1 a l ^ n
  rw [map_pow]
  exact congrArg (fun x => x ^ n) (reduction_chartDenominator a l)

theorem ordinaryReduction_val (a : Fin 4) (l : Fin 3) (x : ChartRing a l) :
    ordinaryReduction a l x.val = (chartReduction a l x).val := by
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective deformationGrade (chartDenominator_homogeneous a l) x
  rw [chartReduction_mk, Away.val_mk, Away.val_mk, Localization.mk_eq_mk', Localization.mk_eq_mk']
  exact ordinaryReduction_fraction a l n p

theorem reduction_projected_numerator (n : ℕ) (p : GradedDeformation) :
    reduction (GradedRing.proj deformationGrade n p) =
      GradedRing.proj (surfaceGrade 57 1) n (reduction p) :=
  reductionGraded.map_directSumDecompose

def thickProjection (a : Fin 4) (l : Fin 3) : OrdinaryThick a l →+ ChartRing a l :=
  degreeZeroAddHom deformationGrade (chartDenominator_homogeneous a l)

def closedProjection (a : Fin 4) (l : Fin 3) : OrdinaryClosed a l →+ RefinedRing 57 1 a l :=
  degreeZeroAddHom (surfaceGrade 57 1) (refinedDenominator_homogeneous 57 1 a l)

theorem thickProjection_val (a : Fin 4) (l : Fin 3) (x : ChartRing a l) :
    thickProjection a l x.val = x :=
  degreeZero_val deformationGrade (chartDenominator_homogeneous a l) x

theorem closedProjection_val (a : Fin 4) (l : Fin 3) (x : RefinedRing 57 1 a l) :
    closedProjection a l x.val = x :=
  degreeZero_val (surfaceGrade 57 1) (refinedDenominator_homogeneous 57 1 a l) x

/-- The cross-ring projection square uses the original graded reduction,
including all possible localization torsion. -/
theorem projection_reduction (a : Fin 4) (l : Fin 3) (z : OrdinaryThick a l) :
    chartReduction a l (thickProjection a l z) =
      closedProjection a l (ordinaryReduction a l z) := by
  obtain ⟨n,p,rfl⟩ := exists_fraction (chartDenominator a l) z
  change chartReduction a l (degreeZero deformationGrade (chartDenominator_homogeneous a l)
      (fraction (chartDenominator a l) n p)) = _
  rw [degreeZero_fraction, ordinaryReduction_fraction]
  change chartReduction a l (projectedFraction deformationGrade (chartDenominator_homogeneous a l) n p) =
    degreeZero (surfaceGrade 57 1) (refinedDenominator_homogeneous 57 1 a l)
      (fraction (refinedDenominator 57 1 a l) n (reduction p))
  rw [degreeZero_fraction]
  unfold projectedFraction
  rw [chartReduction_mk]
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk, Localization.mk_eq_mk']
  congr 1
  exact reduction_projected_numerator _ p

theorem ordinaryReduction_fraction_eq_zero_iff (a : Fin 4) (l : Fin 3) (n : ℕ)
    (p : GradedDeformation) :
    ordinaryReduction a l (fraction (chartDenominator a l) n p) = 0 ↔
      ∃ k : ℕ, reduction (chartDenominator a l ^ k * p) = 0 := by
  rw [ordinaryReduction_fraction, fraction, IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨⟨b,hb⟩,hz⟩
    obtain ⟨k,rfl⟩ := hb
    refine ⟨k, ?_⟩
    rw [map_mul, map_pow]
    change reductionGraded (chartDenominator a l) ^ k * reduction p = 0
    rw [reduction_chartDenominator]
    exact hz
  · rintro ⟨k,hk⟩
    refine ⟨⟨refinedDenominator 57 1 a l ^ k,
      Submonoid.pow_mem _ (Submonoid.mem_powers _) _⟩, ?_⟩
    rw [map_mul, map_pow] at hk
    change reductionGraded (chartDenominator a l) ^ k * reduction p = 0 at hk
    rwa [reduction_chartDenominator] at hk

theorem ordinaryKernel_principal (a : Fin 4) (l : Fin 3) :
    RingHom.ker (ordinaryReduction a l) =
      Ideal.span ({algebraMap GradedDeformation (OrdinaryThick a l) epsilonElement} :
        Set (OrdinaryThick a l)) := by
  have he : RingHom.ker (ordinaryReduction a l) = (RingHom.ker reduction.toRingHom).map
      (algebraMap GradedDeformation (OrdinaryThick a l)) := by
    ext z
    obtain ⟨n,p,rfl⟩ := exists_fraction (chartDenominator a l) z
    change ordinaryReduction a l (fraction (chartDenominator a l) n p) = 0 ↔ _
    rw [ordinaryReduction_fraction_eq_zero_iff, fraction, IsLocalization.mk'_mem_map_algebraMap_iff]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨chartDenominator a l ^ k, ⟨k,rfl⟩, hk⟩
    · rintro ⟨t,⟨k,rfl⟩,hk⟩
      exact ⟨k,hk⟩
  rw [he, reduction_kernel_principal, Ideal.map_span, Set.image_singleton]

theorem ordinaryKernel_mul_zero (a : Fin 4) (l : Fin 3) (x y : OrdinaryThick a l)
    (hx : ordinaryReduction a l x = 0) (hy : ordinaryReduction a l y = 0) : x * y = 0 := by
  have hx' : x ∈ Ideal.span ({algebraMap GradedDeformation (OrdinaryThick a l) epsilonElement} :
      Set (OrdinaryThick a l)) := by rw [← ordinaryKernel_principal]; exact hx
  have hy' : y ∈ Ideal.span ({algebraMap GradedDeformation (OrdinaryThick a l) epsilonElement} :
      Set (OrdinaryThick a l)) := by rw [← ordinaryKernel_principal]; exact hy
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton'.mp hx'
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton'.mp hy'
  calc
    _ = (u * v) * algebraMap GradedDeformation (OrdinaryThick a l)
        (epsilonElement * epsilonElement) := by rw [map_mul]; ring
    _ = 0 := by rw [epsilonElement_square, map_zero, mul_zero]

/-- Projection becomes multiplicative on the subring whose original
reductions are degree-zero fractions. This is the condition satisfied
by a genuine splitting evaluated on the native projective chart. -/
theorem thickProjection_mul (a : Fin 4) (l : Fin 3) (x y : OrdinaryThick a l)
    (hx : ordinaryReduction a l x = (chartReduction a l (thickProjection a l x)).val)
    (hy : ordinaryReduction a l y = (chartReduction a l (thickProjection a l y)).val) :
    thickProjection a l (x * y) = thickProjection a l x * thickProjection a l y := by
  have hdx : ordinaryReduction a l (x - (thickProjection a l x).val) = 0 := by
    rw [map_sub, ordinaryReduction_val, hx, sub_self]
  have hdy : ordinaryReduction a l (y - (thickProjection a l y).val) = 0 := by
    rw [map_sub, ordinaryReduction_val, hy, sub_self]
  have hzero := ordinaryKernel_mul_zero a l (x - (thickProjection a l x).val)
    (y - (thickProjection a l y).val) hdx hdy
  have hprod : x * y = (thickProjection a l x).val * y +
      x * (thickProjection a l y).val - (thickProjection a l x).val * (thickProjection a l y).val := by
    linear_combination hzero
  rw [hprod, map_sub, map_add]
  change degreeZero deformationGrade (chartDenominator_homogeneous a l)
        ((thickProjection a l x).val * y) +
      degreeZero deformationGrade (chartDenominator_homogeneous a l)
        (x * (thickProjection a l y).val) -
      degreeZero deformationGrade (chartDenominator_homogeneous a l)
        ((thickProjection a l x).val * (thickProjection a l y).val) = _
  rw [degreeZero_mul_homogeneous, degreeZero_homogeneous_mul,
    degreeZero_mul_homogeneous, degreeZero_val]
  change thickProjection a l x * thickProjection a l y +
    thickProjection a l x * thickProjection a l y -
    thickProjection a l x * thickProjection a l y = _
  abel

end CycleQ2LiteralProjectiveProjection

end

/-!
## The chosen original splittings on the native projective charts

Each existing singleton cone splitting is extended along the actual
coordinate localization, after transport through the fixed-coordinate
equivalence of the original deformation. Projecting this extension on
degree-zero inputs gives an actual ring splitting of the native
projective reduction. The chosen singleton splitting is retained.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveSplittings

open CycleQ2CartierSurfaceGrading CycleQ2ProjectiveCartierIdeal CycleQ2GeometricCartierNormalLift
  CycleQ2GeometricSeedNormalIdeals CycleQ2LiteralGradedDeformation
  CycleQ2LiteralGradedDeformationEquiv CycleQ2LiteralGradedReduction
  CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveKernel
  CycleQ2LiteralProjectiveProjection CycleQ2LiteralCartierTransitionBinding
  CycleQ2LiteralCartierSplittings CycleQ2LiteralCartierOverlapSplittings
  CycleQ2GeometricSurfaceFirstOrder

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra

def originalThickBaseMap (a : Fin 4) (l : Fin 3) : ThickBase →+* OrdinaryThick a l :=
  (algebraMap GradedDeformation (OrdinaryThick a l)).comp fromOriginal.toRingHom

def originalClosedBaseMap (a : Fin 4) (l : Fin 3) : ClosedBase →+* OrdinaryClosed a l :=
  (algebraMap (SurfaceRing 57 1) (OrdinaryClosed a l)).comp closedAlgEquiv.toRingHom

theorem fromOriginal_denominator (a : Fin 4) :
    fromOriginal (thickDenominator {a}) = cartierElement a := by
  change fromOriginal (originalPolynomial (polynomialProduct {a})) = _
  rw [fromOriginal_polynomial]
  simp only [polynomialProduct, Finset.prod_singleton]
  rfl

theorem closedAlgEquiv_denominator (a : Fin 4) :
    closedAlgEquiv (closedDenominator {a}) = coverElement 57 1 a := by
  exact (denominator_binding {a}).trans (by simp only [coverProduct, Finset.prod_singleton])

theorem originalThickBaseMap_denominator_unit (a : Fin 4) (l : Fin 3) :
    IsUnit (originalThickBaseMap a l (thickDenominator {a})) := by
  change IsUnit (algebraMap GradedDeformation (OrdinaryThick a l)
    (fromOriginal (thickDenominator {a})))
  rw [fromOriginal_denominator]
  exact IsLocalization.Away.isUnit_of_dvd (chartDenominator a l) ⟨coordinateElement l,rfl⟩

theorem originalClosedBaseMap_denominator_unit (a : Fin 4) (l : Fin 3) :
    IsUnit (originalClosedBaseMap a l (closedDenominator {a})) := by
  change IsUnit (algebraMap (SurfaceRing 57 1) (OrdinaryClosed a l)
    (closedAlgEquiv (closedDenominator {a})))
  rw [closedAlgEquiv_denominator]
  exact IsLocalization.Away.isUnit_of_dvd (refinedDenominator 57 1 a l)
    ⟨CycleQ2GeometricSurfaceCoordinates.coordinateElement 57 1 l,rfl⟩

def originalThickMap (a : Fin 4) (l : Fin 3) : Thick {a} →+* OrdinaryThick a l :=
  IsLocalization.Away.lift (g := originalThickBaseMap a l) (thickDenominator {a})
    (originalThickBaseMap_denominator_unit a l)

def originalClosedMap (a : Fin 4) (l : Fin 3) : ClosedRing {a} →+* OrdinaryClosed a l :=
  IsLocalization.Away.lift (g := originalClosedBaseMap a l) (closedDenominator {a})
    (originalClosedBaseMap_denominator_unit a l)

theorem originalThickMap_base (a : Fin 4) (l : Fin 3) (z : ThickBase) :
    originalThickMap a l (@Algebra.algebraMap ThickBase (Thick {a})
      (inferInstance : CommSemiring ThickBase) (inferInstance : Semiring (Thick {a})) inferInstance z) =
      originalThickBaseMap a l z :=
  IsLocalization.Away.lift_eq (thickDenominator {a}) (originalThickBaseMap_denominator_unit a l) z

theorem originalClosedMap_base (a : Fin 4) (l : Fin 3) (z : ClosedBase) :
    originalClosedMap a l (algebraMap ClosedBase (ClosedRing {a}) z) =
      originalClosedBaseMap a l z :=
  IsLocalization.Away.lift_eq (closedDenominator {a}) (originalClosedBaseMap_denominator_unit a l) z

theorem ordinaryReduction_base (a : Fin 4) (l : Fin 3) (z : GradedDeformation) :
    ordinaryReduction a l (algebraMap GradedDeformation (OrdinaryThick a l) z) =
      algebraMap (SurfaceRing 57 1) (OrdinaryClosed a l) (CycleQ2LiteralGradedReduction.reduction z) :=
  IsLocalization.map_eq _ z

theorem originalThickMap_reduction (a : Fin 4) (l : Fin 3) (z : Thick {a}) :
    ordinaryReduction a l (originalThickMap a l z) = originalClosedMap a l (reductionMap {a} z) := by
  have he : (ordinaryReduction a l).comp (originalThickMap a l) =
      (originalClosedMap a l).comp (reductionMap {a}).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (thickDenominator {a}))
    apply RingHom.ext
    intro x
    change ordinaryReduction a l (originalThickMap a l _) = originalClosedMap a l (reductionMap {a} _)
    rw [originalThickMap_base, reductionMap_base, originalClosedMap_base]
    change ordinaryReduction a l (algebraMap GradedDeformation (OrdinaryThick a l) (fromOriginal x)) =
      algebraMap (SurfaceRing 57 1) (OrdinaryClosed a l)
        (closedAlgEquiv (CycleQ2GeometricSurfaceFirstOrder.reduction equation perturbation x))
    rw [ordinaryReduction_base, reduction_eq_original, toOriginal_fromOriginal]
  exact RingHom.congr_fun he z

/-- The original singleton splitting, evaluated on original surface
functions and then extended into the coordinate-localized deformation. -/
def splittingBase (a : Fin 4) (l : Fin 3) : SurfaceRing 57 1 →+* OrdinaryThick a l :=
  (originalThickMap a l).comp ((splitting {a} (by simp)).toRingHom.comp
    ((algebraMap ClosedBase (ClosedRing {a})).comp closedAlgEquiv.symm.toRingHom))

theorem splittingBase_reduction (a : Fin 4) (l : Fin 3) (x : SurfaceRing 57 1) :
    ordinaryReduction a l (splittingBase a l x) =
      algebraMap (SurfaceRing 57 1) (OrdinaryClosed a l) x := by
  change ordinaryReduction a l (originalThickMap a l
      (splitting {a} (by simp) (algebraMap ClosedBase (ClosedRing {a}) (closedAlgEquiv.symm x)))) = _
  rw [originalThickMap_reduction]
  change originalClosedMap a l (algebraMap (Thick {a}) (ClosedRing {a})
    (splitting {a} (by simp) _)) = _
  rw [splitting_reduction, originalClosedMap_base]
  change algebraMap (SurfaceRing 57 1) (OrdinaryClosed a l)
    (closedAlgEquiv (closedAlgEquiv.symm x)) = _
  rw [AlgEquiv.apply_symm_apply]

theorem ordinaryReduction_surjective (a : Fin 4) (l : Fin 3) :
    Function.Surjective (ordinaryReduction a l) := by
  intro x
  obtain ⟨n,p,rfl⟩ := CycleQ2GradedLocalizationProjection.exists_fraction (refinedDenominator 57 1 a l) x
  obtain ⟨q,hq⟩ := CycleQ2LiteralGradedReduction.reduction_surjective p
  exact ⟨CycleQ2GradedLocalizationProjection.fraction (chartDenominator a l) n q,
    (ordinaryReduction_fraction a l n q).trans (congrArg
      (CycleQ2GradedLocalizationProjection.fraction (refinedDenominator 57 1 a l) n) hq)⟩

theorem isUnit_of_ordinaryReduction (a : Fin 4) (l : Fin 3) (z : OrdinaryThick a l)
    (hz : IsUnit (ordinaryReduction a l z)) : IsUnit z := by
  obtain ⟨u,hu⟩ := hz
  obtain ⟨b,hb⟩ := ordinaryReduction_surjective a l (↑(u⁻¹) : OrdinaryClosed a l)
  have hk : ordinaryReduction a l (z * b - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hb, ← hu, Units.mul_inv, sub_self]
  have hn : IsNilpotent (z * b - 1) :=
    ⟨2, by rw [pow_two]; exact ordinaryKernel_mul_zero a l _ _ hk hk⟩
  have hp : IsUnit (z * b) := by
    have hi := hn.isUnit_add_one
    simpa only [sub_add_cancel] using hi
  exact isUnit_of_mul_isUnit_left hp

theorem splittingBase_denominator_unit (a : Fin 4) (l : Fin 3) :
    IsUnit (splittingBase a l (refinedDenominator 57 1 a l)) := by
  apply isUnit_of_ordinaryReduction a l
  rw [splittingBase_reduction]
  exact IsLocalization.Away.algebraMap_isUnit (refinedDenominator 57 1 a l)

/-- The same chosen cone splitting extended along the actual new denominator. -/
def ordinarySplitting (a : Fin 4) (l : Fin 3) : OrdinaryClosed a l →+* OrdinaryThick a l :=
  IsLocalization.Away.lift (g := splittingBase a l) (refinedDenominator 57 1 a l)
    (splittingBase_denominator_unit a l)

theorem ordinarySplitting_base (a : Fin 4) (l : Fin 3) (x : SurfaceRing 57 1) :
    ordinarySplitting a l (algebraMap (SurfaceRing 57 1) (OrdinaryClosed a l) x) = splittingBase a l x :=
  IsLocalization.Away.lift_eq _ (splittingBase_denominator_unit a l) x

theorem ordinarySplitting_reduction (a : Fin 4) (l : Fin 3) (x : OrdinaryClosed a l) :
    ordinaryReduction a l (ordinarySplitting a l x) = x := by
  have he : (ordinaryReduction a l).comp (ordinarySplitting a l) = RingHom.id (OrdinaryClosed a l) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (refinedDenominator 57 1 a l))
    apply RingHom.ext
    intro z
    change ordinaryReduction a l (ordinarySplitting a l _) = _
    rw [ordinarySplitting_base, splittingBase_reduction]
    rfl
  exact RingHom.congr_fun he x

theorem projectedSplitting_reduction (a : Fin 4) (l : Fin 3) (x : RefinedRing 57 1 a l) :
    chartReduction a l (thickProjection a l (ordinarySplitting a l x.val)) = x := by
  rw [projection_reduction, ordinarySplitting_reduction, closedProjection_val]

/-- An actual splitting on the genuine homogeneous-localization ring,
constructed from the already chosen original cone splitting. -/
def projectiveSplitting (a : Fin 4) (l : Fin 3) :
    RefinedRing 57 1 a l →+* ChartRing a l where
  toFun x := thickProjection a l (ordinarySplitting a l x.val)
  map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero, map_zero]
  map_one' := by
    rw [HomogeneousLocalization.val_one, map_one]
    simpa only [HomogeneousLocalization.val_one] using thickProjection_val a l 1
  map_add' x y := by rw [HomogeneousLocalization.val_add, map_add, map_add]
  map_mul' x y := by
    rw [HomogeneousLocalization.val_mul, map_mul]
    apply thickProjection_mul a l
    · rw [ordinarySplitting_reduction, projectedSplitting_reduction]
    · rw [ordinarySplitting_reduction, projectedSplitting_reduction]

theorem projectiveSplitting_reduction (a : Fin 4) (l : Fin 3) (x : RefinedRing 57 1 a l) :
    chartReduction a l (projectiveSplitting a l x) = x := projectedSplitting_reduction a l x

end CycleQ2LiteralProjectiveSplittings

end

/-!
## The projected splittings preserve the actual complex coefficients

Both scalar structures are induced by the actual degree-zero coefficient
rings and the actual Proj structure morphisms. The existing chosen cone
splittings, their ordinary extensions, and their native projective
projections preserve these coefficients. Thus the projected splittings
are genuine complex-algebra splittings of the original chart reductions.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveComplexSplittings

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
  CycleQ2GeometricSeedNormalIdeals CycleQ2CartierSurfaceGrading CycleQ2ProjectiveCartierIdeal
  CycleQ2LiteralGradedDeformation CycleQ2LiteralGradedDeformationEquiv
  CycleQ2LiteralGradedReduction CycleQ2LiteralProjectiveDeformation
  CycleQ2LiteralProjectiveProjection CycleQ2LiteralProjectiveSplittings
  CycleQ2LiteralCartierOverlapSplittings CycleQ2LiteralCartierSplittings

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra

def thickCoefficient (a : Fin 4) (l : Fin 3) : ℂ →+* ChartRing a l :=
  (fromZeroRingHom deformationGrade (Submonoid.powers (chartDenominator a l))).comp
    (algebraMap ℂ (deformationGrade 0))

def closedCoefficient (a : Fin 4) (l : Fin 3) : ℂ →+* RefinedRing 57 1 a l :=
  CycleQ2GeometricSurfaceCoefficients.basicOpenCoefficient 57 1 (refinedDenominator 57 1 a l)

def deformationToComplex : projectiveDeformation ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero deformationGrade ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (deformationGrade 0)))

/-- The chosen deformed coefficients are exactly those of its Proj map. -/
theorem chart_deformationToComplex (a : Fin 4) (l : Fin 3) :
    Proj.awayι deformationGrade (chartDenominator a l) (chartDenominator_homogeneous a l)
        (by omega) ≫ deformationToComplex = Spec.map (CommRingCat.ofHom (thickCoefficient a l)) := by
  rw [deformationToComplex, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

theorem thickCoefficient_val (a : Fin 4) (l : Fin 3) (c : ℂ) :
    (thickCoefficient a l c).val = algebraMap ℂ (OrdinaryThick a l) c := rfl

theorem closedCoefficient_val (a : Fin 4) (l : Fin 3) (c : ℂ) :
    (closedCoefficient a l c).val = algebraMap ℂ (OrdinaryClosed a l) c := rfl

theorem originalThickMap_complex (a : Fin 4) (l : Fin 3) (c : ℂ) :
    originalThickMap a l (algebraMap ℂ (Thick {a}) c) =
      algebraMap ℂ (OrdinaryThick a l) c := by
  rw [IsScalarTower.algebraMap_apply ℂ ThickBase (Thick {a}), originalThickMap_base]
  change algebraMap GradedDeformation (OrdinaryThick a l)
    (fromOriginal (algebraMap ℂ ThickBase c)) = _
  rw [fromOriginal.commutes]
  exact (IsScalarTower.algebraMap_apply ℂ GradedDeformation (OrdinaryThick a l) c).symm

theorem splittingBase_complex (a : Fin 4) (l : Fin 3) (c : ℂ) :
    CycleQ2LiteralProjectiveSplittings.splittingBase a l (algebraMap ℂ (SurfaceRing 57 1) c) =
      algebraMap ℂ (OrdinaryThick a l) c := by
  change originalThickMap a l (splitting {a} (by simp)
    (algebraMap ClosedBase (ClosedRing {a}) (closedAlgEquiv.symm (algebraMap ℂ (SurfaceRing 57 1) c)))) = _
  rw [closedAlgEquiv.symm.commutes,
    ← IsScalarTower.algebraMap_apply ℂ ClosedBase (ClosedRing {a}),
    (splitting {a} (by simp)).commutes, originalThickMap_complex]

theorem ordinarySplitting_complex (a : Fin 4) (l : Fin 3) (c : ℂ) :
    ordinarySplitting a l (algebraMap ℂ (OrdinaryClosed a l) c) =
      algebraMap ℂ (OrdinaryThick a l) c := by
  rw [IsScalarTower.algebraMap_apply ℂ (SurfaceRing 57 1) (OrdinaryClosed a l),
    ordinarySplitting_base, splittingBase_complex]

/-- The native splitting preserves the coefficients of the actual two
projective structure morphisms, with no scalar structure postulated. -/
theorem projectiveSplitting_complex (a : Fin 4) (l : Fin 3) (c : ℂ) :
    projectiveSplitting a l (closedCoefficient a l c) = thickCoefficient a l c := by
  change thickProjection a l (ordinarySplitting a l (closedCoefficient a l c).val) = _
  rw [closedCoefficient_val, ordinarySplitting_complex, ← thickCoefficient_val]
  exact thickProjection_val a l _

theorem chartReduction_complex (a : Fin 4) (l : Fin 3) (c : ℂ) :
    chartReduction a l (thickCoefficient a l c) = closedCoefficient a l c := by
  apply HomogeneousLocalization.val_injective
  rw [← ordinaryReduction_val, thickCoefficient_val, closedCoefficient_val,
    IsScalarTower.algebraMap_apply ℂ GradedDeformation (OrdinaryThick a l), ordinaryReduction_base,
    CycleQ2LiteralGradedReduction.reduction.commutes]
  exact (IsScalarTower.algebraMap_apply ℂ (SurfaceRing 57 1) (OrdinaryClosed a l) c).symm

local instance thickComplexAlgebra (a : Fin 4) (l : Fin 3) : Algebra ℂ (ChartRing a l) :=
  (thickCoefficient a l).toAlgebra

local instance closedComplexAlgebra (a : Fin 4) (l : Fin 3) : Algebra ℂ (RefinedRing 57 1 a l) :=
  (closedCoefficient a l).toAlgebra

def chartReductionAlgHom (a : Fin 4) (l : Fin 3) : ChartRing a l →ₐ[ℂ] RefinedRing 57 1 a l where
  __ := chartReduction a l
  commutes' := chartReduction_complex a l

def projectiveSplittingAlgHom (a : Fin 4) (l : Fin 3) : RefinedRing 57 1 a l →ₐ[ℂ] ChartRing a l where
  __ := projectiveSplitting a l
  commutes' := projectiveSplitting_complex a l

theorem projectiveSplittingAlgHom_reduction (a : Fin 4) (l : Fin 3) (x : RefinedRing 57 1 a l) :
    chartReductionAlgHom a l (projectiveSplittingAlgHom a l x) = x :=
  projectiveSplitting_reduction a l x

end CycleQ2LiteralProjectiveComplexSplittings

end

/-!
## The twelve original affine charts cover the actual deformation

Every relevant homogeneous prime of the original graded deformation
contains its actual square-zero epsilon ideal. It therefore descends
through the proved graded reduction to a relevant homogeneous prime of
the original surface. This proves surjectivity of the actual closed-fibre
map on points. Pulling back the existing twelve-open cover then proves
that the twelve genuine deformed charts cover the whole projectivization.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveDeformationCover

open TopologicalSpace CategoryTheory AlgebraicGeometry CycleQ2CartierSurfaceGrading
  CycleQ2LiteralGradedDeformation CycleQ2LiteralGradedReduction
  CycleQ2LiteralProjectiveDeformation CycleQ2ProjectiveCartierIdeal
  CycleQ2LiteralProjectiveComplexSplittings

/-- This uses the original epsilon square, hence the original reduction
kernel, rather than an assumed nilpotence statement about a new ideal. -/
theorem reduction_kernel_le_prime (x : ProjectiveSpectrum deformationGrade) :
    RingHom.ker reduction.toRingHom ≤ x.asHomogeneousIdeal.toIdeal := by
  rw [reduction_kernel_principal]
  apply Ideal.span_le.mpr
  rintro z (rfl : z = epsilonElement)
  apply x.isPrime.mem_of_pow_mem 2
  rw [pow_two, epsilonElement_square]
  exact x.asHomogeneousIdeal.toIdeal.zero_mem

theorem mappedPrime_comap (x : ProjectiveSpectrum deformationGrade) :
    (x.asHomogeneousIdeal.map reductionGraded).comap reductionGraded = x.asHomogeneousIdeal := by
  apply HomogeneousIdeal.toIdeal_injective
  change (x.asHomogeneousIdeal.toIdeal.map reduction.toRingHom).comap reduction.toRingHom = _
  rw [Ideal.comap_map_of_surjective reduction.toRingHom reduction_surjective]
  exact sup_eq_left.mpr (reduction_kernel_le_prime x)

/-- A genuine point of the original closed surface, obtained by mapping
the actual homogeneous prime through the actual graded reduction. -/
def reducedPoint (x : ProjectiveSpectrum deformationGrade) : ProjectiveSpectrum (surfaceGrade 57 1) where
  asHomogeneousIdeal := x.asHomogeneousIdeal.map reductionGraded
  isPrime := Ideal.map_isPrime_of_surjective reduction_surjective (reduction_kernel_le_prime x)
  not_irrelevant_le h := by
    apply x.not_irrelevant_le
    change (HomogeneousIdeal.irrelevant deformationGrade).toIdeal ≤ x.asHomogeneousIdeal.toIdeal
    apply (HomogeneousIdeal.toIdeal_irrelevant_le deformationGrade).mpr
    intro n hn z hz
    have hm : reductionGraded z ∈ HomogeneousIdeal.irrelevant (surfaceGrade 57 1) :=
      HomogeneousIdeal.mem_irrelevant_of_mem (surfaceGrade 57 1) hn (reductionGraded.2 hz)
    have hx : z ∈ (x.asHomogeneousIdeal.map reductionGraded).comap reductionGraded := h hm
    rwa [mappedPrime_comap] at hx

theorem closedFiber_reducedPoint (x : ProjectiveSpectrum deformationGrade) :
    closedFiber (reducedPoint x) = x := by
  apply ProjectiveSpectrum.ext
  exact mappedPrime_comap x

theorem closedFiber_surjective : Function.Surjective closedFiber :=
  fun x => ⟨reducedPoint x, closedFiber_reducedPoint x⟩

/-- The actual native deformation charts used for the splittings form
an atlas over the entire original square-zero projectivization. -/
theorem deformation_chartOpen_cover :
    (⨆ a : Fin 4, ⨆ l : Fin 3, chartOpen a l) = ⊤ := by
  apply top_le_iff.mp
  intro x _
  obtain ⟨y,rfl⟩ := closedFiber_surjective x
  have hy : y ∈ (⨆ a : Fin 4, ⨆ l : Fin 3, refinedOpen 57 1 a l) := by
    rw [literal_refinedOpen_cover]
    trivial
  obtain ⟨a,ha⟩ := Opens.mem_iSup.mp hy
  obtain ⟨l,hl⟩ := Opens.mem_iSup.mp ha
  apply Opens.mem_iSup.mpr
  refine ⟨a, Opens.mem_iSup.mpr ⟨l, ?_⟩⟩
  change y ∈ closedFiber ⁻¹ᵁ chartOpen a l
  rw [closedFiber_preimage_chartOpen]
  exact hl

/-- The global closed-fibre map respects the original complex structure
morphisms, as witnessed on the actual twelve affine charts. -/
theorem closedFiber_overComplex :
    closedFiber ≫ deformationToComplex =
      CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1 := by
  have hc : IsOpenCover (fun i : Fin 4 × Fin 3 => refinedOpen 57 1 i.1 i.2) :=
    .mk (by simpa only [iSup_prod] using literal_refinedOpen_cover)
  refine Scheme.Cover.hom_ext ((CycleQ2CartierProjectiveCover.projectiveSurface 57 1).openCoverOfIsOpenCover
    (fun i : Fin 4 × Fin 3 => refinedOpen 57 1 i.1 i.2) hc)
    (closedFiber ≫ deformationToComplex) (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1) ?_
  intro i
  apply (cancel_epi (Proj.basicOpenIsoSpec (surfaceGrade 57 1)
    (refinedDenominator 57 1 i.1 i.2) (refinedDenominator_homogeneous 57 1 i.1 i.2)
    (by omega)).inv).mp
  change Proj.awayι (surfaceGrade 57 1) (refinedDenominator 57 1 i.1 i.2)
      (refinedDenominator_homogeneous 57 1 i.1 i.2) (by omega) ≫
        closedFiber ≫ deformationToComplex =
    Proj.awayι (surfaceGrade 57 1) (refinedDenominator 57 1 i.1 i.2)
      (refinedDenominator_homogeneous 57 1 i.1 i.2) (by omega) ≫
        CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1
  rw [chartReduction_scheme_square_assoc, chart_deformationToComplex,
    CycleQ2GeometricSurfaceCoefficients.awayι_projectiveToComplex, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact chartReduction_complex i.1 i.2 c

end CycleQ2LiteralProjectiveDeformationCover

end

/-!
## The original projective deformation is flat over the dual-number base

The actual degree-zero epsilon defines the dual-number coefficient map.
On every one of the twelve original native charts, its annihilator is
its principal ideal, by the already proved original kernel identities.
The dual-number flatness criterion therefore proves genuine flatness of
each chart ring and hence of the actual projective structure morphism.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveDualFamily

open scoped DualNumber
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
  CycleQ2LiteralGradedDeformation CycleQ2LiteralProjectiveDeformation
  CycleQ2LiteralProjectiveKernel CycleQ2LiteralProjectiveDeformationCover

def zeroEpsilon : deformationGrade 0 := ⟨epsilonElement,epsilonElement_mem_grade⟩

theorem zeroEpsilon_square : zeroEpsilon * zeroEpsilon = 0 :=
  Subtype.ext epsilonElement_square

/-- Both the complex coefficients and epsilon are the actual degree-zero
coefficients of the original graded presentation. -/
def dualCoefficient : ℂ[ε] →ₐ[ℂ] deformationGrade 0 :=
  TrivSqZeroExt.lift (Algebra.ofId ℂ (deformationGrade 0))
    (zeroEpsilon • (Algebra.ofId ℂ (deformationGrade 0)).toLinearMap)
    (by
      intro x y
      change (zeroEpsilon * algebraMap ℂ (deformationGrade 0) x) *
        (zeroEpsilon * algebraMap ℂ (deformationGrade 0) y) = 0
      calc
        _ = (zeroEpsilon * zeroEpsilon) *
            (algebraMap ℂ (deformationGrade 0) x * algebraMap ℂ (deformationGrade 0) y) := by ring
        _ = 0 := by rw [zeroEpsilon_square, zero_mul])
    (by
      intro x y
      change zeroEpsilon * algebraMap ℂ (deformationGrade 0) (x * y) =
        algebraMap ℂ (deformationGrade 0) x * (zeroEpsilon * algebraMap ℂ (deformationGrade 0) y)
      rw [map_mul]
      ring)
    (by
      intro x y
      change zeroEpsilon * algebraMap ℂ (deformationGrade 0) (y * x) =
        (zeroEpsilon * algebraMap ℂ (deformationGrade 0) y) * algebraMap ℂ (deformationGrade 0) x
      rw [map_mul]
      ring)

theorem dualCoefficient_apply (z : ℂ[ε]) :
    dualCoefficient z = algebraMap ℂ (deformationGrade 0) z.fst +
      zeroEpsilon * algebraMap ℂ (deformationGrade 0) z.snd := rfl

theorem dualCoefficient_epsilon : dualCoefficient (ε : ℂ[ε]) = zeroEpsilon := by
  rw [dualCoefficient_apply]
  simp only [DualNumber.fst_eps, DualNumber.snd_eps, map_zero, map_one, mul_one, zero_add]

def chartDualCoefficient (a : Fin 4) (l : Fin 3) : ℂ[ε] →+* ChartRing a l :=
  (fromZeroRingHom deformationGrade (Submonoid.powers (chartDenominator a l))).comp
    dualCoefficient.toRingHom

theorem chartDualCoefficient_epsilon (a : Fin 4) (l : Fin 3) :
    chartDualCoefficient a l (ε : ℂ[ε]) = chartEpsilon a l := by
  change fromZeroRingHom deformationGrade _ (dualCoefficient (ε : ℂ[ε])) = _
  rw [dualCoefficient_epsilon]
  rfl

local instance chartDualAlgebra (a : Fin 4) (l : Fin 3) : Algebra ℂ[ε] (ChartRing a l) :=
  (chartDualCoefficient a l).toAlgebra

/-- The faithful epsilon condition is proved for this original chart;
there is no supplied flatness hypothesis. -/
theorem chart_flat (a : Fin 4) (l : Fin 3) : Module.Flat ℂ[ε] (ChartRing a l) := by
  apply CycleQ2DualNumberFlatness.flat_of_eps_smul
  intro x hx
  change chartDualCoefficient a l (ε : ℂ[ε]) * x = 0 at hx
  rw [chartDualCoefficient_epsilon] at hx
  have hk : x ∈ Ideal.span ({chartEpsilon a l} : Set (ChartRing a l)) := by
    rw [← chartKernel_principal]
    exact (chartEpsilon_mul_eq_zero_iff a l x).mp hx
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton'.mp hk
  refine ⟨y, ?_⟩
  change x = chartDualCoefficient a l (ε : ℂ[ε]) * y
  rw [chartDualCoefficient_epsilon, mul_comm]
  exact hy.symm

/-- The actual original epsilon parameter on the whole projectivization. -/
def firstOrderStructure : projectiveDeformation ⟶ Spec (CommRingCat.of ℂ[ε]) :=
  Proj.toSpecZero deformationGrade ≫ Spec.map (CommRingCat.ofHom dualCoefficient.toRingHom)

/-- Forgetting the original epsilon parameter gives precisely the
already constructed complex structure morphism of this same scheme. -/
theorem firstOrderStructure_overComplex :
    firstOrderStructure ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[ε])) =
      CycleQ2LiteralProjectiveComplexSplittings.deformationToComplex := by
  have hc : CommRingCat.ofHom (algebraMap ℂ ℂ[ε]) ≫ CommRingCat.ofHom dualCoefficient.toRingHom =
      CommRingCat.ofHom (algebraMap ℂ (deformationGrade 0)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact dualCoefficient.commutes c
  rw [firstOrderStructure, Category.assoc, ← Spec.map_comp, hc]
  rfl

@[reassoc] theorem chart_firstOrderStructure (a : Fin 4) (l : Fin 3) :
    Proj.awayι deformationGrade (chartDenominator a l) (chartDenominator_homogeneous a l)
        (by omega) ≫ firstOrderStructure = Spec.map (CommRingCat.ofHom (chartDualCoefficient a l)) := by
  rw [firstOrderStructure, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

theorem chartSpec_flat (a : Fin 4) (l : Fin 3) :
    AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (chartDualCoefficient a l))) := by
  apply (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Flat)).mpr
  exact RingHom.flat_algebraMap_iff.mpr (chart_flat a l)

theorem chartOpen_flat (a : Fin 4) (l : Fin 3) :
    AlgebraicGeometry.Flat ((chartOpen a l).ι ≫ firstOrderStructure) := by
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @AlgebraicGeometry.Flat)
    (Proj.basicOpenIsoSpec deformationGrade (chartDenominator a l)
      (chartDenominator_homogeneous a l) (by omega)).inv
    ((chartOpen a l).ι ≫ firstOrderStructure)).mp
  change AlgebraicGeometry.Flat (Proj.awayι deformationGrade (chartDenominator a l)
    (chartDenominator_homogeneous a l) (by omega) ≫ firstOrderStructure)
  rw [chart_firstOrderStructure]
  exact chartSpec_flat a l

/-- Flatness is established on the proved twelve-chart atlas of the
actual scheme with its original epsilon parameter. -/
theorem firstOrderStructure_flat : AlgebraicGeometry.Flat firstOrderStructure :=
  IsZariskiLocalAtSource.of_iSup_eq_top (P := @AlgebraicGeometry.Flat)
    (fun i : Fin 4 × Fin 3 => chartOpen i.1 i.2)
    (by simpa only [iSup_prod] using deformation_chartOpen_cover)
    (fun i => chartOpen_flat i.1 i.2)

end CycleQ2LiteralProjectiveDualFamily

end
