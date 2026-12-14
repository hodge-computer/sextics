import Proposal.GeometricSeedConeSection
import Mathlib.RingTheory.LocalProperties.Submodule
import Proposal.GeometricIncidenceFirstOrderCanonicalH2
import Proposal.GeometricLiteralAbelJacobiEquations
import Proposal.GeometricSeedProjectiveImageChart
import Proposal.GeometricSeedSectionNonempty
import Proposal.GeometricFirstOrderCurvePivotCover
import Proposal.GeometricLiteralAbelJacobiRelativeNormal

/-!
# Nonvanishing of the normal cubic on the moving curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Polynomial multipliers for the section ideal on the original seed cone

Membership of a polynomial in the three local row ideals gives local
multipliers by balancing the section functional on the linkage ideal.
When the three row products determine a scalar on the double overlaps,
these multipliers glue in the original seed quotient.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralAbelJacobiCubicNonzeroCone

open CycleQ2SeedConeSection CycleQ2SegreFactorChartExact
  CycleQ2SegreLinkageDuality CycleQ2SeedSectionInverse
  CycleQ2SeedFactorHomogeneous CycleQ2SegreFactorSequence

local instance chartCommRing (s : Finset (Fin 3)) : CommRing (Chart s) := inferInstance
local instance seedCommRing : CommRing A := inferInstance

variable (t : Fin 3 → ℂ) (p : P)

theorem exists_local_multiplier (s : Finset (Fin 3)) (hs : s.Nonempty)
    (hm : polynomialToCone s p ∈ Ideal.span (Set.range (row t s))) :
    ∃ q : Chart s, ∀ a, row t s a * q =
      polynomialToCone s p * polynomialToCone s (polynomialLeft (57 : ℂ) a) := by
  let F := factorData s hs
  let v := fun j => algebraMap ℂ (Chart s) (t j)
  let φ := sectionFunctional F v
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  let q := CycleQ2SectionInverseIdeal.bezoutElement F.leftIdeal (leftElement F) c
  have heval : φ q = polynomialToCone s p := by
    rw [show φ q = _ from CycleQ2SectionInverseIdeal.bezoutElement_eval F.leftIdeal φ _ c]
    simpa only [φ, v, F, sectionFunctional_left, matrixRow_eq] using hc
  refine ⟨q.val, fun a => ?_⟩
  have hrow : φ (leftElement F a) = row t s a :=
    (sectionFunctional_left F v a).trans (matrixRow_eq t s hs a)
  rw [← left_eq_polynomial s hs a, ← hrow, ← heval, mul_comm (φ _) _, mul_comm (φ _) _]
  exact CycleQ2SectionInverseIdeal.balanced F.leftIdeal φ q (leftElement F a)

/-- The three conormal equations agree after either chart restriction. -/
private theorem restricted_products (i : Fin 3) (s : Finset (Fin 3))
    (h : ({i} : Finset (Fin 3)) ⊆ s) (q : Chart {i})
    (hq : ∀ a, row t {i} a * q = polynomialToCone {i} p *
      polynomialToCone {i} (polynomialLeft (57 : ℂ) a)) (a : Fin 3) :
    row t s a * restrict (s := {i}) (u := s) h q = polynomialToCone s p *
      polynomialToCone s (polynomialLeft (57 : ℂ) a) := by
  calc
    row t s a * restrict (s := {i}) (u := s) h q = restrict (s := {i}) (u := s) h (row t {i} a * q) := by
      rw [map_mul, restrict_row]
    _ = restrict (s := {i}) (u := s) h (polynomialToCone {i} p * polynomialToCone {i} (polynomialLeft (57 : ℂ) a)) :=
      congrArg (restrict (s := {i}) (u := s) h) (hq a)
    _ = _ := by rw [map_mul, restrict_polynomial, restrict_polynomial]

private def sections (hrow : ∀ i : Fin 3, polynomialToCone {i} p ∈ Ideal.span (Set.range (row t {i}))) :
    CycleQ2SeedCechGlobalGluing.Sections ℂ (57 : ℂ) Complex.I :=
  fun i => (exists_local_multiplier t p {i} (Finset.singleton_nonempty i) (hrow i)).choose

private theorem sections_spec
    (hrow : ∀ i : Fin 3, polynomialToCone {i} p ∈ Ideal.span (Set.range (row t {i})))
    (i a : Fin 3) : row t {i} a * sections t p hrow i =
      polynomialToCone {i} p * polynomialToCone {i} (polynomialLeft (57 : ℂ) a) :=
  (exists_local_multiplier t p {i} (Finset.singleton_nonempty i) (hrow i)).choose_spec a

/-- Restrictions to the three singleton cone charts suffice. -/
theorem exists_global_multiplier
    (hrow : ∀ i : Fin 3, polynomialToCone {i} p ∈ Ideal.span (Set.range (row t {i})))
    (hfaith : ∀ (i j : Fin 3) (x y : Chart {i,j}),
      (∀ a, row t {i,j} a * x = row t {i,j} a * y) → x = y) :
    ∃ q : A, ∀ a : Fin 3, quotient (rowPolynomial t a) * q =
      quotient p * quotient (polynomialLeft (57 : ℂ) a) := by
  have hcomp : CycleQ2SeedCechGlobalGluing.Compatible ℂ (57 : ℂ) Complex.I (sections t p hrow) := by
    intro i j
    change restrict (show ({i} : Finset (Fin 3)) ⊆ {i,j} by simp) (sections t p hrow i) =
      restrict (show ({j} : Finset (Fin 3)) ⊆ {i,j} by simp) (sections t p hrow j)
    apply hfaith i j
    intro a
    exact (restricted_products t p i {i,j} (by simp) _ (sections_spec t p hrow i) a).trans
      (restricted_products t p j {i,j} (by simp) _ (sections_spec t p hrow j) a).symm
  obtain ⟨z, hz, _⟩ := CycleQ2SeedCechGlobalGluing.existsUnique_gluing
    ℂ (57 : ℂ) Complex.I (sections t p hrow) hcomp
  refine ⟨z, fun a => ?_⟩
  apply CycleQ2SeedCechGlobalGluing.localization_injective ℂ (57 : ℂ) Complex.I {0}
  rw [map_mul, map_mul, hz 0]
  exact sections_spec t p hrow 0 a

end CycleQ2LiteralAbelJacobiCubicNonzeroCone
end

end

/-!
## Faithfulness of the original rows on the seed cone charts

On every coordinate chart the nine original pivots generate the unit ideal.
The original pivot regularity therefore determines a function by its products
with the three selected rows. Clearing the chart denominator first permits
regularity to be used on the original pivot rings themselves.

Prepared for fqlx with OpenAI ChatGPT assistance, following the construction
credited in solution.md.
-/

noncomputable section
namespace CycleQ2LiteralAbelJacobiCubicNonzeroFaithful

open CycleQ2IncidenceImageLine CycleQ2RegularSeedSection CycleQ2UniversalCurveCartier
  CycleQ2GeometricIncidenceProj CycleQ2SeedConeSection
  CycleQ2SegreFactorChartExact CycleQ2SeedCechLocalization

attribute [local instance] CycleQ2SeedConeSection.pointSurfaceCommRing
  CycleQ2SeedConeSection.seedCommRing CycleQ2SeedConeSection.chartCommRing

private theorem zero_on_pivots (t : Fin 3 → ℂ)
    (hreg : ∀ p : CycleQ2SegreCech.Chart, IsSMulRegular (CoefficientPivot seed p)
      (algebraMap (PointSurface seed) (CoefficientPivot seed p) (constantEquation seed t p.1)))
    (q : PointSurface seed) (hq : ∀ a, constantEquation seed t a * q = 0)
    (s : Finset (Fin 3)) (hs : s.Nonempty) : toCone s q = 0 := by
  let entry (p : CycleQ2SegreCech.Chart) := toCone s (basePivot seed p)
  have hspan : Ideal.span (Set.range entry) = ⊤ := by
    simpa only [entry, toCone_pivot s hs] using (factorData s hs).entries_generate
  apply Module.eq_zero_of_isLocalized_span (Set.range entry) hspan
    (fun z => Localization.Away z.val) (fun z => Algebra.linearMap (Chart s) (Localization.Away z.val))
  rintro ⟨_, ⟨p, rfl⟩⟩
  let g := (algebraMap (Chart s) (Localization.Away (entry p))).comp (toCone s).toRingHom
  have hu : IsUnit (g (basePivot seed p)) :=
    IsLocalization.Away.algebraMap_isUnit (entry p)
  have hloc : algebraMap (PointSurface seed) (CoefficientPivot seed p) q = 0 := by
    apply (hreg p).right_eq_zero_of_smul
    change algebraMap (PointSurface seed) (CoefficientPivot seed p) (constantEquation seed t p.1) * _ = 0
    rw [← map_mul, hq, map_zero]
  let lift := IsLocalization.Away.lift (S := CoefficientPivot seed p) (basePivot seed p) hu
  change g q = 0
  calc
    g q = lift (algebraMap (PointSurface seed) _ q) :=
      (IsLocalization.Away.lift_eq (S := CoefficientPivot seed p) _ hu q).symm
    _ = 0 := by rw [hloc, map_zero]

/-- The three original row products detect equality, including on every pairwise overlap. -/
theorem row_products_faithful (t : Fin 3 → ℂ)
    (hreg : ∀ p : CycleQ2SegreCech.Chart, IsSMulRegular (CoefficientPivot seed p)
      (algebraMap (PointSurface seed) (CoefficientPivot seed p) (constantEquation seed t p.1)))
    (s : Finset (Fin 3)) (hs : s.Nonempty) (x y : Chart s)
    (h : ∀ a, row t s a * x = row t s a * y) : x = y := by
  let d : A := algebraMap (MvPolynomial (Fin 3) ℂ) A (baseProduct ℂ s)
  obtain ⟨⟨b, m⟩, hm⟩ := IsLocalization.surj (Submonoid.powers d) (x - y)
  let q := literalToSeed.symm b
  have hqmap : toCone s q = algebraMap A (Chart s) b := by
    change algebraMap A (Chart s) (literalToSeed (literalToSeed.symm b)) = _
    rw [AlgEquiv.apply_symm_apply]
  have hq (a : Fin 3) : constantEquation seed t a * q = 0 := by
    apply literalToSeed.injective
    apply CycleQ2SeedCechGlobalGluing.localization_injective ℂ 57 Complex.I s
    change toCone s (constantEquation seed t a * q) = toCone s 0
    rw [map_zero, map_mul, toCone_equation t s hs, hqmap, ← hm, ← mul_assoc,
      mul_sub, h a, sub_self, zero_mul]
  have hzero := zero_on_pivots t hreg q hq s hs
  apply sub_eq_zero.mp
  apply (IsLocalization.map_units (Chart s) m).mul_right_cancel
  simpa only [zero_mul, hm, ← hqmap] using hzero

end CycleQ2LiteralAbelJacobiCubicNonzeroFaithful
end

/-!
## The retained tangent cubic is nonzero on the seed surface

The map from the seed surface to the original trace curve carries the
polynomial to the cubic already detected by its paired Čech class. If
its image were zero, the literal fraction representing that class
would have zero numerator.
-/

noncomputable section

namespace CycleQ2LiteralAbelJacobiCubicNonzeroSeed

open CycleQ2SeedTrace CycleQ2SeedCechTheta CycleQ2SeedBoundaryProjection
  CycleQ2GeometricProjectiveCurve CycleQ2GeometricLiteralSurface
  CycleQ2IncidenceFirstOrderTrace CycleQ2IncidenceFirstOrderCanonicalH2
  CycleQ2GeometricSurfaceCoordinates CycleQ2NormalConnecting

/-- The actual tangent polynomial does not vanish on the original trace curve. -/
theorem curve_cubic_ne_zero :
    curveMap 57 1 (substitute firstOrderWeightedCubic.val) ≠ 0 := by
  rw [firstOrderWeightedCubic_substitute]
  intro h
  apply firstOrder_pairedClass_ne_zero
  let p := -derivativeNumerator (cubicDeformation firstOrderCubicDirection)
  have hp : p.IsHomogeneous 9 := (derivativeNumerator_homogeneous firstOrderCubicDirection).neg
  have hn : curveMap 57 1 p = 0 := by
    simp only [p, derivativeNumerator, map_neg, map_mul, h, mul_zero, neg_zero]
  have hz : degreeNineRepresentative 57 1 p hp = 0 := by
    apply Subtype.ext
    change awayFraction 57 1 (curveG1 57 1 * curveG2 57 1) 1 (curveMap 57 1 p) = 0
    rw [hn]
    exact Localization.mk_zero _
  change (QuotientAddGroup.mk' (degreeOneBoundaries 57 1)) (degreeNineRepresentative 57 1 p hp) = 0
  rw [hz, map_zero]

/-- The same weighted cubic has nonzero class in the literal seed cone ring. -/
theorem seed_cubic_ne_zero :
    CycleQ2SeedConeSection.quotient firstOrderWeightedCubic.val ≠ 0 := by
  intro h
  have hs : quotientMap 57 1 firstOrderWeightedCubic.val = 0 := by
    apply (seedRingEquiv 57).injective
    rw [seedRingEquiv_quotient, map_zero]
    exact h
  apply curve_cubic_ne_zero
  change curveGradedMap 57 1 (quotientMap 57 1 firstOrderWeightedCubic.val) = 0
  rw [hs, map_zero]

end CycleQ2LiteralAbelJacobiCubicNonzeroSeed

end

/-!
## Curve chart vanishing in the seed cone row ideal

For a homogeneous polynomial, vanishing in the dehomogenized section curve
on the chart X_(j+1) ≠ 0 puts its original numerator in the homogeneous
row ideal on the corresponding seed cone. The chart denominator is
the same coordinate used in the original three-chart Čech complex.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralAbelJacobiCubicNonzeroChart

open MvPolynomial CycleQ2IncidenceImageLine CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceDehomogenizedChart CycleQ2RelativeCurveChart
  CycleQ2RelativeConstantSection CycleQ2SeedConeSection CycleQ2SegreFactorChartExact
  CycleQ2LiteralAbelJacobiEquations

attribute [local instance] CycleQ2SeedProjectiveImageChart.cone_isLocalization

local instance coneCommRing (s : Finset (Fin 3)) : CommRing (Chart s) := inferInstance
local instance surfaceCommRing : CommRing (PointSurface seed) := inferInstance
local instance locCommRing (i : Fin 4) : CommRing (CoordinateLocalization seed i) := inferInstance
local instance coordCommRing (i : Fin 4) : CommRing (CoordinateRing seed i) := inferInstance

private theorem toCone_polynomial (i : Fin 3) (p : P) :
    toCone {i} (surfaceQuotient seed p) = polynomialToCone {i} p := by
  exact congrArg (algebraMap A (Chart {i})) (literalToSeed_polynomial p)

private theorem coneCoordinate_unit (i : Fin 3) :
    IsUnit (toCone {i} (surfaceQuotient seed (X i.succ.castSucc))) := by
  rw [toCone_polynomial, polynomialToCone_apply]
  have h : quotient (X i.succ.castSucc) = CycleQ2SeedProjectiveImageChart.localizingCoordinate i := by
    rw [CycleQ2SeedProjectiveImageChart.localizingCoordinate_eq]
    exact (CycleQ2GeometricSurfaceCoordinates.seedRingEquiv_quotient _ _).symm
  rw [h]
  exact IsLocalization.Away.algebraMap_isUnit _

private def toSeedCone (j : Fin 3) : CoordinateLocalization seed j.succ →+* Chart {j} :=
  IsLocalization.Away.lift (S := CoordinateLocalization seed j.succ) (g := (toCone {j}).toRingHom)
    (surfaceQuotient seed (X j.succ.castSucc)) (coneCoordinate_unit j)

private theorem toSeedCone_base (j : Fin 3) (a : PointSurface seed) :
    toSeedCone j (algebraMap (PointSurface seed) (CoordinateLocalization seed j.succ) a) = toCone {j} a :=
  IsLocalization.Away.lift_eq _ _ a

private theorem toSeedCone_comp (j : Fin 3) :
    (toSeedCone j).comp (algebraMap (PointSurface seed) (CoordinateLocalization seed j.succ)) =
      (toCone {j}).toRingHom := RingHom.ext (toSeedCone_base j)

private theorem rowIdeal_map (t : Fin 3 → ℂ) (j : Fin 3) :
    (relativeSectionIdeal seed t).map (toCone {j}).toRingHom = Ideal.span (Set.range (row t {j})) := by
  rw [relativeSectionIdeal, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext a
  change toCone {j} (relativeEquation seed t a) = row t {j} a
  rw [relativeEquation_complex, toCone_equation t {j} (Finset.singleton_nonempty j)]

private theorem localized_mem (t : Fin 3 → ℂ) (i : Fin 4) (n : ℕ) (p : P)
    (hp : p.IsWeightedHomogeneous geometricWeight n)
    (hz : seedChartMap t i (dehomogenize i p) = 0) :
    algebraMap (PointSurface seed) (CoordinateLocalization seed i) (surfaceQuotient seed p) ∈
      (relativeSectionIdeal seed t).map (algebraMap (PointSurface seed) (CoordinateLocalization seed i)) := by
  have hm : homogeneousFraction seed i n p hp ∈ normalizedSectionIdeal seed t i := by
    rw [← coordinateCurveMap_ker]
    change coordinateCurveMap seed t i _ = 0
    apply (curveCoordinateChartEquiv seed t i).injective
    rw [map_zero, curveCoordinateChartEquiv_map, familyCoordinateChartEquiv_homogeneousFraction]
    exact hz
  rw [relativeSectionIdeal_localize_coordinate]
  have hn := Ideal.mem_map_of_mem (algebraMap (CoordinateRing seed i) (CoordinateLocalization seed i)) hm
  have he : (homogeneousFraction seed i n p hp).val *
      algebraMap (PointSurface seed) (CoordinateLocalization seed i) (surfaceQuotient seed (X i.castSucc)) ^ n =
        algebraMap (PointSurface seed) (CoordinateLocalization seed i) (surfaceQuotient seed p) := by
    rw [homogeneousFraction_val, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  rw [← he]
  exact Ideal.mul_mem_right _ _ hn

/-- Vanishing on the original curve chart descends to membership in its
three-row ideal in the original ungraded seed localization. -/
theorem cone_row_mem (t : Fin 3 → ℂ) (j : Fin 3) (n : ℕ) (p : P)
    (hp : p.IsWeightedHomogeneous geometricWeight n)
    (hz : seedChartMap t j.succ (dehomogenize j.succ p) = 0) :
    polynomialToCone {j} p ∈ Ideal.span (Set.range (row t {j})) := by
  have hm := Ideal.mem_map_of_mem (toSeedCone j) (localized_mem t j.succ n p hp hz)
  rw [toSeedCone_base, toCone_polynomial, Ideal.map_map, toSeedCone_comp, rowIdeal_map] at hm
  exact hm

/-- The same numerator lies in the cone row ideal on every nonempty
intersection of the three original coordinate patches. -/
theorem cone_row_mem_of_all_charts (t : Fin 3 → ℂ) (s : Finset (Fin 3)) (hs : s.Nonempty)
    (n : ℕ) (p : P) (hp : p.IsWeightedHomogeneous geometricWeight n)
    (hz : ∀ i : Fin 4, seedChartMap t i (dehomogenize i p) = 0) :
    polynomialToCone s p ∈ Ideal.span (Set.range (row t s)) := by
  obtain ⟨j, hj⟩ := hs
  let h : ({j} : Finset (Fin 3)) ⊆ s := Finset.singleton_subset_iff.mpr hj
  have hm := Ideal.mem_map_of_mem (restrict h) (cone_row_mem t j n p hp (hz j.succ))
  rw [restrict_polynomial, Ideal.map_span, ← Set.range_comp] at hm
  have he : restrict h ∘ row t {j} = row t s := funext (restrict_row t h)
  rwa [he] at hm

end CycleQ2LiteralAbelJacobiCubicNonzeroChart
end

end

/-!
## Low-weight polynomials in the literal seed surface quotient

Suppose the three degree-fourteen rows of a section, multiplied by a single
function on the seed cone, give a degree-at-most-three polynomial times the
original three left generators. Each product on the right has degree less
than fourteen. The homogeneous degree comparison kills all three. The regular
linkage factor and the spanning matrix entries then kill the polynomial
itself in the original seed surface quotient.
-/

noncomputable section

namespace CycleQ2LiteralAbelJacobiCubicNonzeroDegree

open CycleQ2IncidenceNormalForm CycleQ2GeometricIncidenceProj
  CycleQ2SegreFactorChartExact CycleQ2SeedFactorHomogeneous
  CycleQ2SeedConeSection CycleQ2SeedSectionNonempty

/-- Saturation by the original coordinate cover cannot create a nonzero
low-degree equation when the section admits this global cone multiplier. -/
theorem low_degree_zero_of_global_multiplier (t : Fin 3 → ℂ) (p : P) (n : ℕ)
    (hp : p.IsWeightedHomogeneous geometricWeight n) (hn : n < 4) (q : A)
    (hq : ∀ a : Fin 3, quotient (rowPolynomial t a) * q =
      quotient p * quotient (polynomialLeft (57 : ℂ) a)) : quotient p = 0 := by
  obtain ⟨q₀, hq₀⟩ := Ideal.Quotient.mk_surjective q
  have hpL (a : Fin 3) : quotient (p * polynomialLeft (57 : ℂ) a) = 0 := by
    apply CycleQ2SectionDegreeGap.lower_class_zero_of_multiple geometricWeight seedIdeal
      seedIdeal_homogeneous (rowPolynomial t a) q₀ (p * polynomialLeft (57 : ℂ) a)
      14 (n + 10) (rowPolynomial_homogeneous t a) (hp.mul (polynomialLeft_degree_ten a)) (by omega)
    change quotient (rowPolynomial t a) * quotient q₀ = quotient (p * polynomialLeft (57 : ℂ) a)
    rw [show quotient q₀ = q from hq₀, map_mul, hq]
  let s : Finset (Fin 3) := {0}
  let hs : s.Nonempty := Finset.singleton_nonempty 0
  let F := factorData s hs
  apply CycleQ2SeedCechGlobalGluing.localization_injective ℂ (57 : ℂ) Complex.I s
  rw [map_zero]
  apply CycleQ2SegreFactorExact.gauge_scalar_unique F.linkage F.regular F.matrix F.left F.right
    F.product F.entries_generate
  intro a
  rw [zero_mul]
  change polynomialToCone s p * (factorData s hs).left a = 0
  rw [left_eq_polynomial s hs a, ← map_mul, polynomialToCone_apply, hpL, map_zero]

end CycleQ2LiteralAbelJacobiCubicNonzeroDegree
end

/-!
## A common regular section for the seed cone and the first-order curve

The nine ordinary matrix pivots and the thirty-six refinements of the
four projective charts each have a unit coefficient in the retained
row of the original matrix. Simultaneous avoidance of their associated
primes supplies one constant vector for the ordinary cone argument and
for flatness of the original first-order curve charts.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralAbelJacobiCubicNonzeroRegular

open CycleQ2SeedConeSection CycleQ2IncidenceImageLine
  CycleQ2UniversalCurveCartier CycleQ2RegularSeedSection
  CycleQ2FirstOrderChartReduction CycleQ2FirstOrderCurveChartFlat
  CycleQ2FirstOrderCurvePivotCover

attribute [local instance] CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  CycleQ2FirstOrderTensorReduction.firstOrderTensorCommRing
  CycleQ2FirstOrderChartFlatness.firstOrderTensorModule
  CycleQ2FirstOrderChartFlatness.firstOrderTensorSMul
  CycleQ2RelativeCurveChartFiber.incidenceCurveChartCommRing

private abbrev Pivot := CycleQ2SegreCech.Chart
private abbrev Index := Pivot ⊕ (Fin 4 × Pivot)

private def pivotRing : Index → Type
  | .inl p => CoefficientPivot seed p
  | .inr q => SeedRefinement q.1 q.2

private instance (q : Index) : CommRing (pivotRing q) := by
  cases q <;> dsimp only [pivotRing] <;> infer_instance

private instance (q : Index) : Algebra ℂ (pivotRing q) := by
  cases q <;> dsimp only [pivotRing] <;> infer_instance

private instance (q : Index) : IsNoetherianRing (pivotRing q) := by
  cases q <;> dsimp only [pivotRing] <;> infer_instance

private def coefficient : (q : Index) → Fin 3 → pivotRing q
  | .inl p => localizedMatrix seed p p.1
  | .inr q => seedRefinedCoefficient q.1 q.2

private theorem coefficient_hasUnit (q : Index) : ∃ j, IsUnit (coefficient q j) := by
  cases q with
  | inl p => exact ⟨p.2, localizedMatrix_pivot_isUnit seed p⟩
  | inr q =>
    change ∃ j, IsUnit (seedRefinedCoefficient q.1 q.2 j)
    exact ⟨q.2.2, IsLocalization.Away.algebraMap_isUnit (seedPivot q.1 q.2)⟩

/-- The ordinary nonzerodivisors and all four flat first-order chart rings
belong to the same nonzero complex section vector. -/
theorem exists_regular_flat :
    ∃ t : Fin 3 → ℂ, t ≠ 0 ∧
      (∀ p : CycleQ2SegreCech.Chart, IsSMulRegular (CoefficientPivot seed p)
        (algebraMap (PointSurface seed) (CoefficientPivot seed p) (constantEquation seed t p.1))) ∧
      ∀ i : Fin 4, Module.Flat (DualNumber ℂ) (FirstOrderCurveChart t i) := by
  obtain ⟨t, ht, reg⟩ :=
    CycleQ2SimultaneousRegularSection.exists_nonzero_simultaneous_regular
      (k := ℂ) pivotRing coefficient coefficient_hasUnit
  refine ⟨t, ht, ?_, ?_⟩
  · intro p
    rw [constantEquation_localize]
    exact reg (.inl p)
  · intro i
    apply curveChart_flat_of_refined
    intro p
    apply refinedCurveChart_flat
    rw [seedRefinedEquation_eq_sum]
    exact reg (.inr (i, p))

end CycleQ2LiteralAbelJacobiCubicNonzeroRegular

end

end

/-!
## The retained first-order normal is nonzero on the actual moving curve

A regular section of the literal seed matrix defines a curve on which
restrictions detect all surface equations of weight less than four. Vanishing
on its three original coordinate patches gives a cone multiplier. Multiplying
a degree-ten left factor by a polynomial of weight at most three has degree
below fourteen, the weight of the three original rows. The homogeneous
quotient calculation and regular linkage thus give vanishing on the surface.

The retained cubic has nonzero image on the surface. Choose the section using
the joint ordinary and first-order chart regularity conditions. On some chart
of this same nonempty proper flat first-order curve, its normal on the fixed
threefold takes a nonzero value on the class of the seed cubic.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace CycleQ2LiteralAbelJacobiCubicNonzero

open CycleQ2IncidenceNormalForm CycleQ2GeometricIncidenceProj CycleQ2IncidenceImageLine
  CycleQ2IncidenceDehomogenizedChart CycleQ2SeedConeSection
  CycleQ2UniversalCurveCartier CycleQ2RegularSeedSection
  CycleQ2IncidenceFirstOrderCanonicalH2 CycleQ2LiteralAbelJacobiEquations
  CycleQ2LiteralAbelJacobiCubicNonzeroChart CycleQ2LiteralAbelJacobiCubicNonzeroCone
  CycleQ2LiteralAbelJacobiCubicNonzeroDegree CycleQ2LiteralAbelJacobiCubicNonzeroFaithful
  CycleQ2LiteralAbelJacobiCubicNonzeroRegular CycleQ2LiteralAbelJacobiCubicNonzeroSeed

/-- Nonzero classes of weight below four remain nonzero on at least one of
three specified original charts of the regular section curve. -/
theorem exists_chart_nonzero (t : Fin 3 → ℂ)
    (hr : ∀ m : CycleQ2SegreCech.Chart, IsSMulRegular (CoefficientPivot seed m)
      (algebraMap (PointSurface seed) (CoefficientPivot seed m) (constantEquation seed t m.1)))
    (p : P) (n : ℕ) (hp : p.IsWeightedHomogeneous geometricWeight n) (hn : n < 4)
    (hneq : quotient p ≠ 0) :
    ∃ j : Fin 3, seedChartMap t j.succ (dehomogenize j.succ p) ≠ 0 := by
  classical
  by_contra! hz
  have hrow := fun j => cone_row_mem t j n p hp (hz j)
  obtain ⟨q, hq⟩ := exists_global_multiplier t p hrow
    (fun i j => row_products_faithful t hr {i,j} (by simp))
  exact hneq (low_degree_zero_of_global_multiplier t p n hp hn q hq)

open AlgebraicGeometry CycleQ2FirstOrderCurve CycleQ2FirstOrderChartReduction
  CycleQ2FirstOrderCurveCharts CycleQ2SpecializedProjectiveCurve
  CycleQ2LiteralAbelJacobiRelativeNormal

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  CycleQ2LiteralAbelJacobiMovingNormal.thickCommRing
  CycleQ2LiteralAbelJacobiContraction.fixedCommRing
  CycleQ2LiteralAbelJacobiContraction.seedChartCommRing
  CycleQ2LiteralAbelJacobiContraction.fixedAlgebra

/-- The actual flat moving curve has a nonzero embedded normal in the fixed
sextic. Its value is witnessed by the original cubic equation itself. -/
theorem exists_nonzero_moving_normal :
    ∃ t : Fin 3 → ℂ, t ≠ 0 ∧
      ∃ hf : ∀ i : Fin 4, Module.Flat (DualNumber ℂ) (FirstOrderCurveChart t i),
        AlgebraicGeometry.Flat (firstOrderCurveToBase t) ∧ IsProper (firstOrderCurveToBase t) ∧
        Nonempty (specializedCurve seed t) ∧ ∃ j : Fin 3,
          @relativeNormal t j.succ (hf j.succ)
            ((idealOnT t j.succ).toCotangent (cubicClass t j.succ)) ≠ 0 := by
  obtain ⟨t, ht, hr, hf⟩ := exists_regular_flat
  obtain ⟨j, hj⟩ := exists_chart_nonzero t hr firstOrderWeightedCubic.val 3
    firstOrderWeightedCubic.property (by decide) seed_cubic_ne_zero
  refine ⟨t, ht, hf, firstOrderCurveToBase_flat_of_affineCharts t hf, firstOrderCurveToBase_proper t,
    CycleQ2SeedSectionNonempty.seed_specializedCurve_nonempty t, j, ?_⟩
  let := hf j.succ
  rw [relativeNormal_cubic]
  exact neg_ne_zero.mpr hj

end CycleQ2LiteralAbelJacobiCubicNonzero
end

end
