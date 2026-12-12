import Proposal.GeometricSeedProjectiveFamily
import Proposal.GeometricSeedFamilyNormalized

/-!
# Normalized affine charts of the cubic family

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Native homogeneous-localization charts of the full cubic family

The chart ring is the native degree-zero localization of the original
universal cone quotient. Its parameter-algebra structure is the one used
by `Proj.toSpecZero`. Weighted normalization evaluates each original
coordinate at its corresponding homogeneous ratio and kills the actual
degree-six family equation.

These constructions use homogeneity alone. They assume neither a smooth
fiber nor a smooth total family. Prepared for `fqlx` with OpenAI
ChatGPT assistance, following Ben Diamond's geometric seed construction.
-/

noncomputable section

namespace CycleQ2SeedFamilyChart

open MvPolynomial CycleQ2SeedCubicFamily CycleQ2SeedProjectiveFamily
open CycleQ2GeometricIncidenceProj

local instance familyRingCommRing (r : ℂ) : CommRing (FamilyRing r) :=
  Ideal.Quotient.commRing (familyIdeal r)

/-- The full cone localization at one of the four weight-one coordinates. -/
abbrev CoordinateRing (r : ℂ) (i : Fin 4) :=
  Localization.Away (familyCoordinate r i.castSucc)

/-- The native degree-zero homogeneous localization for the same coordinate. -/
abbrev ChartRing (r : ℂ) (i : Fin 4) :=
  HomogeneousLocalization.Away (familyGrade r) (familyCoordinate r i.castSucc)

theorem coordinate_mem_grade (r : ℂ) (i : Fin 4) :
    familyCoordinate r i.castSucc ∈ familyGrade r 1 := by
  simpa only [CycleQ2SeedFermatProj.geometricWeight_castSucc] using
    familyCoordinate_mem_grade r i.castSucc

def chartCoefficient (r : ℂ) (i : Fin 4) : ParameterRing →+* ChartRing r i :=
  (HomogeneousLocalization.fromZeroRingHom (familyGrade r)
    (Submonoid.powers (familyCoordinate r i.castSucc))).comp (parameterCoefficient r)

instance chartAlgebra (r : ℂ) (i : Fin 4) : Algebra ParameterRing (ChartRing r i) :=
  (chartCoefficient r i).toAlgebra

@[simp] theorem chart_algebraMap (r : ℂ) (i : Fin 4) (c : ParameterRing) :
    algebraMap ParameterRing (ChartRing r i) c = chartCoefficient r i c := rfl

@[simp] theorem chartCoefficient_val (r : ℂ) (i : Fin 4) (c : ParameterRing) :
    (chartCoefficient r i c).val =
      algebraMap (FamilyRing r) (CoordinateRing r i) (familyQuotient r (C c)) := by
  change Localization.mk ((parameterCoefficient r c : familyGrade r 0) : FamilyRing r) 1 = _
  rw [parameterCoefficient_coe, Localization.mk_one_eq_algebraMap]

def homogeneousFraction (r : ℂ) (i : Fin 4) (n : ℕ) (p : FamilyPolynomial)
    (hp : p.IsWeightedHomogeneous geometricWeight n) : ChartRing r i :=
  HomogeneousLocalization.Away.mk (familyGrade r) (coordinate_mem_grade r i)
    n (familyQuotient r p) (by simpa using familyQuotient_mem_grade r hp)

theorem homogeneousFraction_val (r : ℂ) (i : Fin 4) (n : ℕ)
    (p : FamilyPolynomial) (hp : p.IsWeightedHomogeneous geometricWeight n) :
    (homogeneousFraction r i n p hp).val =
      algebraMap (FamilyRing r) (CoordinateRing r i) (familyQuotient r p) *
        IsLocalization.Away.invSelf (familyCoordinate r i.castSucc) ^ n := by
  rw [homogeneousFraction, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  simp only [map_pow]
  rw [mul_assoc,
    mul_comm (IsLocalization.Away.invSelf (familyCoordinate r i.castSucc) ^ n),
    ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

def coordinateRatio (r : ℂ) (i : Fin 4) (j : Fin 5) : ChartRing r i :=
  homogeneousFraction r i (geometricWeight j) (X j)
    (isWeightedHomogeneous_X ParameterRing geometricWeight j)

@[simp] theorem coordinateRatio_val (r : ℂ) (i : Fin 4) (j : Fin 5) :
    (coordinateRatio r i j).val =
      algebraMap (FamilyRing r) (CoordinateRing r i) (familyQuotient r (X j)) *
        IsLocalization.Away.invSelf (familyCoordinate r i.castSucc) ^ geometricWeight j :=
  homogeneousFraction_val r i (geometricWeight j) (X j)
    (isWeightedHomogeneous_X ParameterRing geometricWeight j)

@[simp] theorem coordinateRatio_self (r : ℂ) (i : Fin 4) :
    coordinateRatio r i i.castSucc = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [coordinateRatio_val, CycleQ2SeedFermatProj.geometricWeight_castSucc, pow_one]
  exact (IsLocalization.Away.mul_invSelf (familyCoordinate r i.castSucc)).trans
    HomogeneousLocalization.val_one.symm

private theorem weighted_eval_scale {S : Type*} [CommRing S]
    (f : ParameterRing →+* S) (x : Fin 5 → S) (c : S) (p : FamilyPolynomial) (n : ℕ)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    eval₂Hom f (fun j => c ^ geometricWeight j * x j) p =
      c ^ n * eval₂Hom f x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq => simp only [map_add, ihp, ihq, mul_add]
  | monomial d a hd =>
      have hdegree : (∑ j ∈ d.support, geometricWeight j * d j) = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm] using hd
      simp only [eval₂Hom_monomial, Finsupp.prod, mul_pow, ← pow_mul,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegree]
      ring

def projectiveEvaluate (r : ℂ) (i : Fin 4) : FamilyPolynomial →+* ChartRing r i :=
  eval₂Hom (chartCoefficient r i) (coordinateRatio r i)

theorem projectiveEvaluate_homogeneousFraction (r : ℂ) (i : Fin 4)
    (n : ℕ) (p : FamilyPolynomial) (hp : p.IsWeightedHomogeneous geometricWeight n) :
    projectiveEvaluate r i p = homogeneousFraction r i n p hp := by
  let F : FamilyPolynomial →+* CoordinateRing r i :=
    (algebraMap (FamilyRing r) (CoordinateRing r i)).comp (familyQuotient r)
  have heval : eval₂Hom (F.comp C) (fun j => F (X j)) = F := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  have hcomp :
      (algebraMap (ChartRing r i) (CoordinateRing r i)).comp (projectiveEvaluate r i) =
        eval₂Hom (F.comp C) (fun j =>
          IsLocalization.Away.invSelf (familyCoordinate r i.castSucc) ^
            geometricWeight j * F (X j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, projectiveEvaluate, eval₂Hom_C,
        HomogeneousLocalization.algebraMap_apply, chartCoefficient_val]
      rfl
    · intro j
      simp only [RingHom.comp_apply, projectiveEvaluate, eval₂Hom_X',
        HomogeneousLocalization.algebraMap_apply, coordinateRatio_val]
      exact mul_comm _ _
  apply HomogeneousLocalization.val_injective
  change ((algebraMap (ChartRing r i) (CoordinateRing r i)).comp
    (projectiveEvaluate r i)) p = _
  rw [hcomp, weighted_eval_scale (F.comp C) (fun j => F (X j))
    (IsLocalization.Away.invSelf (familyCoordinate r i.castSucc)) p n hp,
    heval, homogeneousFraction_val]
  exact mul_comm _ _

theorem projectiveEvaluate_familyEquation (r : ℂ) (i : Fin 4) :
    projectiveEvaluate r i (familyEquation r) = 0 := by
  rw [projectiveEvaluate_homogeneousFraction r i 6 (familyEquation r)
    (familyEquation_homogeneous r)]
  apply HomogeneousLocalization.val_injective
  simp only [homogeneousFraction_val, familyEquation_zero, map_zero, zero_mul,
    HomogeneousLocalization.val_zero]

/-- The native inclusion preserves the original parameter coefficients. -/
def chartInclusion (r : ℂ) (i : Fin 4) :
    ChartRing r i →ₐ[ParameterRing] CoordinateRing r i where
  toRingHom := algebraMap (ChartRing r i) (CoordinateRing r i)
  commutes' c := by
    change (chartCoefficient r i c).val = algebraMap ParameterRing (CoordinateRing r i) c
    rw [chartCoefficient_val]
    exact (IsScalarTower.algebraMap_apply ParameterRing (FamilyRing r)
      (CoordinateRing r i) c).symm

end CycleQ2SeedFamilyChart

end

/-!
## Literal normalized charts of the actual full cubic family

The quotient by the universal equation and `z_i - 1` is isomorphic over
ParameterRing to the native degree-zero Proj chart. Both inverse maps
are constructed on the original quotient and homogeneous fractions.
The induced affine chart is an actual open immersion into the family,
and its structure map is the original parameter-algebra map.

Prepared for `fqlx` with OpenAI ChatGPT assistance, following
Ben Diamond's geometric seed construction.
-/

noncomputable section

namespace CycleQ2SeedFamilyChart

open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2SeedCubicFamily CycleQ2SeedProjectiveFamily
  CycleQ2SeedFamilyNormalized CycleQ2GeometricIncidenceProj

local instance normalizedFamilyRingCommRing (r : ℂ) : CommRing (FamilyRing r) :=
  Ideal.Quotient.commRing (familyIdeal r)

local instance normalizedRingCommRing (r : ℂ) (i : Fin 4) :
    CommRing (NormalizedRing r i) := Ideal.Quotient.commRing (normalizedIdeal r i)

theorem normalizedIdeal_le_chart_kernel (r : ℂ) (i : Fin 4) :
    normalizedIdeal r i ≤ RingHom.ker (projectiveEvaluate r i) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · change projectiveEvaluate r i (familyEquation r) = 0
    exact projectiveEvaluate_familyEquation r i
  · change projectiveEvaluate r i (X i.castSucc - 1) = 0
    simp only [map_sub, map_one, projectiveEvaluate, eval₂Hom_X',
      coordinateRatio_self, sub_self]

def normalizedToChart (r : ℂ) (i : Fin 4) :
    NormalizedRing r i →ₐ[ParameterRing] ChartRing r i where
  toRingHom := Ideal.Quotient.lift (normalizedIdeal r i) (projectiveEvaluate r i)
    (fun _ hp => normalizedIdeal_le_chart_kernel r i hp)
  commutes' c := by
    change projectiveEvaluate r i (C c) = chartCoefficient r i c
    simp only [projectiveEvaluate, eval₂Hom_C]

@[simp] theorem normalizedToChart_quotient (r : ℂ) (i : Fin 4) (p : FamilyPolynomial) :
    normalizedToChart r i (normalizedQuotient r i p) = projectiveEvaluate r i p := rfl

theorem familyIdeal_le_normalized_kernel (r : ℂ) (i : Fin 4) :
    familyIdeal r ≤ RingHom.ker (normalizedQuotient r i) := by
  apply Ideal.span_le.mpr
  intro p hp
  obtain rfl := Set.mem_singleton_iff.mp hp
  exact normalizedEquation r i

def familyRingToNormalized (r : ℂ) (i : Fin 4) :
    FamilyRing r →ₐ[ParameterRing] NormalizedRing r i where
  toRingHom := Ideal.Quotient.lift (familyIdeal r) (normalizedQuotient r i)
    (fun _ hp => familyIdeal_le_normalized_kernel r i hp)
  commutes' _ := rfl

@[simp] theorem familyRingToNormalized_quotient (r : ℂ) (i : Fin 4)
    (p : FamilyPolynomial) :
    familyRingToNormalized r i (familyQuotient r p) = normalizedQuotient r i p := rfl

@[simp] theorem familyRingToNormalized_coordinate (r : ℂ) (i : Fin 4) (j : Fin 5) :
    familyRingToNormalized r i (familyCoordinate r j) = normalizedCoordinate r i j := rfl

def localizationToNormalized (r : ℂ) (i : Fin 4) :
    CoordinateRing r i →ₐ[ParameterRing] NormalizedRing r i :=
  IsLocalization.Away.liftAlgHom (A := ParameterRing) (R := FamilyRing r)
    (P := NormalizedRing r i) (S := CoordinateRing r i)
    (f := familyRingToNormalized r i) (familyCoordinate r i.castSucc) (by
      change IsUnit (normalizedCoordinate r i i.castSucc)
      rw [normalizedCoordinate_self]
      exact isUnit_one)

@[simp] theorem localizationToNormalized_algebraMap (r : ℂ) (i : Fin 4) (a : FamilyRing r) :
    localizationToNormalized r i (algebraMap (FamilyRing r) (CoordinateRing r i) a) =
      familyRingToNormalized r i a := by
  dsimp only [localizationToNormalized]
  have hunit : IsUnit (familyRingToNormalized r i (familyCoordinate r i.castSucc)) := by
    rw [familyRingToNormalized_coordinate, normalizedCoordinate_self]
    exact isUnit_one
  exact IsLocalization.Away.lift_eq (g := (familyRingToNormalized r i).toRingHom)
    (familyCoordinate r i.castSucc) hunit a

@[simp] theorem localizationToNormalized_invSelf (r : ℂ) (i : Fin 4) :
    localizationToNormalized r i
      (IsLocalization.Away.invSelf (familyCoordinate r i.castSucc)) = 1 := by
  have h := congrArg (localizationToNormalized r i)
    (IsLocalization.Away.mul_invSelf (S := CoordinateRing r i)
      (familyCoordinate r i.castSucc))
  simpa only [map_mul, map_one, localizationToNormalized_algebraMap,
    familyRingToNormalized_coordinate, normalizedCoordinate_self, one_mul] using h

def chartToNormalized (r : ℂ) (i : Fin 4) :
    ChartRing r i →ₐ[ParameterRing] NormalizedRing r i :=
  (localizationToNormalized r i).comp (chartInclusion r i)

theorem chartToNormalized_homogeneousFraction (r : ℂ) (i : Fin 4) (n : ℕ)
    (p : FamilyPolynomial) (hp : p.IsWeightedHomogeneous geometricWeight n) :
    chartToNormalized r i (homogeneousFraction r i n p hp) = normalizedQuotient r i p := by
  change localizationToNormalized r i ((homogeneousFraction r i n p hp).val) = _
  rw [homogeneousFraction_val, map_mul, map_pow, localizationToNormalized_algebraMap,
    localizationToNormalized_invSelf, one_pow, mul_one, familyRingToNormalized_quotient]

@[simp] theorem chartToNormalized_coordinateRatio (r : ℂ) (i : Fin 4) (j : Fin 5) :
    chartToNormalized r i (coordinateRatio r i j) = normalizedCoordinate r i j :=
  chartToNormalized_homogeneousFraction r i (geometricWeight j) (X j)
    (isWeightedHomogeneous_X ParameterRing geometricWeight j)

theorem chartToNormalized_projectiveEvaluate (r : ℂ) (i : Fin 4) (p : FamilyPolynomial) :
    chartToNormalized r i (projectiveEvaluate r i p) = normalizedQuotient r i p := by
  have h : (chartToNormalized r i).toRingHom.comp (projectiveEvaluate r i) =
      normalizedQuotient r i := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, projectiveEvaluate, eval₂Hom_C]
      exact (chartToNormalized r i).commutes c
    · intro j
      simp only [RingHom.comp_apply, projectiveEvaluate, eval₂Hom_X']
      exact chartToNormalized_coordinateRatio r i j
  exact RingHom.congr_fun h p

theorem chartToNormalized_comp_normalizedToChart (r : ℂ) (i : Fin 4) :
    (chartToNormalized r i).comp (normalizedToChart r i) =
      AlgHom.id ParameterRing (NormalizedRing r i) := by
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change chartToNormalized r i (normalizedToChart r i (normalizedQuotient r i p)) =
    normalizedQuotient r i p
  rw [normalizedToChart_quotient, chartToNormalized_projectiveEvaluate]

theorem normalizedToChart_comp_chartToNormalized (r : ℂ) (i : Fin 4) :
    (normalizedToChart r i).comp (chartToNormalized r i) =
      AlgHom.id ParameterRing (ChartRing r i) := by
  apply AlgHom.ext
  intro z
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (familyGrade r) (coordinate_mem_grade r i) z
  obtain ⟨p, hp, rfl⟩ := ha
  have hp' : p.IsWeightedHomogeneous geometricWeight n := by simpa using hp
  change normalizedToChart r i (chartToNormalized r i (homogeneousFraction r i n p hp')) =
    homogeneousFraction r i n p hp'
  rw [chartToNormalized_homogeneousFraction, normalizedToChart_quotient,
    projectiveEvaluate_homogeneousFraction r i n p hp']

def normalizedChartEquiv (r : ℂ) (i : Fin 4) :
    NormalizedRing r i ≃ₐ[ParameterRing] ChartRing r i :=
  AlgEquiv.ofAlgHom (normalizedToChart r i) (chartToNormalized r i)
    (normalizedToChart_comp_chartToNormalized r i)
    (chartToNormalized_comp_normalizedToChart r i)

def coordinateOpen (r : ℂ) (i : Fin 4) : (family r).Opens :=
  Proj.basicOpen (familyGrade r) (familyCoordinate r i.castSucc)

def coordinateChart (r : ℂ) (i : Fin 4) :
    (coordinateOpen r i).toScheme ≅ Spec (CommRingCat.of (ChartRing r i)) :=
  Proj.basicOpenIsoSpec (familyGrade r) (familyCoordinate r i.castSucc)
    (coordinate_mem_grade r i) (by decide)

theorem coordinateChart_overParameters (r : ℂ) (i : Fin 4) :
    (coordinateChart r i).inv ≫ (coordinateOpen r i).ι ≫ familyToParameters r =
      Spec.map (CommRingCat.ofHom (algebraMap ParameterRing (ChartRing r i))) := by
  change (Proj.basicOpenIsoSpec (familyGrade r) (familyCoordinate r i.castSucc)
      (coordinate_mem_grade r i) (by decide)).inv ≫
      (Proj.basicOpen (familyGrade r) (familyCoordinate r i.castSucc)).ι ≫
      familyToParameters r = _
  rw [Proj.basicOpenIsoSpec_inv_ι_assoc, familyToParameters,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

/-- The normalized affine scheme is the actual coordinate open of the family. -/
def normalizedAffineChart (r : ℂ) (i : Fin 4) :
    normalizedScheme r i ≅ (coordinateOpen r i).toScheme :=
  (Scheme.Spec.mapIso (normalizedChartEquiv r i).symm.toRingEquiv.toCommRingCatIso.op).trans
    (coordinateChart r i).symm

theorem normalizedAffineChart_hom (r : ℂ) (i : Fin 4) :
    (normalizedAffineChart r i).hom =
      Spec.map (CommRingCat.ofHom (normalizedChartEquiv r i).symm.toRingHom) ≫
        (coordinateChart r i).inv := rfl

def normalizedChartToFamily (r : ℂ) (i : Fin 4) : normalizedScheme r i ⟶ family r :=
  (normalizedAffineChart r i).hom ≫ (coordinateOpen r i).ι

instance normalizedChartToFamily_isOpenImmersion (r : ℂ) (i : Fin 4) :
    IsOpenImmersion (normalizedChartToFamily r i) := by
  dsimp only [normalizedChartToFamily]
  infer_instance

/-- The chart uses the original parameter coefficients, with no change of base. -/
theorem normalizedChartToFamily_overParameters (r : ℂ) (i : Fin 4) :
    normalizedChartToFamily r i ≫ familyToParameters r =
      Spec.map (CommRingCat.ofHom (algebraMap ParameterRing (NormalizedRing r i))) := by
  simp only [normalizedChartToFamily, normalizedAffineChart_hom, Category.assoc]
  rw [coordinateChart_overParameters, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact (normalizedChartEquiv r i).symm.commutes c

/-- Every point of the coordinate open has a point in the actual normalized chart. -/
theorem exists_normalizedChart_preimage (r : ℂ) (i : Fin 4) (x : family r)
    (hx : x ∈ coordinateOpen r i) :
    ∃ q : normalizedScheme r i, normalizedChartToFamily r i q = x := by
  let y : (coordinateOpen r i).toScheme := ⟨x, hx⟩
  refine ⟨(normalizedAffineChart r i).inv y, ?_⟩
  change (coordinateOpen r i).ι
    ((normalizedAffineChart r i).hom ((normalizedAffineChart r i).inv y)) = x
  have hy : (normalizedAffineChart r i).hom ((normalizedAffineChart r i).inv y) = y := by
    change ((normalizedAffineChart r i).inv ≫ (normalizedAffineChart r i).hom) y = y
    rw [(normalizedAffineChart r i).inv_hom_id]
    rfl
  rw [hy]
  rfl

end CycleQ2SeedFamilyChart

end
