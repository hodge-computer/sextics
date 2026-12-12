import Proposal.GeometricLiteralCartierProjectedCup
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Graded presentation and reduction of the ambient deformation

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## A graded presentation of the original literal ambient deformation

The extra variable is epsilon, of weight zero. The three actual
relations are the unchanged cubic, F - epsilon B*, and epsilon squared.
Their homogeneity constructs a genuine graded quotient. Its map to the
already constructed literal deformation fixes the original coordinates
and epsilon. Equivalence with that deformation is a further proof.
-/

noncomputable section

namespace CycleQ2LiteralGradedDeformation

open MvPolynomial CycleQ2SeedTrace CycleQ2NormalConnecting
  CycleQ2CartierSurfaceGrading CycleQ2LiteralCartierTransitionBinding
  CycleQ2GeometricSurfaceFirstOrder CycleQ2LiteralCartierOverlapSplittings

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra

abbrev AmbientPoly := MvPolynomial (Option (Fin 5)) ℂ

def ambientWeight : Option (Fin 5) → ℕ := Option.elim' 0 weight

def includePolynomial : WeightedPoly →ₐ[ℂ] AmbientPoly := rename some

abbrev AmbientGrade (n : ℕ) : Submodule ℂ AmbientPoly :=
  weightedHomogeneousSubmodule ℂ ambientWeight n

attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem renamed_weight (d : Fin 5 →₀ ℕ) :
    Finsupp.weight ambientWeight (Finsupp.mapDomain some d) = Finsupp.weight weight d := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | @single_add a b d h ha ih =>
    simp only [Finsupp.mapDomain_add, map_add, Finsupp.mapDomain_single,
      Finsupp.weight_single, ih]
    rfl

/-- Adding the independent weight-zero epsilon variable preserves the
actual weighted degree of every original polynomial. -/
theorem includePolynomial_homogeneous {p : WeightedPoly} {n : ℕ}
    (hp : p.IsWeightedHomogeneous weight n) :
    (includePolynomial p).IsWeightedHomogeneous ambientWeight n := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => exact isWeightedHomogeneous_zero ℂ ambientWeight n
  | add p q hp hq ihp ihq =>
    simpa only [map_add] using ihp.add ihq
  | monomial d c hd =>
    rw [includePolynomial, rename_monomial]
    exact isWeightedHomogeneous_monomial ambientWeight _ c ((renamed_weight d).trans hd)

def epsilonPolynomial : AmbientPoly := X none

def cubicPolynomial : AmbientPoly := includePolynomial (thetaH 1)

def equationPolynomial : AmbientPoly :=
  includePolynomial (actualSeedEquation 57 1) - epsilonPolynomial * includePolynomial derivativeA

def relations : Fin 3 → AmbientPoly :=
  ![cubicPolynomial, equationPolynomial, epsilonPolynomial ^ 2]

def relationDegree : Fin 3 → ℕ := ![3,6,0]

def ambientIdeal : Ideal AmbientPoly := Ideal.span (Set.range relations)

theorem epsilonPolynomial_homogeneous : epsilonPolynomial ∈ AmbientGrade 0 :=
  isWeightedHomogeneous_X ℂ ambientWeight none

theorem cubicPolynomial_homogeneous : cubicPolynomial ∈ AmbientGrade 3 :=
  includePolynomial_homogeneous (thetaH_homogeneous 1)

theorem equationPolynomial_homogeneous : equationPolynomial ∈ AmbientGrade 6 := by
  exact (includePolynomial_homogeneous (actualSeedEquation_homogeneous 57 1)).sub
    (by simpa using (epsilonPolynomial_homogeneous.mul
        (includePolynomial_homogeneous derivativeA_homogeneous)))

theorem relations_homogeneous (i : Fin 3) : relations i ∈ AmbientGrade (relationDegree i) := by
  fin_cases i
  · exact cubicPolynomial_homogeneous
  · exact equationPolynomial_homogeneous
  · change (epsilonPolynomial ^ 2).IsWeightedHomogeneous ambientWeight 0
    simpa using epsilonPolynomial_homogeneous.pow 2

theorem ambientIdeal_homogeneous : ambientIdeal.IsHomogeneous AmbientGrade := by
  apply Ideal.homogeneous_span
  rintro p ⟨i, rfl⟩
  exact ⟨relationDegree i, relations_homogeneous i⟩

abbrev GradedDeformation := AmbientPoly ⧸ ambientIdeal

abbrev deformationGrade (n : ℕ) : Submodule ℂ GradedDeformation :=
  CycleQ2GeometricProjectiveCurve.HomogeneousQuotient.grade AmbientGrade ambientIdeal n

instance deformationGradedRing : GradedRing deformationGrade :=
  CycleQ2GeometricProjectiveCurve.HomogeneousQuotient.gradedRing
    AmbientGrade ambientIdeal ambientIdeal_homogeneous

def quotientMap : AmbientPoly →ₐ[ℂ] GradedDeformation := Ideal.Quotient.mkₐ ℂ ambientIdeal

def coordinate (i : Fin 5) : GradedDeformation := quotientMap (X (some i))

def epsilonElement : GradedDeformation := quotientMap epsilonPolynomial

theorem quotientMap_mem_grade {n : ℕ} {p : AmbientPoly} (hp : p ∈ AmbientGrade n) :
    quotientMap p ∈ deformationGrade n := ⟨p, hp, rfl⟩

theorem coordinate_mem_grade (i : Fin 5) : coordinate i ∈ deformationGrade (weight i) :=
  quotientMap_mem_grade (isWeightedHomogeneous_X ℂ ambientWeight (some i))

theorem epsilonElement_mem_grade : epsilonElement ∈ deformationGrade 0 :=
  quotientMap_mem_grade epsilonPolynomial_homogeneous

theorem quotientMap_relations (i : Fin 3) : quotientMap (relations i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

theorem epsilonElement_square : epsilonElement * epsilonElement = 0 := by
  change quotientMap epsilonPolynomial * quotientMap epsilonPolynomial = 0
  rw [← map_mul, ← pow_two]
  exact quotientMap_relations 2

/-- The original epsilon element in the already constructed deformation. -/
def originalEpsilon : ThickBase :=
  Ideal.Quotient.mk (deformationIdeal equation perturbation) (TrivSqZeroExt.inr (1 : CubicRing))

def originalPolynomial : WeightedPoly →ₐ[ℂ] ThickBase where
  toRingHom := polynomialToThick
  commutes' _c := rfl

def toOriginalRaw : AmbientPoly →ₐ[ℂ] ThickBase :=
  aeval (Option.elim' originalEpsilon (fun i => originalPolynomial (X i)))

theorem toOriginalRaw_epsilon : toOriginalRaw epsilonPolynomial = originalEpsilon := by
  simp [toOriginalRaw, epsilonPolynomial]

theorem toOriginalRaw_include (p : WeightedPoly) :
    toOriginalRaw (includePolynomial p) = originalPolynomial p := by
  have h : toOriginalRaw.comp includePolynomial = originalPolynomial := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [toOriginalRaw, includePolynomial]
  exact AlgHom.congr_fun h p

theorem originalEpsilon_square : originalEpsilon * originalEpsilon = 0 := by
  rw [originalEpsilon, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]

theorem originalEpsilon_mul_polynomial (p : WeightedPoly) :
    originalEpsilon * originalPolynomial p =
      Ideal.Quotient.mk (deformationIdeal equation perturbation)
        (TrivSqZeroExt.inr (cubicMap p)) := by
  change Ideal.Quotient.mk _ (TrivSqZeroExt.inr (1 : CubicRing)) *
    Ideal.Quotient.mk _ (TrivSqZeroExt.inl (cubicMap p)) = _
  rw [← map_mul]
  congr 1
  apply TrivSqZeroExt.ext
  · simp
  · change (0 : CubicRing) * 0 + 1 * cubicMap p = cubicMap p
    ring

theorem cubicMap_actualSeedEquation : cubicMap (actualSeedEquation 57 1) = equation := by
  rw [← CycleQ2GeometricSeedNormalizedCoordinates.normalizedSextic_eq_actualSeedEquation]
  rfl

theorem toOriginalRaw_relations (i : Fin 3) : toOriginalRaw (relations i) = 0 := by
  fin_cases i
  · change toOriginalRaw (includePolynomial (thetaH 1)) = 0
    rw [toOriginalRaw_include]
    change @Algebra.algebraMap CubicRing ThickBase
      (inferInstance : CommSemiring CubicRing) (inferInstance : Semiring ThickBase)
      inferInstance (cubicMap (thetaH 1)) = 0
    rw [cubicMap_cubic, map_zero]
  · change toOriginalRaw (includePolynomial (actualSeedEquation 57 1) -
      epsilonPolynomial * includePolynomial derivativeA) = 0
    rw [map_sub, map_mul, toOriginalRaw_include, toOriginalRaw_include,
      toOriginalRaw_epsilon, originalEpsilon_mul_polynomial]
    change deformationCoordinate equation perturbation (cubicMap (actualSeedEquation 57 1)) -
      Ideal.Quotient.mk (deformationIdeal equation perturbation) (TrivSqZeroExt.inr perturbation) = 0
    rw [cubicMap_actualSeedEquation, deformation_equation, epsilon_mk, sub_self]
  · change toOriginalRaw (epsilonPolynomial ^ 2) = 0
    rw [map_pow, toOriginalRaw_epsilon, pow_two, originalEpsilon_square]

/-- The canonical map fixes every original polynomial coordinate and epsilon. -/
def toOriginal : GradedDeformation →ₐ[ℂ] ThickBase :=
  Ideal.Quotient.liftₐ ambientIdeal toOriginalRaw (by
    intro p hp
    have hI : ambientIdeal ≤ RingHom.ker toOriginalRaw.toRingHom :=
      Ideal.span_le.mpr (fun _ h => by
        obtain ⟨i,rfl⟩ := h
        exact toOriginalRaw_relations i)
    exact hI hp)

theorem toOriginal_coordinate (i : Fin 5) : toOriginal (coordinate i) = originalPolynomial (X i) := by
  change toOriginalRaw (X (some i)) = _
  simp [toOriginalRaw]

theorem toOriginal_epsilon : toOriginal epsilonElement = originalEpsilon :=
  toOriginalRaw_epsilon

end CycleQ2LiteralGradedDeformation

end

/-!
## The graded quotient is the original literal deformation

The maps in both directions retain the original polynomial coordinates
and the original epsilon element. Their inverse identities prove an
actual complex-algebra equivalence with the independently constructed
quotient by F - epsilon B*. The grading is therefore attached to that
specific deformation, rather than to a replacement square-zero model.
-/

noncomputable section

namespace CycleQ2LiteralGradedDeformationEquiv

open MvPolynomial CycleQ2SeedTrace CycleQ2NormalConnecting
  CycleQ2LiteralCartierTransitionBinding CycleQ2GeometricSurfaceFirstOrder
  CycleQ2LiteralCartierOverlapSplittings CycleQ2LiteralGradedDeformation

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra

def polynomialInGraded : WeightedPoly →ₐ[ℂ] GradedDeformation :=
  quotientMap.comp includePolynomial

theorem polynomialInGraded_cubic : polynomialInGraded (thetaH 1) = 0 :=
  quotientMap_relations 0

theorem originalCubicIdeal_le_kernel :
    CycleQ2GeometricUniversalSurfaceFirstOrder.cubicIdeal ℂ
        (CycleQ2GeometricSeedNormalizedCoordinates.cubicCoefficients 57) ≤
      RingHom.ker polynomialInGraded.toRingHom := by
  apply Ideal.span_le.mpr
  rintro p (rfl : p = _)
  rw [CycleQ2GeometricSeedNormalizedCoordinates.normalizedCubic_eq_thetaH_one]
  exact polynomialInGraded_cubic

def cubicToGraded : CubicRing →ₐ[ℂ] GradedDeformation :=
  Ideal.Quotient.liftₐ _ polynomialInGraded (fun _ hp => originalCubicIdeal_le_kernel hp)

theorem cubicToGraded_polynomial (p : WeightedPoly) :
    cubicToGraded (cubicMap p) = polynomialInGraded p := rfl

def dualToGraded : Dual CubicRing →ₐ[ℂ] GradedDeformation :=
  TrivSqZeroExt.lift cubicToGraded (epsilonElement • cubicToGraded.toLinearMap)
    (by
      intro x y
      change (epsilonElement * cubicToGraded x) * (epsilonElement * cubicToGraded y) = 0
      calc
        _ = (epsilonElement * epsilonElement) * (cubicToGraded x * cubicToGraded y) := by ring
        _ = 0 := by rw [epsilonElement_square, zero_mul])
    (by
      intro r x
      change epsilonElement * cubicToGraded (r * x) =
        cubicToGraded r * (epsilonElement * cubicToGraded x)
      rw [map_mul]
      ring)
    (by
      intro r x
      change epsilonElement * cubicToGraded (x * r) =
        (epsilonElement * cubicToGraded x) * cubicToGraded r
      rw [map_mul]
      ring)

theorem dualToGraded_apply (z : Dual CubicRing) :
    dualToGraded z = cubicToGraded z.fst + epsilonElement * cubicToGraded z.snd := rfl

theorem dualToGraded_inl (x : CubicRing) :
    dualToGraded (TrivSqZeroExt.inl x) = cubicToGraded x := by
  rw [dualToGraded_apply]
  simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, map_zero, mul_zero, add_zero]

theorem dualToGraded_inr (x : CubicRing) :
    dualToGraded (TrivSqZeroExt.inr x) = epsilonElement * cubicToGraded x := by
  rw [dualToGraded_apply]
  simp only [TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero, zero_add]

theorem cubicToGraded_equation :
    cubicToGraded equation = polynomialInGraded (actualSeedEquation 57 1) := by
  rw [← cubicMap_actualSeedEquation, cubicToGraded_polynomial]

theorem dualToGraded_relation : dualToGraded (relation equation perturbation) = 0 := by
  rw [relation_eq, map_sub, dualToGraded_inl, dualToGraded_inr,
    cubicToGraded_equation]
  change quotientMap (includePolynomial (actualSeedEquation 57 1)) -
    quotientMap epsilonPolynomial * quotientMap (includePolynomial derivativeA) = 0
  rw [← map_mul, ← map_sub]
  exact quotientMap_relations 1

def fromOriginal : ThickBase →ₐ[ℂ] GradedDeformation :=
  Ideal.Quotient.liftₐ (deformationIdeal equation perturbation) dualToGraded (by
    intro z hz
    have hI : deformationIdeal equation perturbation ≤ RingHom.ker dualToGraded.toRingHom :=
      Ideal.span_le.mpr (by rintro z (rfl : z = _); exact dualToGraded_relation)
    exact hI hz)

theorem fromOriginal_polynomial (p : WeightedPoly) :
    fromOriginal (originalPolynomial p) = polynomialInGraded p := by
  change dualToGraded (TrivSqZeroExt.inl (cubicMap p)) = _
  rw [dualToGraded_inl, cubicToGraded_polynomial]

theorem fromOriginal_epsilon : fromOriginal originalEpsilon = epsilonElement := by
  change dualToGraded (TrivSqZeroExt.inr (1 : CubicRing)) = _
  rw [dualToGraded_inr, map_one, mul_one]

theorem toOriginal_polynomial (p : WeightedPoly) :
    toOriginal (polynomialInGraded p) = originalPolynomial p :=
  toOriginalRaw_include p

def originalBaseMap : CubicRing →ₐ[ℂ] ThickBase :=
  IsScalarTower.toAlgHom ℂ CubicRing ThickBase

theorem toOriginal_cubicToGraded (x : CubicRing) :
    toOriginal (cubicToGraded x) = originalBaseMap x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact toOriginal_polynomial p

theorem toOriginal_dualToGraded (z : Dual CubicRing) :
    toOriginal (dualToGraded z) =
      Ideal.Quotient.mk (deformationIdeal equation perturbation) z := by
  rw [dualToGraded_apply, map_add, map_mul, toOriginal_cubicToGraded,
    toOriginal_cubicToGraded, toOriginal_epsilon]
  change Ideal.Quotient.mk _ (TrivSqZeroExt.inl z.fst) +
    Ideal.Quotient.mk _ (TrivSqZeroExt.inr (1 : CubicRing)) *
      Ideal.Quotient.mk _ (TrivSqZeroExt.inl z.snd) = _
  rw [← map_mul, ← map_add]
  congr 1
  apply TrivSqZeroExt.ext
  · change z.fst + 0 * z.snd = z.fst
    ring
  · change (0 : CubicRing) + (0 * 0 + 1 * z.snd) = z.snd
    ring

theorem toOriginal_fromOriginal (x : ThickBase) : toOriginal (fromOriginal x) = x := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact toOriginal_dualToGraded z

theorem fromOriginal_toOriginal (x : GradedDeformation) : fromOriginal (toOriginal x) = x := by
  have h : (fromOriginal.comp toOriginal).comp quotientMap = quotientMap := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | none =>
      change fromOriginal (toOriginal epsilonElement) = epsilonElement
      rw [toOriginal_epsilon, fromOriginal_epsilon]
    | some i =>
      change fromOriginal (toOriginal (coordinate i)) = coordinate i
      rw [toOriginal_coordinate, fromOriginal_polynomial]
      simp only [polynomialInGraded, AlgHom.comp_apply, includePolynomial, rename_X, coordinate]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun h p

/-- The comparison of actual presentations fixes every original
coordinate and the original degree-zero epsilon, in both directions. -/
def originalAlgEquiv : GradedDeformation ≃ₐ[ℂ] ThickBase where
  __ := toOriginal
  invFun := fromOriginal
  left_inv := fromOriginal_toOriginal
  right_inv := toOriginal_fromOriginal

theorem originalAlgEquiv_coordinate (i : Fin 5) :
    originalAlgEquiv (coordinate i) = originalPolynomial (X i) :=
  toOriginal_coordinate i

theorem originalAlgEquiv_epsilon : originalAlgEquiv epsilonElement = originalEpsilon :=
  toOriginal_epsilon

theorem originalAlgEquiv_symm_polynomial (p : WeightedPoly) :
    originalAlgEquiv.symm (originalPolynomial p) = polynomialInGraded p :=
  fromOriginal_polynomial p

theorem originalAlgEquiv_symm_epsilon :
    originalAlgEquiv.symm originalEpsilon = epsilonElement :=
  fromOriginal_epsilon

end CycleQ2LiteralGradedDeformationEquiv

end

/-!
## The actual graded reduction and faithful epsilon kernel

Reduction of the weight-zero epsilon presentation is the original
weighted surface ring. It agrees with the independent original
F - epsilon B* reduction under the fixed-coordinate equivalence.
The original faithful epsilon identification is transported through
that equivalence, with its genuine reduced multiplication action.
Both reduction and epsilon preserve homogeneous components.
-/

noncomputable section

namespace CycleQ2LiteralGradedReduction

open MvPolynomial CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2ConormalJacobian
  CycleQ2GeometricSeedNormalIdeals CycleQ2GeometricCartierNormalLift CycleQ2CartierSurfaceGrading
  CycleQ2LiteralCartierTransitionBinding CycleQ2GeometricSurfaceFirstOrder
  CycleQ2LiteralCartierOverlapSplittings CycleQ2LiteralGradedDeformation
  CycleQ2LiteralGradedDeformationEquiv

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra

local instance thickComplexModule : Module ℂ ThickBase :=
  @Algebra.toModule ℂ ThickBase (inferInstance : CommSemiring ℂ)
    (inferInstance : Semiring ThickBase) inferInstance

local instance thickCubicModule : Module CubicRing ThickBase :=
  @Algebra.toModule CubicRing ThickBase (inferInstance : CommSemiring CubicRing)
    (inferInstance : Semiring ThickBase) inferInstance

def surfacePolynomialMap : WeightedPoly →ₐ[ℂ] SurfaceRing 57 1 :=
  Ideal.Quotient.mkₐ ℂ (surfaceIdeal 57 1)

def rawVariable : Option (Fin 5) → SurfaceRing 57 1 :=
  Option.elim' 0 (fun i => surfaceQuotient 57 1 (X i))

def rawReduction : AmbientPoly →ₐ[ℂ] SurfaceRing 57 1 := aeval rawVariable

theorem rawReduction_include (p : WeightedPoly) :
    rawReduction (includePolynomial p) = surfaceQuotient 57 1 p := by
  have h : rawReduction.comp includePolynomial = surfacePolynomialMap := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [rawReduction, rawVariable, includePolynomial, surfacePolynomialMap]
    rfl
  exact AlgHom.congr_fun h p

theorem rawReduction_epsilon : rawReduction epsilonPolynomial = 0 := by
  simp [rawReduction, rawVariable, epsilonPolynomial]

theorem rawReduction_relations (i : Fin 3) : rawReduction (relations i) = 0 := by
  fin_cases i
  · change rawReduction (includePolynomial (thetaH 1)) = 0
    rw [rawReduction_include]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, rfl⟩)
  · change rawReduction (includePolynomial (actualSeedEquation 57 1) -
      epsilonPolynomial * includePolynomial derivativeA) = 0
    rw [map_sub, map_mul, rawReduction_epsilon, zero_mul, sub_zero, rawReduction_include]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)
  · change rawReduction (epsilonPolynomial ^ 2) = 0
    rw [map_pow, rawReduction_epsilon, zero_pow (by decide)]

def reduction : GradedDeformation →ₐ[ℂ] SurfaceRing 57 1 :=
  Ideal.Quotient.liftₐ ambientIdeal rawReduction (by
    intro p hp
    have hI : ambientIdeal ≤ RingHom.ker rawReduction.toRingHom :=
      Ideal.span_le.mpr (by rintro p ⟨i,rfl⟩; exact rawReduction_relations i)
    exact hI hp)

theorem reduction_polynomial (p : WeightedPoly) :
    reduction (polynomialInGraded p) = surfaceQuotient 57 1 p :=
  rawReduction_include p

theorem reduction_epsilon : reduction epsilonElement = 0 := rawReduction_epsilon

theorem rawVariable_homogeneous (i : Option (Fin 5)) :
    rawVariable i ∈ surfaceGrade 57 1 (ambientWeight i) := by
  cases i with
  | none => exact Submodule.zero_mem _
  | some i => exact surfaceQuotient_mem_grade 57 1 (isWeightedHomogeneous_X ℂ weight i)

theorem rawReduction_homogeneous {n : ℕ} {p : AmbientPoly} (hp : p ∈ AmbientGrade n) :
    rawReduction p ∈ surfaceGrade 57 1 n := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using (surfaceGrade 57 1 n).zero_mem
  | add p q hp hq ihp ihq =>
    simpa only [map_add] using (surfaceGrade 57 1 n).add_mem ihp ihq
  | monomial d c hd =>
    rw [rawReduction, aeval_monomial]
    have hc : algebraMap ℂ (SurfaceRing 57 1) c ∈ surfaceGrade 57 1 0 := by
      change surfaceQuotient 57 1 (C c) ∈ surfaceGrade 57 1 0
      exact surfaceQuotient_mem_grade 57 1 (isWeightedHomogeneous_C weight c)
    have hm : d.prod (fun i k => rawVariable i ^ k) ∈ surfaceGrade 57 1 n := by
      rw [← hd]
      exact SetLike.prod_mem_graded (surfaceGrade 57 1)
        (fun i => d i • ambientWeight i) (fun i => rawVariable i ^ d i)
        (fun i _ => SetLike.pow_mem_graded (d i) (rawVariable_homogeneous i))
    simpa only [zero_add] using SetLike.mul_mem_graded hc hm

def reductionGraded : deformationGrade →+*ᵍ surfaceGrade 57 1 where
  toRingHom := reduction.toRingHom
  map_mem hp := by
    obtain ⟨p,hp,rfl⟩ := hp
    exact rawReduction_homogeneous hp

/-- Surjectivity retains a lift in the same homogeneous component. -/
theorem reduction_homogeneous_surjective (n : ℕ) (x : SurfaceRing 57 1)
    (hx : x ∈ surfaceGrade 57 1 n) :
    ∃ y ∈ deformationGrade n, reduction y = x := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact ⟨polynomialInGraded p, quotientMap_mem_grade (includePolynomial_homogeneous hp),
    reduction_polynomial p⟩

theorem reduction_surjective : Function.Surjective reduction := by
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨polynomialInGraded p, reduction_polynomial p⟩

def closedAlgEquiv : ClosedBase ≃ₐ[ℂ] SurfaceRing 57 1 where
  __ := closedEquiv
  commutes' c := closedEquiv_polynomial (C c)

theorem closedAlgEquiv_symm_polynomial (p : WeightedPoly) :
    closedAlgEquiv.symm (surfaceQuotient 57 1 p) =
      Ideal.Quotient.mk (Ideal.span ({equation} : Set CubicRing)) (cubicMap p) := by
  apply closedAlgEquiv.injective
  rw [AlgEquiv.apply_symm_apply]
  exact (closedEquiv_polynomial p).symm

/-- Reduction is the original ambient-test reduction under the
independently proved polynomial- and epsilon-preserving equivalence. -/
theorem reduction_eq_original (x : GradedDeformation) :
    reduction x = closedAlgEquiv
      (CycleQ2GeometricSurfaceFirstOrder.reduction equation perturbation (toOriginal x)) := by
  have h : reduction = closedAlgEquiv.toAlgHom.comp
      (((CycleQ2GeometricSurfaceFirstOrder.reduction equation perturbation).restrictScalars ℂ).comp
        toOriginal) := by
    apply Ideal.Quotient.algHom_ext ℂ
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | none =>
      change reduction epsilonElement = closedAlgEquiv
        (CycleQ2GeometricSurfaceFirstOrder.reduction equation perturbation (toOriginal epsilonElement))
      rw [reduction_epsilon, toOriginal_epsilon]
      change (0 : SurfaceRing 57 1) = closedAlgEquiv (Ideal.Quotient.mk _ 0)
      rw [map_zero, map_zero]
    | some i =>
      change reduction (coordinate i) = closedAlgEquiv
        (CycleQ2GeometricSurfaceFirstOrder.reduction equation perturbation (toOriginal (coordinate i)))
      rw [toOriginal_coordinate]
      change rawReduction (X (some i)) =
        closedEquiv (Ideal.Quotient.mk _ (cubicMap (X i)))
      rw [closedEquiv_polynomial]
      simp [rawReduction, rawVariable]
  exact AlgHom.congr_fun h x

def epsilonCoefficient : SurfaceRing 57 1 →ₗ[ℂ] GradedDeformation :=
  fromOriginal.toLinearMap.comp
    (((CycleQ2GeometricSurfaceFirstOrder.epsilon equation perturbation).restrictScalars ℂ).comp
      closedAlgEquiv.symm.toLinearMap)

theorem epsilonCoefficient_apply (x : SurfaceRing 57 1) :
    epsilonCoefficient x = fromOriginal
      (CycleQ2GeometricSurfaceFirstOrder.epsilon equation perturbation (closedAlgEquiv.symm x)) := rfl

theorem toOriginal_epsilonCoefficient (x : SurfaceRing 57 1) :
    toOriginal (epsilonCoefficient x) =
      CycleQ2GeometricSurfaceFirstOrder.epsilon equation perturbation (closedAlgEquiv.symm x) := by
  rw [epsilonCoefficient_apply, toOriginal_fromOriginal]

theorem epsilonCoefficient_polynomial (p : WeightedPoly) :
    epsilonCoefficient (surfaceQuotient 57 1 p) = epsilonElement * polynomialInGraded p := by
  rw [epsilonCoefficient_apply, closedAlgEquiv_symm_polynomial, epsilon_mk]
  change dualToGraded (TrivSqZeroExt.inr (cubicMap p)) = _
  rw [dualToGraded_inr, cubicToGraded_polynomial]

theorem epsilonCoefficient_injective : Function.Injective epsilonCoefficient :=
  originalAlgEquiv.symm.injective.comp
    ((CycleQ2GeometricSurfaceFirstOrder.epsilon_injective equation perturbation equation_regular).comp
      closedAlgEquiv.symm.injective)

theorem reduction_epsilonCoefficient (x : SurfaceRing 57 1) :
    reduction (epsilonCoefficient x) = 0 := by
  rw [reduction_eq_original, toOriginal_epsilonCoefficient,
    CycleQ2GeometricSurfaceFirstOrder.reduction_epsilon, map_zero]

/-- Every element of the genuine reduction kernel has a unique original
epsilon coefficient; no formal-flatness hypothesis is assumed. -/
theorem reduction_zero_iff_epsilonCoefficient (z : GradedDeformation) :
    reduction z = 0 ↔ ∃ x : SurfaceRing 57 1, epsilonCoefficient x = z := by
  constructor
  · intro hz
    have ho : CycleQ2GeometricSurfaceFirstOrder.reduction equation perturbation (toOriginal z) = 0 := by
      apply closedAlgEquiv.injective
      rw [map_zero, ← reduction_eq_original, hz]
    obtain ⟨x,hx⟩ := (CycleQ2GeometricSurfaceFirstOrder.reduction_eq_zero_iff
      equation perturbation (toOriginal z)).mp ho
    refine ⟨closedAlgEquiv x, ?_⟩
    rw [epsilonCoefficient_apply, AlgEquiv.symm_apply_apply, hx, fromOriginal_toOriginal]
  · rintro ⟨x,rfl⟩
    exact reduction_epsilonCoefficient x

theorem closedAlgEquiv_symm_reduction (z : GradedDeformation) :
    closedAlgEquiv.symm (reduction z) =
      CycleQ2GeometricSurfaceFirstOrder.reduction equation perturbation (toOriginal z) := by
  apply closedAlgEquiv.injective
  rw [AlgEquiv.apply_symm_apply]
  exact reduction_eq_original z

/-- The actual multiplication action on epsilon coefficients is the
actual reduced surface multiplication. -/
theorem mul_epsilonCoefficient (z : GradedDeformation) (x : SurfaceRing 57 1) :
    epsilonCoefficient (reduction z * x) = z * epsilonCoefficient x := by
  apply originalAlgEquiv.injective
  change toOriginal (epsilonCoefficient _) = toOriginal (z * epsilonCoefficient x)
  rw [toOriginal_epsilonCoefficient, map_mul toOriginal, toOriginal_epsilonCoefficient,
    map_mul, closedAlgEquiv_symm_reduction]
  exact (CycleQ2GeometricSurfaceFirstOrder.mul_epsilon equation perturbation
    (toOriginal z) (closedAlgEquiv.symm x)).symm

theorem epsilonCoefficient_mul_epsilonCoefficient (x y : SurfaceRing 57 1) :
    epsilonCoefficient x * epsilonCoefficient y = 0 := by
  rw [← mul_epsilonCoefficient, reduction_epsilonCoefficient, zero_mul, map_zero]

/-- Epsilon has weight zero in the original degree-six perturbation. -/
theorem epsilonCoefficient_homogeneous {n : ℕ} {x : SurfaceRing 57 1}
    (hx : x ∈ surfaceGrade 57 1 n) : epsilonCoefficient x ∈ deformationGrade n := by
  obtain ⟨p,hp,rfl⟩ := hx
  change epsilonCoefficient (surfaceQuotient 57 1 p) ∈ deformationGrade n
  rw [epsilonCoefficient_polynomial]
  simpa only [zero_add, polynomialInGraded, AlgHom.comp_apply] using
    SetLike.mul_mem_graded epsilonElement_mem_grade
    (quotientMap_mem_grade (includePolynomial_homogeneous hp))

theorem epsilonCoefficient_one : epsilonCoefficient 1 = epsilonElement := by
  have h := epsilonCoefficient_polynomial 1
  simpa only [map_one, mul_one] using h

theorem epsilonCoefficient_reduction (z : GradedDeformation) :
    epsilonCoefficient (reduction z) = epsilonElement * z := by
  have h := mul_epsilonCoefficient z 1
  simpa only [mul_one, epsilonCoefficient_one, mul_comm z] using h

/-- Faithfulness identifies the annihilator of the original epsilon
with the actual reduction kernel, before localization or projection. -/
theorem epsilon_mul_eq_zero_iff (z : GradedDeformation) :
    epsilonElement * z = 0 ↔ reduction z = 0 := by
  rw [← epsilonCoefficient_reduction]
  exact epsilonCoefficient_injective.eq_iff' (map_zero epsilonCoefficient)

theorem kernel_mul_zero (x y : GradedDeformation)
    (hx : reduction x = 0) (hy : reduction y = 0) : x * y = 0 := by
  obtain ⟨a,rfl⟩ := (reduction_zero_iff_epsilonCoefficient x).mp hx
  obtain ⟨b,rfl⟩ := (reduction_zero_iff_epsilonCoefficient y).mp hy
  exact epsilonCoefficient_mul_epsilonCoefficient a b

theorem reduction_kernel_principal :
    RingHom.ker reduction.toRingHom = Ideal.span ({epsilonElement} : Set GradedDeformation) := by
  ext z
  change reduction z = 0 ↔ _
  constructor
  · intro hz
    obtain ⟨x,hx⟩ := (reduction_zero_iff_epsilonCoefficient z).mp hz
    obtain ⟨y,hy⟩ := reduction_surjective x
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨y, ?_⟩
    rw [mul_comm, ← epsilonCoefficient_reduction, hy, hx]
  · intro hz
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [map_mul, reduction_epsilon, mul_zero]

local instance reductionAlgebra : Algebra GradedDeformation (SurfaceRing 57 1) :=
  reduction.toAlgebra

def epsilonKernelEquiv : SurfaceRing 57 1 ≃ₗ[GradedDeformation] RingHom.ker reduction.toRingHom :=
  LinearEquiv.ofBijective
    (show SurfaceRing 57 1 →ₗ[GradedDeformation] RingHom.ker reduction.toRingHom from
      { toFun := fun x => ⟨epsilonCoefficient x, reduction_epsilonCoefficient x⟩
        map_add' := fun x y => Subtype.ext (epsilonCoefficient.map_add x y)
        map_smul' := fun r x => by
          apply Subtype.ext
          change epsilonCoefficient (reduction r * x) = r * epsilonCoefficient x
          exact mul_epsilonCoefficient r x })
    (by
      constructor
      · intro x y hxy
        exact epsilonCoefficient_injective (congrArg Subtype.val hxy)
      · rintro ⟨z,hz⟩
        obtain ⟨x,hx⟩ := (reduction_zero_iff_epsilonCoefficient z).mp hz
        exact ⟨x, Subtype.ext hx⟩)

end CycleQ2LiteralGradedReduction

end
