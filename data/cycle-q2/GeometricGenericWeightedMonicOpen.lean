import Proposal.AffineResidueDeRhamComplex
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Perfect
import Proposal.GeometricGenericPencilLift
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Proposal.GeometricGenericWeightedCoordinates
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.LaurentSeries
import Proposal.GeometricGenericWeightedPencilEquation
import Proposal.GeometricNormalizedCartierClass

/-!
# Deforming the pencil into a prescribed open of the monic coefficient space

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The pencil parameter in the protected affine function field

The fourth coordinate derivation sends the quotient Y₂/X₂ to 1/X₂.
It follows that this quotient is transcendental over ℂ. Evaluation therefore
embeds the rational function field of the pencil into the protected function
field. The three relative directions kill its entire image.
-/

noncomputable section

namespace CycleQ2ProtectedPencilParameter

open CycleQ2AffineWeightedTransfer Polynomial

/-- A separable minimal polynomial would force the fourth partial to vanish. -/
theorem parameter_transcendental : Transcendental ℂ parameter := by
  intro h
  have hd := (minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval ℂ parameter)
  have hD := congrArg (E 3) (minpoly.aeval ℂ parameter)
  rw [Derivation.map_aeval, map_zero, smul_eq_mul, E_parameter_three] at hD
  exact (mul_ne_zero hd (div_ne_zero one_ne_zero u_ne_zero)) hD

theorem polynomialEvaluation_injective :
    Function.Injective (Polynomial.aeval parameter : Polynomial ℂ →ₐ[ℂ] K) :=
  transcendental_iff_injective.mp parameter_transcendental

/-- Evaluation of the pencil coefficients at the original quotient Y₂/X₂. -/
def evaluation : RatFunc ℂ →ₐ[ℂ] K :=
  RatFunc.liftAlgHom (Polynomial.aeval parameter)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ polynomialEvaluation_injective)

/-- The scalar action of the pencil's function field on the protected affine field. -/
def pencilAlgebra : Algebra (RatFunc ℂ) K := evaluation.toRingHom.toAlgebra

theorem evaluation_injective : Function.Injective evaluation := evaluation.injective

@[simp] theorem evaluation_polynomial (p : Polynomial ℂ) :
    evaluation (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) = Polynomial.aeval parameter p :=
  RatFunc.liftRingHom_algebraMap _ _ p

@[simp] theorem evaluation_X : evaluation RatFunc.X = parameter :=
  (evaluation_polynomial Polynomial.X).trans (Polynomial.aeval_X _)

theorem relativeDerivation_evaluation (j : Fin 3) (r : RatFunc ℂ) :
    relativeDerivation j (evaluation r) = 0 := by
  rw [← RatFunc.num_div_denom r, map_div₀, evaluation_polynomial, evaluation_polynomial,
    Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, relative_parameter]
  simp

end CycleQ2ProtectedPencilParameter
end

/-!
## The generic deformed pencil meets every prescribed nonempty principal open

The coefficient family below is the actual weighted quotient of the protected
deformation constructed in GeometricGenericPencilLift. The two parameters are
represented by C[X_tau][X_lambda]. If a coefficient polynomial is nonzero at
the chosen endpoint, its pullback is nonzero, and remains so in
C(tau)[X_lambda]. A second argument chooses that endpoint in any nonempty
principal open while excluding the original endpoint, thereby supplying a
genuine existing Direction.

This proves algebraic avoidance for the actual pencil. It does not assert that
the good geometric open or a relative correspondence has been constructed.
In particular, no embedding C(tau) -> C fixing C is invoked.

The geometric strategy is due to Ben Diamond and the cited work of Claire
Voisin. Prepared for fqlx with OpenAI ChatGPT assistance.
-/

noncomputable section

namespace CycleQ2GenericPencilOpen

open MvPolynomial CycleQ2IncidenceNormalForm CycleQ2GenericPencilLift

abbrev ParameterIndex := FullInvariantIndex 6
abbrev ParameterRing := MvPolynomial ParameterIndex ℂ
abbrev TwoParameterRing := Polynomial (Polynomial ℂ)
abbrev GenericParameterField := RatFunc ℂ

/-- Constants in C[tau][lambda], with lambda the outer polynomial variable. -/
def constantParameters : ℂ →+* TwoParameterRing :=
  Polynomial.C.comp Polynomial.C

def tau : TwoParameterRing := Polynomial.C Polynomial.X
def lambda : TwoParameterRing := Polynomial.X

def specialize (t l : ℂ) : TwoParameterRing →+* ℂ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom t) l

@[simp] theorem specialize_constant (t l a : ℂ) :
    specialize t l (constantParameters a) = a := by
  simp [specialize, constantParameters]

@[simp] theorem specialize_tau (t l : ℂ) : specialize t l tau = t := by
  simp [specialize, tau]

@[simp] theorem specialize_lambda (t l : ℂ) : specialize t l lambda = l := by
  simp [specialize, lambda]

@[simp] theorem specialize_comp_constants (t l : ℂ) :
    (specialize t l).comp constantParameters = RingHom.id ℂ := by
  ext a
  exact specialize_constant t l a

/-- The original quotient equation, retaining both polynomial parameters. -/
def universalPencil : MvPolynomial (Fin 5) TwoParameterRing :=
  X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6 + X 3 ^ 6 + C (1 + lambda ^ 6) * X 4 ^ 3 +
    C (constantParameters (1 / 2 : ℂ)) *
      (X 0 ^ 3 * X 1 * X 2 * X 3 +
        C lambda * X 1 ^ 3 * X 3 * X 4 + C lambda * X 0 * X 2 * X 4 ^ 2)

theorem universalPencil_specialize (t l : ℂ) :
    MvPolynomial.map (specialize t l) universalPencil = weightedPencil l := by
  simp [universalPencil, weightedPencil]

def universalDeformation (c : ParameterIndex → ℂ) :
    MvPolynomial (Fin 5) TwoParameterRing :=
  universalPencil + C tau * MvPolynomial.map constantParameters (endpointDifference c)

theorem universalDeformation_specialize (c : ParameterIndex → ℂ) (t l : ℂ) :
    MvPolynomial.map (specialize t l) (universalDeformation c) =
      quotientDeformation t l (endpointDifference c) := by
  simp only [universalDeformation, map_add, map_mul, MvPolynomial.map_C,
    specialize_tau, MvPolynomial.map_map, specialize_comp_constants,
    MvPolynomial.map_id, universalPencil_specialize, quotientDeformation]

def universalCoefficient (c : ParameterIndex → ℂ) (e : ParameterIndex) :
    TwoParameterRing :=
  (universalDeformation c).coeff (fullExponentOf e.val)

theorem universalCoefficient_specialize (c : ParameterIndex → ℂ)
    (e : ParameterIndex) (t l : ℂ) :
    specialize t l (universalCoefficient c e) =
      (quotientDeformation t l (endpointDifference c)).coeff (fullExponentOf e.val) := by
  have h := congrArg (fun p : MvPolynomial (Fin 5) ℂ => p.coeff (fullExponentOf e.val))
    (universalDeformation_specialize c t l)
  simpa only [MvPolynomial.coeff_map, universalCoefficient] using h

@[simp] theorem universalCoefficient_endpoint (c : ParameterIndex → ℂ)
    (e : ParameterIndex) : specialize 1 0 (universalCoefficient c e) = c e := by
  rw [universalCoefficient_specialize, fullInvariant_endpoint,
    fullInvariantPolynomial_coeff]

/-- Pullback of equations on the full invariant coefficient space. -/
def parameterPullback (c : ParameterIndex → ℂ) : ParameterRing →+* TwoParameterRing :=
  MvPolynomial.eval₂Hom constantParameters (universalCoefficient c)

theorem parameterPullback_specialize (c : ParameterIndex → ℂ) (t l : ℂ) :
    (specialize t l).comp (parameterPullback c) =
      MvPolynomial.eval (fun e =>
        (quotientDeformation t l (endpointDifference c)).coeff (fullExponentOf e.val)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [parameterPullback]
  · intro e
    simp only [RingHom.comp_apply, parameterPullback, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval_X, universalCoefficient_specialize]

@[simp] theorem parameterPullback_endpoint (c : ParameterIndex → ℂ)
    (f : ParameterRing) : specialize 1 0 (parameterPullback c f) = MvPolynomial.eval c f := by
  have h : (specialize 1 0).comp (parameterPullback c) = MvPolynomial.eval c := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [parameterPullback]
    · intro e
      simp [parameterPullback]
  exact RingHom.congr_fun h f

/-- A good endpoint prevents the actual two-parameter family from lying
entirely in the closed exceptional locus. -/
theorem parameterPullback_ne_zero (c : ParameterIndex → ℂ) (f : ParameterRing)
    (hf : MvPolynomial.eval c f ≠ 0) : parameterPullback c f ≠ 0 := by
  intro h
  apply hf
  rw [← parameterPullback_endpoint c f, h, map_zero]

/-- Only the tau coefficient ring is localized; lambda remains a variable. -/
def genericCoefficients : TwoParameterRing →+* Polynomial GenericParameterField :=
  Polynomial.mapRingHom (algebraMap (Polynomial ℂ) (RatFunc ℂ))

theorem genericCoefficients_injective : Function.Injective genericCoefficients :=
  Polynomial.map_injective _ (RatFunc.algebraMap_injective ℂ)

def genericOpenPolynomial (c : ParameterIndex → ℂ) (f : ParameterRing) :
    Polynomial GenericParameterField := genericCoefficients (parameterPullback c f)

/-- The actual constant-field embedding used in the generic coefficient ring. -/
def genericConstants : ℂ →+* GenericParameterField :=
  (algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp Polynomial.C

/-- Evaluate the actual generic coefficient family at a pencil parameter. -/
def genericCoefficientPoint (c : ParameterIndex → ℂ) (l : GenericParameterField)
    (e : ParameterIndex) : GenericParameterField :=
  (genericCoefficients (universalCoefficient c e)).eval l

/-- The polynomial detected below is literally the given exceptional-locus
equation evaluated at the generic pencil's coefficient point. -/
theorem genericOpenPolynomial_eval (c : ParameterIndex → ℂ) (f : ParameterRing)
    (l : GenericParameterField) :
    (genericOpenPolynomial c f).eval l =
      MvPolynomial.eval₂Hom genericConstants (genericCoefficientPoint c l) f := by
  let φ : TwoParameterRing →+* GenericParameterField :=
    (Polynomial.evalRingHom l).comp genericCoefficients
  have hconstants : φ.comp constantParameters = genericConstants := by
    ext a
    simp [φ, constantParameters, genericCoefficients, genericConstants,
      Polynomial.coe_mapRingHom]
  change φ (MvPolynomial.eval₂Hom constantParameters (universalCoefficient c) f) = _
  rw [MvPolynomial.map_eval₂Hom, hconstants]
  rfl

/-- Nonvanishing survives passage to the generic deformation parameter. -/
theorem genericOpenPolynomial_ne_zero (c : ParameterIndex → ℂ) (f : ParameterRing)
    (hf : MvPolynomial.eval c f ≠ 0) : genericOpenPolynomial c f ≠ 0 := by
  intro h
  apply parameterPullback_ne_zero c f hf
  apply genericCoefficients_injective
  simpa only [map_zero, genericOpenPolynomial] using h

/-- The generic pencil has an actual point outside the pulled-back closed
locus, over its rational-function coefficient field. -/
theorem exists_generic_parameter (c : ParameterIndex → ℂ) (f : ParameterRing)
    (hf : MvPolynomial.eval c f ≠ 0) :
    ∃ l : GenericParameterField, (genericOpenPolynomial c f).eval l ≠ 0 := by
  by_contra h
  push_neg at h
  apply genericOpenPolynomial_ne_zero c f hf
  apply Polynomial.funext
  intro l
  simpa only [Polynomial.eval_zero] using h l

theorem exists_generic_coefficient_point (c : ParameterIndex → ℂ) (f : ParameterRing)
    (hf : MvPolynomial.eval c f ≠ 0) :
    ∃ l : GenericParameterField,
      MvPolynomial.eval₂Hom genericConstants (genericCoefficientPoint c l) f ≠ 0 := by
  obtain ⟨l, hl⟩ := exists_generic_parameter c f hf
  exact ⟨l, by simpa only [genericOpenPolynomial_eval] using hl⟩

/-- The monomial X3^6 is an actual coefficient of the invariant family. -/
def separatingIndex : ParameterIndex := ⟨![0, 0, 0, 6, 0], by decide⟩

def baseCoefficient : ℂ :=
  (weightedPencil 0).coeff (fullExponentOf separatingIndex.val)

def separatingPolynomial : ParameterRing := X separatingIndex - C baseCoefficient

theorem separatingPolynomial_ne_zero : separatingPolynomial ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : ParameterIndex => baseCoefficient + 1)) h
  simp [separatingPolynomial] at he

/-- Every nonempty principal open contains an endpoint different from the
protected quotient, so the pre-existing Direction has no missing premise. -/
theorem exists_endpoint_in_principal_open (f : ParameterRing) (hf : f ≠ 0) :
    ∃ c : ParameterIndex → ℂ,
      MvPolynomial.eval c f ≠ 0 ∧ endpointDifference c ≠ 0 := by
  have hprod : f * separatingPolynomial ≠ 0 :=
    mul_ne_zero hf separatingPolynomial_ne_zero
  have hex : ∃ c : ParameterIndex → ℂ,
      MvPolynomial.eval c (f * separatingPolynomial) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hprod
    apply MvPolynomial.funext
    intro c
    simpa only [map_zero] using h c
  obtain ⟨c, hc⟩ := hex
  rw [map_mul, mul_ne_zero_iff] at hc
  refine ⟨c, hc.1, ?_⟩
  intro hz
  have hp : fullInvariantPolynomial 6 c = weightedPencil 0 := sub_eq_zero.mp hz
  have he := congrArg
    (fun p : WeightedPoly => p.coeff (fullExponentOf separatingIndex.val)) hp
  have hcoeff : c separatingIndex = baseCoefficient := by
    simpa only [fullInvariantPolynomial_coeff, baseCoefficient] using he
  apply hc.2
  simp only [separatingPolynomial, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, hcoeff, sub_self]

/-- A nonempty principal open gives both a valid protected deformation
direction and a generic pencil meeting that open. The construction uses the
original full invariant coefficient space throughout. -/
theorem exists_direction_and_generic_open (f : ParameterRing) (hf : f ≠ 0) :
    ∃ (c : ParameterIndex → ℂ) (hc : endpointDifference c ≠ 0),
      (endpointDirection c hc).polynomial = affineLift (endpointDifference c) ∧
      MvPolynomial.eval c f ≠ 0 ∧ genericOpenPolynomial c f ≠ 0 ∧
      ∃ l : GenericParameterField, (genericOpenPolynomial c f).eval l ≠ 0 := by
  obtain ⟨c, hgood, hc⟩ := exists_endpoint_in_principal_open f hf
  exact ⟨c, hc, rfl, hgood, genericOpenPolynomial_ne_zero c f hgood,
    exists_generic_parameter c f hgood⟩

end CycleQ2GenericPencilOpen

end

/-!
## Principal opens at the weighted pencil's function-field point

The deformation parameter specializes to the Laurent indeterminate. The ratio
of weighted coordinates specializes to the constant Laurent series whose
coefficient is the original transcendental pencil parameter. Consequently the
actual pair is algebraically independent, and the weighted coefficient point
lies in every principal open containing its chosen endpoint.
-/

noncomputable section

namespace CycleQ2BivariateLaurentEvaluation
open Polynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Exchange the two polynomial variables, evaluate the coefficient polynomials
at the given field element, and include the remaining polynomial in Laurent series. -/
def laurentEvaluation (a : K) : Polynomial (Polynomial k) →+* LaurentSeries K :=
  (algebraMap (Polynomial K) (LaurentSeries K)).comp
    ((Polynomial.mapRingHom (Polynomial.aeval (R := k) a).toRingHom).comp
      (Polynomial.Bivariate.swap (R := k)).toRingEquiv.toRingHom)

theorem laurentEvaluation_injective (a : K)
    (ha : Function.Injective (Polynomial.aeval (R := k) a)) :
    Function.Injective (laurentEvaluation (k := k) a) :=
  (Polynomial.algebraMap_hahnSeries_injective (Γ := ℤ) (R := K)).comp
    ((Polynomial.map_injective _ ha).comp (Polynomial.Bivariate.swap (R := k)).injective)

theorem laurentEvaluation_constant (a : K) (v : k) :
    laurentEvaluation a (C (C v)) = HahnSeries.single 0 (algebraMap k K v) := by
  change algebraMap (Polynomial K) (LaurentSeries K)
    ((Bivariate.swap (C (C v))).map (aeval a).toRingHom) = _
  simp only [Bivariate.swap_C_C, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_C, Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
  all_goals rfl

theorem laurentEvaluation_tau (a : K) :
    laurentEvaluation (k := k) a (C X) = HahnSeries.single 1 1 := by
  change algebraMap (Polynomial K) (LaurentSeries K)
    ((Bivariate.swap ((C X) : Polynomial (Polynomial k))).map (aeval a).toRingHom) = _
  simp only [Bivariate.swap_X, Polynomial.map_X, Polynomial.algebraMap_hahnSeries_apply,
    Polynomial.coe_X, HahnSeries.ofPowerSeries_X]

theorem laurentEvaluation_lambda (a : K) :
    laurentEvaluation (k := k) a X = HahnSeries.single 0 a := by
  change algebraMap (Polynomial K) (LaurentSeries K)
    ((Bivariate.swap (X : Polynomial (Polynomial k))).map (aeval a).toRingHom) = _
  simp only [Bivariate.swap_Y, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_X, Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
  all_goals rfl

/-- Generator values identify any two-parameter evaluation with this injection. -/
theorem eq_laurentEvaluation (a : K) (f : Polynomial (Polynomial k) →+* LaurentSeries K)
    (hc : ∀ v, f (C (C v)) = HahnSeries.single 0 (algebraMap k K v))
    (hτ : f (C X) = HahnSeries.single 1 1) (hl : f X = HahnSeries.single 0 a) :
    f = laurentEvaluation a := by
  apply Polynomial.ringHom_ext
  · intro p
    have eqC : f.comp (C : Polynomial k →+* Polynomial (Polynomial k)) =
        (laurentEvaluation (k := k) a).comp C :=
      Polynomial.ringHom_ext (fun v => (hc v).trans (laurentEvaluation_constant a v).symm)
        (hτ.trans (laurentEvaluation_tau a).symm)
    exact RingHom.congr_fun eqC p
  · exact hl.trans (laurentEvaluation_lambda a).symm

end CycleQ2BivariateLaurentEvaluation

namespace CycleQ2GenericWeightedOpen

open CycleQ2GenericPencilOpen CycleQ2GenericPencilLift
open CycleQ2GenericSpecialization (Direction RF parameter)

attribute [local instance] CycleQ2GenericSpecialization.coefficientAlgebra

/-- Evaluate the two parameters at their actual values in the generic function field. -/
def evaluation (d : Direction) : TwoParameterRing →+* RF :=
  Polynomial.eval₂RingHom (Polynomial.aeval (R := ℂ) (parameter d)).toRingHom
    CycleQ2GenericWeightedCoordinates.lambda

@[simp] theorem evaluation_constant (d : Direction) (a : ℂ) :
    evaluation d (constantParameters a) = algebraMap ℂ RF a := by
  simp [evaluation, constantParameters]

@[simp] theorem evaluation_comp_constants (d : Direction) :
    (evaluation d).comp constantParameters = algebraMap ℂ RF :=
  RingHom.ext (evaluation_constant d)

@[simp] theorem evaluation_tau (d : Direction) :
    evaluation d tau = parameter d := by simp [evaluation, tau]

@[simp] theorem evaluation_lambda (d : Direction) :
    evaluation d CycleQ2GenericPencilOpen.lambda = CycleQ2GenericWeightedCoordinates.lambda := by
  simp [evaluation, CycleQ2GenericPencilOpen.lambda]

/-- The Laurent specialization fixes the quotient of the fourth and first affine coordinates. -/
theorem specialize_lambda (d : Direction) :
    CycleQ2GenericSpecialization.specialize d CycleQ2GenericWeightedCoordinates.lambda =
      HahnSeries.single 0 CycleQ2AffineWeightedTransfer.parameter := by
  have h (j : Fin 4) : CycleQ2GenericSpecialization.specialize d
      (CycleQ2Bridge.polynomialMap 4 (MvPolynomial.X j.succ)) =
      HahnSeries.C (Γ := ℤ) (CycleQ2FormalSpecialization.fieldCoordinate j.succ) := by
    rw [CycleQ2GenericSpecialization.specialize_polynomial,
      CycleQ2GenericSpecialization.formalMap_X_succ, HahnSeries.ofPowerSeries_C]
  change CycleQ2GenericSpecialization.specialize d
    (CycleQ2Bridge.polynomialMap 4 (MvPolynomial.X (3 : Fin 4).succ) /
      CycleQ2Bridge.polynomialMap 4 (MvPolynomial.X (0 : Fin 4).succ)) = _
  rw [map_div₀, h, h, ← map_div₀]
  rfl

/-- The two-parameter evaluation specializes to the injective Laurent-series map. -/
theorem specialize_evaluation (d : Direction) :
    (CycleQ2GenericSpecialization.specialize d).toRingHom.comp (evaluation d) =
      CycleQ2BivariateLaurentEvaluation.laurentEvaluation (k := ℂ)
        CycleQ2AffineWeightedTransfer.parameter := by
  apply CycleQ2BivariateLaurentEvaluation.eq_laurentEvaluation
  · intro a
    change CycleQ2GenericSpecialization.specialize d (evaluation d (constantParameters a)) = _
    rw [evaluation_constant, AlgHom.commutes]
    rfl
  · change CycleQ2GenericSpecialization.specialize d (evaluation d tau) = _
    rw [evaluation_tau, CycleQ2GenericSpecialization.specialize_parameter]
  · change CycleQ2GenericSpecialization.specialize d
        (evaluation d CycleQ2GenericPencilOpen.lambda) = _
    rw [evaluation_lambda, specialize_lambda]

theorem evaluation_injective (d : Direction) : Function.Injective (evaluation d) := by
  intro p q h
  apply CycleQ2BivariateLaurentEvaluation.laurentEvaluation_injective _
    CycleQ2ProtectedPencilParameter.polynomialEvaluation_injective
  rw [← specialize_evaluation d]
  exact congrArg (CycleQ2GenericSpecialization.specialize d) h

/-- The coefficient vector of the universal deformation at the actual pair. -/
def coefficientPoint (d : Direction) (c : ParameterIndex → ℂ) (e : ParameterIndex) : RF :=
  evaluation d (universalCoefficient c e)

theorem parameterPullback_evaluation (d : Direction) (c : ParameterIndex → ℂ) (f : ParameterRing) :
    evaluation d (parameterPullback c f) =
      MvPolynomial.eval₂Hom (algebraMap ℂ RF) (coefficientPoint d c) f := by
  change evaluation d (MvPolynomial.eval₂Hom constantParameters (universalCoefficient c) f) = _
  rw [MvPolynomial.map_eval₂Hom, evaluation_comp_constants]
  rfl

/-- A nonzero two-parameter pullback stays nonzero at the actual function-field point. -/
theorem coefficientPoint_ne_zero (d : Direction) (c : ParameterIndex → ℂ) (f : ParameterRing)
    (h : parameterPullback c f ≠ 0) :
    MvPolynomial.eval₂Hom (algebraMap ℂ RF) (coefficientPoint d c) f ≠ 0 := by
  rw [← parameterPullback_evaluation]
  intro hz
  exact h (evaluation_injective d (hz.trans (map_zero (evaluation d)).symm))

/-- Every nonempty principal open admits an actual endpoint direction whose
weighted pencil's function-field point lies in that open. -/
theorem exists_direction_in_principal_open (f : ParameterRing) (hf : f ≠ 0) :
    ∃ (c : ParameterIndex → ℂ) (hc : endpointDifference c ≠ 0),
      MvPolynomial.eval c f ≠ 0 ∧
      MvPolynomial.eval₂Hom (algebraMap ℂ RF) (coefficientPoint (endpointDirection c hc) c) f ≠ 0 := by
  obtain ⟨c, hgood, hc⟩ := exists_endpoint_in_principal_open f hf
  exact ⟨c, hc, hgood, coefficientPoint_ne_zero _ c f (parameterPullback_ne_zero c f hgood)⟩

end CycleQ2GenericWeightedOpen
end

/-!
## The actual deformed pencil on the monic coefficient chart

At the chosen endpoint the coefficient of the cube of the weight-two variable
is one. Inverting it normalizes the full pencil to a monic sextic. Every
nonempty principal open of this chart admits a pencil whose generic point
lies in that open.
-/

noncomputable section

namespace CycleQ2GenericWeightedMonicOpen

open MvPolynomial CycleQ2IncidenceNormalForm CycleQ2GenericPencilLift CycleQ2GenericPencilOpen

/-- Extend a point of the monic chart to all 45 coefficients. -/
def monicPoint (y : FullSexticTailIndex → ℂ) (e : FullInvariantIndex 6) : ℂ :=
  if he : (e.val 4).val < 3 then y ⟨e, he⟩ else 1

@[simp] theorem monicPoint_tail (y : FullSexticTailIndex → ℂ) (e : FullSexticTailIndex) :
    monicPoint y e.val = y e := by simp only [monicPoint, dif_pos e.property]

@[simp] theorem monicPoint_leading (y : FullSexticTailIndex → ℂ) :
    monicPoint y fullSexticLeadingIndex = 1 := by
  have h := (fullSextic_tail_iff_ne fullSexticLeadingIndex).not.mpr (not_not.mpr rfl)
  simp only [monicPoint, dif_neg h]

private def separatingTail : FullSexticTailIndex := ⟨separatingIndex, by decide⟩

/-- Choose an endpoint of the normalized family where the open equation
holds and the deformation direction is nonzero. -/
theorem exists_monic_endpoint (f : MvPolynomial FullSexticTailIndex ℂ) (hf : f ≠ 0) :
    ∃ y : FullSexticTailIndex → ℂ, eval y f ≠ 0 ∧ endpointDifference (monicPoint y) ≠ 0 := by
  let s : MvPolynomial FullSexticTailIndex ℂ := X separatingTail - C baseCoefficient
  have hs : s ≠ 0 := by
    intro hz
    have h := congrArg (eval (fun _ : FullSexticTailIndex => baseCoefficient + 1)) hz
    simp [s] at h
  have he : ∃ y : FullSexticTailIndex → ℂ, eval y (f * s) ≠ 0 := by
    by_contra! h
    apply mul_ne_zero hf hs
    apply MvPolynomial.funext
    intro y
    simpa only [map_zero] using h y
  obtain ⟨y, hy⟩ := he
  rw [map_mul, mul_ne_zero_iff] at hy
  refine ⟨y, hy.1, ?_⟩
  intro hzero
  have h := congrArg (fun p : MvPolynomial (Fin 5) ℂ => p.coeff (fullExponentOf separatingIndex.val))
    (show fullInvariantPolynomial 6 (monicPoint y) = weightedPencil 0 from sub_eq_zero.mp hzero)
  have hv : y separatingTail = baseCoefficient := by
    rw [fullInvariantPolynomial_coeff] at h
    exact (monicPoint_tail y separatingTail).symm.trans h
  apply hy.2
  simp only [s, map_sub, eval_X, eval_C, hv, sub_self]

/-- Clearing the common leading coefficient preserves all inequalities detected
by evaluation at a monic endpoint. -/
private theorem normalized_eval_ne_zero {K : Type*} [Field K]
    (φ : TwoParameterRing →+* K) (hφ : Function.Injective φ)
    (c : ParameterIndex → ℂ) (hmonic : c fullSexticLeadingIndex = 1)
    (f : MvPolynomial FullSexticTailIndex ℂ) (hf : eval (fun e : FullSexticTailIndex => c e.val) f ≠ 0) :
    φ (universalCoefficient c fullSexticLeadingIndex) ≠ 0 ∧
    eval₂Hom (φ.comp constantParameters)
        (fun e : FullSexticTailIndex => φ (universalCoefficient c e.val) /
          φ (universalCoefficient c fullSexticLeadingIndex)) f ≠ 0 := by
  let L := universalCoefficient c fullSexticLeadingIndex
  let Ψ := eval₂Hom (φ.comp constantParameters)
    (fun e : FullSexticTailIndex => φ (universalCoefficient c e.val) / φ L)
  let ψ := eval (fun e : FullSexticTailIndex => c e.val)
  have hL : specialize 1 0 L = 1 := (universalCoefficient_endpoint c _).trans hmonic
  have hL' : φ L ≠ 0 := by
    intro hz
    have h := hφ (hz.trans (map_zero φ).symm)
    rw [h, map_zero] at hL
    exact zero_ne_one hL
  have hc (p : MvPolynomial FullSexticTailIndex ℂ) : ∃ n d : TwoParameterRing,
      specialize 1 0 n = ψ p ∧ specialize 1 0 d = 1 ∧ φ n = Ψ p * φ d := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact ⟨constantParameters a, 1, by simp [ψ], map_one _, by simp [Ψ]⟩
    | add p q hp hq =>
      obtain ⟨n, d, hn, hd, hz⟩ := hp
      obtain ⟨n', d', hn', hd', hz'⟩ := hq
      exact ⟨n * d' + n' * d, d * d', by simp [hn, hd, hn', hd'],
        by simp [hd, hd'], by simp only [map_mul, map_add, hz, hz']; ring⟩
    | mul_X p i hp =>
      obtain ⟨n, d, hn, hd, hz⟩ := hp
      refine ⟨n * universalCoefficient c i.val, d * L, ?_, ?_, ?_⟩
      · simp only [map_mul, universalCoefficient_endpoint, hn, ψ, eval_X]
      · simp [hd, hL]
      · simp only [map_mul, hz]
        rw [show Ψ (X i) = φ (universalCoefficient c i.val) / φ L by simp [Ψ]]
        field_simp [hL']
  refine ⟨hL', ?_⟩
  intro hz
  change Ψ f = 0 at hz
  obtain ⟨n, d, hn, _, h⟩ := hc f
  rw [hz, zero_mul] at h
  have hn0 := hφ (h.trans (map_zero φ).symm)
  apply hf
  simpa only [hn0, map_zero] using hn.symm

private theorem universalPencil_leading :
    universalPencil.coeff (Finsupp.single 4 3) = 1 + CycleQ2GenericPencilOpen.lambda ^ 6 := by
  let l := CycleQ2GenericPencilOpen.lambda
  let k := constantParameters (1 / 2 : ℂ)
  have fac : universalPencil = X 0 * (X 0 ^ 5 + C k *
        (X 0 ^ 2 * X 1 * X 2 * X 3 + C l * X 2 * X 4 ^ 2)) +
      X 1 * (X 1 ^ 5 + C k * C l * X 1 ^ 2 * X 3 * X 4) +
      X 2 * X 2 ^ 5 + X 3 * X 3 ^ 5 + C (1 + l ^ 6) * X 4 ^ 3 := by
    dsimp only [universalPencil, k, l]
    ring
  rw [fac]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul', coeff_C_mul, coeff_X_pow,
    Finsupp.support_single _ (by decide : (3 : ℕ) ≠ 0), Finset.mem_singleton,
    (by decide : (0 : Fin 5) ≠ 4), (by decide : (1 : Fin 5) ≠ 4),
    (by decide : (2 : Fin 5) ≠ 4), (by decide : (3 : Fin 5) ≠ 4),
    ite_false, zero_add]
  norm_num [l]

/-- For a monic endpoint the direction has no pure weight-two cube term. -/
theorem universalCoefficient_leading (c : ParameterIndex → ℂ) (hm : c fullSexticLeadingIndex = 1) :
    universalCoefficient c fullSexticLeadingIndex = 1 + CycleQ2GenericPencilOpen.lambda ^ 6 := by
  have hb : (weightedPencil 0).coeff (Finsupp.single 4 3) = 1 := by
    rw [← universalPencil_specialize 1 0, coeff_map, universalPencil_leading]
    simp
  have h0 : (endpointDifference c).coeff (Finsupp.single 4 3) = 0 := by
    rw [endpointDifference, coeff_sub, hb, ← fullSexticLeadingIndex_exponent,
      fullInvariantPolynomial_coeff, hm, sub_self]
  simp only [universalCoefficient, fullSexticLeadingIndex_exponent, universalDeformation,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, universalPencil_leading, coeff_C_mul, coeff_map, h0, map_zero, mul_zero, add_zero]

private theorem parameter_ext {p q : TwoParameterRing}
    (h : ∀ t l : ℂ, specialize t l p = specialize t l q) : p = q := by
  apply Polynomial.ext
  intro n
  apply Polynomial.funext
  intro t
  have hr : p.map (Polynomial.evalRingHom t) = q.map (Polynomial.evalRingHom t) := by
    apply Polynomial.funext
    intro l
    simpa only [specialize, Polynomial.coe_eval₂RingHom, Polynomial.eval_map] using h t l
  simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] using
    congrArg (fun g : Polynomial ℂ => g.coeff n) hr

theorem universalDeformation_coefficients (c : ParameterIndex → ℂ) :
    universalDeformation c = fullInvariantPolynomial 6 (universalCoefficient c) := by
  apply MvPolynomial.ext
  intro m
  apply parameter_ext
  intro t l
  have hf : MvPolynomial.map (specialize t l) (fullInvariantPolynomial 6 (universalCoefficient c)) =
      quotientDeformation t l (endpointDifference c) := by
    rw [map_fullInvariantPolynomial]
    change fullInvariantPolynomial 6 (fun e => specialize t l (universalCoefficient c e)) = _
    simp only [universalCoefficient_specialize]
    exact fullInvariantPolynomial_of_homogeneous ((weightedPencil_homogeneous l).add
      ((endpointDifference_homogeneous c).C_mul t))
  simpa only [coeff_map] using congrArg (fun g : WeightedPoly => g.coeff m)
    ((universalDeformation_specialize c t l).trans hf.symm)

open CycleQ2GenericWeightedOpen CycleQ2GenericSpecialization

/-- The intrinsic pencil ratio determines the leading coefficient at each monic endpoint. -/
theorem coefficientPoint_leading (d : Direction) (c : ParameterIndex → ℂ)
    (hm : c fullSexticLeadingIndex = 1) :
    coefficientPoint d c fullSexticLeadingIndex = 1 + CycleQ2GenericWeightedCoordinates.lambda ^ 6 := by
  rw [coefficientPoint, universalCoefficient_leading c hm, map_add, map_one, map_pow, evaluation_lambda]

/-- The actual coefficients of the normalized weighted sextic. -/
def normalizedCoefficientPoint (d : Direction) (c : ParameterIndex → ℂ)
    (e : FullSexticTailIndex) : RF :=
  coefficientPoint d c e.val / coefficientPoint d c fullSexticLeadingIndex

/-- Evaluation of the universal equation gives the weighted equation in the deformed field. -/
theorem map_universalDeformation (d : Direction) (c : ParameterIndex → ℂ) :
    MvPolynomial.map (evaluation d) (universalDeformation c) =
      CycleQ2GenericWeightedPencilEquation.equation (parameter d)
        CycleQ2GenericWeightedCoordinates.lambda (endpointDifference c) := by
  have htwo : (algebraMap ℂ RF) (2 : ℂ) = 2 := map_ofNat _ 2
  simp [universalDeformation, universalPencil, CycleQ2GenericWeightedPencilEquation.equation,
    MvPolynomial.map_map, htwo]

theorem coefficientPoint_eq_coeff (d : Direction) (c : ParameterIndex → ℂ) (e : ParameterIndex) :
    coefficientPoint d c e =
      (CycleQ2GenericWeightedPencilEquation.equation (parameter d)
        CycleQ2GenericWeightedCoordinates.lambda (endpointDifference c)).coeff (fullExponentOf e.val) := by
  rw [← map_universalDeformation, coeff_map]
  rfl

/-- Dividing the actual deformed sextic by its leading coefficient puts it in the original
44-coordinate monic family. -/
theorem equation_eq_leading_mul_normalized (d : Direction) (c : ParameterIndex → ℂ)
    (h : coefficientPoint d c fullSexticLeadingIndex ≠ 0) :
    CycleQ2GenericWeightedPencilEquation.equation (parameter d)
        CycleQ2GenericWeightedCoordinates.lambda (endpointDifference c) =
      C (coefficientPoint d c fullSexticLeadingIndex) * normalizedFullSextic (normalizedCoefficientPoint d c) := by
  rw [← map_universalDeformation, universalDeformation_coefficients, map_fullInvariantPolynomial]
  change fullInvariantPolynomial 6 (coefficientPoint d c) = _
  rw [fullInvariantPolynomial_sextic]
  have hi : (↑(Units.mk0 _ h)⁻¹ : RF) = (coefficientPoint d c fullSexticLeadingIndex)⁻¹ := rfl
  have ht : (fun e : FullSexticTailIndex => (↑(Units.mk0 _ h)⁻¹ : RF) * coefficientPoint d c e.val) =
      normalizedCoefficientPoint d c := by
    funext e
    rw [hi, normalizedCoefficientPoint, div_eq_mul_inv, mul_comm]
  exact (rawFullSextic_eq_unit_mul (Units.mk0 _ h) (fun e : FullSexticTailIndex => coefficientPoint d c e.val)).trans
    (congrArg (fun b => C (coefficientPoint d c fullSexticLeadingIndex) * normalizedFullSextic b) ht)

/-- Every nonempty principal open of the monic coefficient chart contains an actual
generic weighted pencil with both parameters evaluated in its deformed function field. -/
theorem exists_direction_in_monic_open (f : MvPolynomial FullSexticTailIndex ℂ) (hf : f ≠ 0) :
    ∃ (c : ParameterIndex → ℂ) (hc : endpointDifference c ≠ 0),
      c fullSexticLeadingIndex = 1 ∧
      eval (fun e : FullSexticTailIndex => c e.val) f ≠ 0 ∧
      coefficientPoint (endpointDirection c hc) c fullSexticLeadingIndex ≠ 0 ∧
      eval₂Hom (algebraMap ℂ RF) (normalizedCoefficientPoint (endpointDirection c hc) c) f ≠ 0 := by
  obtain ⟨y, hy, hc⟩ := exists_monic_endpoint f hf
  let c := monicPoint y
  have hf' : eval (fun e : FullSexticTailIndex => c e.val) f ≠ 0 := by
    simpa only [c, monicPoint_tail] using hy
  refine ⟨c, hc, monicPoint_leading y, hf', ?_⟩
  have h := normalized_eval_ne_zero (evaluation (endpointDirection c hc))
    (evaluation_injective _) c (monicPoint_leading y) f hf'
  rw [evaluation_comp_constants] at h
  change evaluation (endpointDirection c hc) (universalCoefficient c fullSexticLeadingIndex) ≠ 0 ∧
    eval₂Hom (algebraMap ℂ RF) (fun e : FullSexticTailIndex =>
      evaluation (endpointDirection c hc) (universalCoefficient c e.val) /
        evaluation (endpointDirection c hc) (universalCoefficient c fullSexticLeadingIndex)) f ≠ 0
  exact h

end CycleQ2GenericWeightedMonicOpen
end
