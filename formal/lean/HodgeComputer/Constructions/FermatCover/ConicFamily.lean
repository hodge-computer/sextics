import HodgeComputer.Constructions.FermatCover.ConicIncidence
import HodgeComputer.Constructions.ResidueCalculus.AlgebraicFields
import HodgeComputer.Constructions.ResidueCalculus.PolynomialNormal

/-!
The finite algebraic coefficient field of the moving-conic family over the
Fermat endpoint field, its polynomial normal vector, and the polynomial family
satisfying the quotient hypersurface equation.

Adapted from `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT
assistance) and `DiamondJM`'s paired-coupling specialization (with Claude Code
assistance).
-/

noncomputable section

namespace FermatCover.Conic

open Polynomial ResidueCalculus FermatCover.Seed
open scoped BigOperators

section ConicNormal

variable {R : Type*} [Field R]

/-- Positive-degree variations in precisely the twelve incidence variables. -/
def coordinateVariation (j : Index) : Fin 5 → Polynomial R :=
  Pi.single (coefficientCoordinate j) (Polynomial.X ^ coefficientDegree j)

/-- The constant normal direction on the endpoint chart `x₁ = 0`, `x₀ ≠ 0`. -/
def constantNormal (x : Fin 5 → R) : Fin 5 → Polynomial R :=
  Pi.single 0 (Polynomial.C ((6 * x 0 ^ 5)⁻¹))

private theorem pairing_single (G : Fin 5 → Polynomial R) (i : Fin 5) (p : Polynomial R) :
    polynomialPairing G (Pi.single i p) = G i * p := by
  simp [polynomialPairing, Pi.single_apply]

theorem coordinateVariation_pairing (G : Fin 5 → Polynomial R) (j : Index) :
    polynomialPairing G (coordinateVariation j) =
      G (coefficientCoordinate j) * Polynomial.X ^ coefficientDegree j :=
  pairing_single G _ _

theorem coordinateVariation_constant (j : Index) (i : Fin 5) :
    (coordinateVariation (R := R) j i).coeff 0 = 0 := by
  by_cases hi : i = coefficientCoordinate j
  · simp [coordinateVariation, hi, Polynomial.coeff_X_pow,
      (ne_of_gt (coefficientDegree_pos j)).symm]
  · simp [coordinateVariation, hi]

theorem coordinateVariation_pairing_constant (G : Fin 5 → Polynomial R) (j : Index) :
    (polynomialPairing G (coordinateVariation j)).coeff 0 = 0 := by
  simp only [polynomialPairing, Polynomial.finsetSum_coeff, Polynomial.mul_coeff_zero,
    coordinateVariation_constant, mul_zero, Finset.sum_const_zero]

theorem gradient_zero_constant (alpha beta k : R) (x : Fin 5 → R)
    (v : Index → R) (hx : x 1 = 0) :
    (gradient (Polynomial.C alpha) (Polynomial.C beta) (valueCurve k x v) 0).coeff 0 =
      6 * x 0 ^ 5 := by
  change Polynomial.constantCoeff
    (6 * (valueCurve k x v 0) ^ 5 + 3 * Polynomial.C alpha * (valueCurve k x v 0) ^ 2 *
      valueCurve k x v 1 * valueCurve k x v 4) = _
  simp only [map_add, map_mul, map_pow, map_ofNat]
  simp [Polynomial.constantCoeff_apply, hx]

theorem gradient_zero_degree_le (alpha beta k : R) (x : Fin 5 → R) (v : Index → R) :
    (gradient (Polynomial.C alpha) (Polynomial.C beta) (valueCurve k x v) 0).natDegree ≤ 12 := by
  have h := gradientVariation_degree_le alpha beta k x v (Sum.inl 0)
  change (gradient (Polynomial.C alpha) (Polynomial.C beta) (valueCurve k x v) 0 *
    Polynomial.X ^ 2).natDegree ≤ 12 at h
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have hz := Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt h (show 12 < n + 2 by omega))
  simpa only [Polynomial.coeff_mul_X_pow] using hz

theorem exists_polynomial_normal [CharZero R]
    (alpha beta k : R) (x : Fin 5 → R) (v : Index → R)
    (hx₁ : x 1 = 0) (hx₀ : x 0 ≠ 0)
    (hj : IsUnit (Matrix.det (fun i j : Index =>
      coeffEval v (MvPolynomial.pderiv j (equations alpha beta k x i))))) :
    ∃ psi : Fin 5 → Polynomial R,
      polynomialPairing
        (gradient (Polynomial.C alpha) (Polynomial.C beta) (valueCurve k x v)) psi = 1 ∧
      ∀ i, (psi i).coeff 0 = if i = 0 then (6 * x 0 ^ 5)⁻¹ else 0 := by
  let G := gradient (Polynomial.C alpha) (Polynomial.C beta) (valueCurve k x v)
  let b := constantNormal x
  have hc : (6 : R) * x 0 ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hx₀)
  have hconstant : (polynomialPairing G b).coeff 0 = 1 := by
    rw [show b = Pi.single (0 : Fin 5) (Polynomial.C ((6 * x 0 ^ 5)⁻¹)) from rfl, pairing_single,
      Polynomial.coeff_mul_C]
    rw [gradient_zero_constant alpha beta k x v hx₁, mul_inv_cancel₀ hc]
  have hbaseBound : (polynomialPairing G b).natDegree ≤ 12 := by
    rw [show b = Pi.single (0 : Fin 5) (Polynomial.C ((6 * x 0 ^ 5)⁻¹)) from rfl, pairing_single]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (gradient_zero_degree_le alpha beta k x v)
  have hvariationBound (j : Index) :
      (polynomialPairing G (coordinateVariation j)).natDegree ≤ 12 := by
    rw [coordinateVariation_pairing]
    exact gradientVariation_degree_le alpha beta k x v j
  have hmatrix : positiveCoefficientMatrix equationDegree
      (fun j => polynomialPairing G (coordinateVariation j)) =
      fun i j : Index => coeffEval v (MvPolynomial.pderiv j (equations alpha beta k x i)) := by
    ext i j
    rw [positiveCoefficientMatrix, coordinateVariation_pairing]
    exact (equations_pderiv_eval alpha beta k x v i j).symm
  have hinvertible : IsUnit (positiveCoefficientMatrix equationDegree
      (fun j => polynomialPairing G (coordinateVariation j))).det := by
    rwa [hmatrix]
  obtain ⟨u, hu⟩ := polynomial_normal_from_coefficients G b coordinateVariation
    equationDegree 12 (fun n hn h12 => equationDegree_covers (n := n) hn h12) hconstant
    (coordinateVariation_pairing_constant G) hbaseBound hvariationBound hinvertible
  let psi : Fin 5 → Polynomial R :=
    fun i => b i + ∑ j, Polynomial.C (u j) * coordinateVariation j i
  refine ⟨psi, hu, ?_⟩
  intro i
  simp only [psi, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, coordinateVariation_constant, mul_zero,
    Finset.sum_const_zero, add_zero]
  by_cases hi : i = 0 <;> simp [b, constantNormal, hi]

end ConicNormal

section CoefficientFieldAndFamily

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero
attribute [local instance] endpoint_adjoinRoot_isDomain endpoint_charZero

abbrev FermatBaseField := FractionRing FermatCurveBase
abbrev FermatEndpointField := FractionRing (EndpointRing FermatBaseField)

noncomputable instance fermatBaseField_field : Field FermatBaseField := inferInstance
instance fermatBaseField_charZero : CharZero FermatBaseField := inferInstance
noncomputable instance fermatEndpointField_field : Field FermatEndpointField := inferInstance
instance fermatEndpointField_charZero : CharZero FermatEndpointField := inferInstance

def endpointGenericMap : FermatEndpointRing →+* FermatEndpointField :=
  endpointFieldMap (algebraMap FermatCurveBase FermatBaseField)

theorem endpointGenericMap_injective : Function.Injective endpointGenericMap :=
  endpointFieldMap_injective _ (IsFractionRing.injective FermatCurveBase FermatBaseField)

noncomputable instance endpointGenericAlgebra :
    Algebra FermatEndpointRing FermatEndpointField := endpointGenericMap.toAlgebra

abbrev ConicGenericAlgebra {c : Coupling} (p : ConicSeed c) :=
  SquareGenericAlgebra FermatEndpointField (fermatEquations p)

theorem conicCoefficientFactor_exists {c : Coupling} (p : ConicSeed c) :
    ∃ I : Ideal (ConicGenericAlgebra p), I.IsMaximal ∧
      Module.Finite FermatEndpointField ((ConicGenericAlgebra p) ⧸ I) := by
  let : Nontrivial (SquareEtaleRing (fermatEquations p)) := fermat_incidence_nontrivial p
  let : Algebra.Etale FermatEndpointRing (SquareEtaleRing (fermatEquations p)) :=
    square_system_jacobian_etale (fermatEquations p)
  have hinj : Function.Injective (algebraMap FermatEndpointRing FermatEndpointField) :=
    endpointGenericMap_injective
  obtain ⟨I, hI, hfin, _⟩ := genericEtale_exists_fieldFactor
    FermatEndpointRing FermatEndpointField (SquareEtaleRing (fermatEquations p)) hinj
  exact ⟨I, hI, hfin⟩

def conicCoefficientFactor {c : Coupling} (p : ConicSeed c) : Ideal (ConicGenericAlgebra p) :=
  Classical.choose (α := Ideal (ConicGenericAlgebra p)) (conicCoefficientFactor_exists p)

instance conicCoefficientFactor_maximal {c : Coupling} (p : ConicSeed c) :
    (conicCoefficientFactor p).IsMaximal :=
  (Classical.choose_spec (conicCoefficientFactor_exists p)).1

abbrev ConicCoefficientField {c : Coupling} (p : ConicSeed c) :=
  (ConicGenericAlgebra p) ⧸ conicCoefficientFactor p

noncomputable instance conicCoefficientField_field {c : Coupling} (p : ConicSeed c) :
    Field (ConicCoefficientField p) := Ideal.Quotient.field _

instance conicCoefficientField_finite {c : Coupling} (p : ConicSeed c) :
    Module.Finite FermatEndpointField (ConicCoefficientField p) :=
  (Classical.choose_spec (conicCoefficientFactor_exists p)).2

instance conicCoefficientField_charZero {c : Coupling} (p : ConicSeed c) :
    CharZero (ConicCoefficientField p) :=
  charZero_of_injective_ringHom (f := algebraMap FermatEndpointField (ConicCoefficientField p))
    (algebraMap FermatEndpointField (ConicCoefficientField p)).injective

noncomputable instance conicCoefficientField_baseAlgebra {c : Coupling} (p : ConicSeed c) :
    Algebra FermatBaseField (ConicCoefficientField p) := inferInstance

/-- Stated directly so typeclass search does not rediscover it through the tower. -/
instance conicCoefficientField_baseSMul {c : Coupling} (p : ConicSeed c) :
    SMul FermatBaseField (ConicCoefficientField p) := Algebra.toSMul

instance conicCoefficientField_baseTower {c : Coupling} (p : ConicSeed c) :
    IsScalarTower FermatBaseField FermatEndpointField (ConicCoefficientField p) := inferInstance

def conicCoefficients {c : Coupling} (p : ConicSeed c) : Index → ConicCoefficientField p :=
  squareGenericCoordinates (fermatEquations p) (conicCoefficientFactor p)

theorem conicCoefficients_equations {c : Coupling} (p : ConicSeed c) (i : Index) :
    MvPolynomial.aeval (conicCoefficients p) (fermatEquations p i) = 0 :=
  squareGeneric_solution (fermatEquations p) (conicCoefficientFactor p) i

theorem conicCoefficients_jacobian {c : Coupling} (p : ConicSeed c) :
    IsUnit (Matrix.det (fun i j => MvPolynomial.aeval (conicCoefficients p)
      (MvPolynomial.pderiv i (fermatEquations p j)))) :=
  squareGeneric_jacobian (fermatEquations p) (conicCoefficientFactor p)

theorem fermatEndpointField_trdeg :
    Algebra.trdeg FermatBaseField FermatEndpointField = 3 := by
  apply monic_hypersurface_field_trdeg (endpointPolynomial (R := FermatBaseField))
    endpointPolynomial_monic
  change (Polynomial.X ^ 6 + Polynomial.C
    (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 3 -
      3 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) FermatBaseField)).degree ≠ 0
  rw [Polynomial.degree_X_pow_add_C (by decide)]
  norm_num

instance fermatEndpointField_essFiniteType :
    Algebra.EssFiniteType FermatBaseField FermatEndpointField :=
  monic_hypersurface_field_essFiniteType (endpointPolynomial (R := FermatBaseField))

theorem conic_function_field_trdeg {c : Coupling} (p : ConicSeed c) :
    Algebra.trdeg FermatBaseField (FractionRing (Polynomial (ConicCoefficientField p))) = 4 := by
  rw [polynomial_fractionRing_trdeg FermatBaseField FermatEndpointField,
    fermatEndpointField_trdeg]
  norm_num

instance conic_function_field_essFiniteType {c : Coupling} (p : ConicSeed c) :
    Algebra.EssFiniteType FermatBaseField (FractionRing (Polynomial (ConicCoefficientField p))) :=
  polynomial_fractionRing_essFiniteType FermatBaseField FermatEndpointField
    (ConicCoefficientField p)

def conicSourceMap {c : Coupling} (p : ConicSeed c) :
    FermatEndpointRing →+* ConicCoefficientField p :=
  algebraMap FermatEndpointRing (ConicCoefficientField p)

theorem conicSourceMap_injective {c : Coupling} (p : ConicSeed c) :
    Function.Injective (conicSourceMap p) := by
  intro a b h
  apply endpointGenericMap_injective
  apply (algebraMap FermatEndpointField (ConicCoefficientField p)).injective
  change algebraMap FermatEndpointField (ConicCoefficientField p)
      (algebraMap FermatEndpointRing FermatEndpointField a) =
    algebraMap FermatEndpointField (ConicCoefficientField p)
      (algebraMap FermatEndpointRing FermatEndpointField b)
  simpa only [conicSourceMap,
    IsScalarTower.algebraMap_apply FermatEndpointRing FermatEndpointField
      (ConicCoefficientField p)] using h

def conicEndpoint {c : Coupling} (p : ConicSeed c) : Fin 5 → ConicCoefficientField p :=
  fun i => conicSourceMap p (fermatEndpoint i)

def conicAlpha {c : Coupling} (p : ConicSeed c) : ConicCoefficientField p :=
  conicSourceMap p fermatAlpha

def conicSecond {c : Coupling} (p : ConicSeed c) : ConicCoefficientField p :=
  conicSourceMap p (fermatSecond c)

def conicK {c : Coupling} (p : ConicSeed c) : ConicCoefficientField p :=
  conicSourceMap p (fermatK p)

def conicCurve {c : Coupling} (p : ConicSeed c) :
    Fin 5 → Polynomial (ConicCoefficientField p) :=
  valueCurve (conicK p) (conicEndpoint p) (conicCoefficients p)

@[simp] theorem conicCurve_constant {c : Coupling} (p : ConicSeed c) (i : Fin 5) :
    (conicCurve p i).coeff 0 = conicEndpoint p i :=
  valueCurve_constant (conicK p) (conicEndpoint p) (conicCoefficients p) i

theorem conicSourceMap_base {c : Coupling} (p : ConicSeed c) (r : FermatCurveBase) :
    conicSourceMap p (algebraMap FermatCurveBase FermatEndpointRing r) =
      algebraMap FermatBaseField (ConicCoefficientField p)
        (algebraMap FermatCurveBase FermatBaseField r) := by
  change algebraMap FermatEndpointRing (ConicCoefficientField p) _ = _
  rw [IsScalarTower.algebraMap_apply FermatEndpointRing FermatEndpointField
    (ConicCoefficientField p)]
  change algebraMap FermatEndpointField (ConicCoefficientField p)
    (algebraMap (EndpointRing FermatBaseField) FermatEndpointField
      (endpointMap (algebraMap FermatCurveBase FermatBaseField)
        (algebraMap FermatCurveBase FermatEndpointRing r))) = _
  rw [endpointMap_coefficient]
  rw [← IsScalarTower.algebraMap_apply FermatBaseField
    (EndpointRing FermatBaseField) FermatEndpointField]
  rfl

theorem conicSourceMap_root {c : Coupling} (p : ConicSeed c) :
    conicEndpoint p 0 = algebraMap FermatEndpointField (ConicCoefficientField p)
      (algebraMap (EndpointRing FermatBaseField) FermatEndpointField endpointRoot) := by
  change algebraMap FermatEndpointRing (ConicCoefficientField p) endpointRoot = _
  rw [IsScalarTower.algebraMap_apply FermatEndpointRing FermatEndpointField
    (ConicCoefficientField p)]
  change algebraMap FermatEndpointField (ConicCoefficientField p)
    (algebraMap (EndpointRing FermatBaseField) FermatEndpointField
      (endpointMap (algebraMap FermatCurveBase FermatBaseField) endpointRoot)) = _
  rw [endpointMap_root]

theorem conicSourceMap_parameter {c : Coupling} (p : ConicSeed c) (j : Fin 3) :
    conicSourceMap p (endpointParameter j) =
      algebraMap FermatEndpointField (ConicCoefficientField p)
        (algebraMap (EndpointRing FermatBaseField) FermatEndpointField (endpointParameter j)) := by
  change algebraMap FermatEndpointRing (ConicCoefficientField p) (endpointParameter j) = _
  rw [IsScalarTower.algebraMap_apply FermatEndpointRing FermatEndpointField
    (ConicCoefficientField p)]
  change algebraMap FermatEndpointField (ConicCoefficientField p)
    (algebraMap (EndpointRing FermatBaseField) FermatEndpointField
      (endpointMap (algebraMap FermatCurveBase FermatBaseField) (endpointParameter j))) = _
  rw [endpointMap_parameter]

@[simp] theorem conicEndpoint_one {c : Coupling} (p : ConicSeed c) : conicEndpoint p 1 = 0 := by
  simp [conicEndpoint, fermatEndpoint]

theorem conicCurve_middle {c : Coupling} (p : ConicSeed c) :
    conicCurve p 1 = C (conicK p) * Polynomial.X := by
  unfold conicCurve
  rw [valueCurve_explicit]
  simp [conicEndpoint_one]

theorem conicAlpha_base {c : Coupling} (p : ConicSeed c) :
    conicAlpha p = algebraMap FermatBaseField (ConicCoefficientField p)
      (algebraMap FermatCurveBase FermatBaseField baseAlpha) :=
  conicSourceMap_base p baseAlpha

theorem conicSecond_base {c : Coupling} (p : ConicSeed c) :
    conicSecond p = algebraMap FermatBaseField (ConicCoefficientField p)
      (algebraMap FermatCurveBase FermatBaseField (baseSecond c)) :=
  conicSourceMap_base p (baseSecond c)

theorem conicK_base {c : Coupling} (p : ConicSeed c) :
    conicK p = algebraMap FermatBaseField (ConicCoefficientField p)
      (algebraMap ℂ FermatBaseField p.k) := by
  unfold conicK fermatK
  rw [IsScalarTower.algebraMap_apply ℂ FermatCurveBase FermatEndpointRing,
    conicSourceMap_base, ← IsScalarTower.algebraMap_apply ℂ FermatCurveBase FermatBaseField]

theorem conicEndpoint_zero_ne {c : Coupling} (p : ConicSeed c) : conicEndpoint p 0 ≠ 0 := by
  change conicSourceMap p endpointRoot ≠ 0
  exact fun h => endpointRoot_ne_zero
    ((conicSourceMap_injective p) (h.trans (map_zero (conicSourceMap p)).symm))

theorem conicK_ne_zero {c : Coupling} (p : ConicSeed c) : conicK p ≠ 0 := by
  intro h
  have hbase : fermatK p = 0 :=
    conicSourceMap_injective p (h.trans (map_zero (conicSourceMap p)).symm)
  apply p.k_ne_zero
  exact (algebraMap ℂ FermatEndpointRing).injective
    (hbase.trans (map_zero (algebraMap ℂ FermatEndpointRing)).symm)

theorem conicCurve_equation {c : Coupling} (p : ConicSeed c) :
    H (C (conicAlpha p)) (C (conicSecond p)) (conicCurve p) = 0 := by
  let e := MvPolynomial.eval₂Hom (conicSourceMap p) (conicCoefficients p)
  let f := (systemPoly fermatAlpha (fermatSecond c) (fermatK p) fermatEndpoint).map e
  have hdeg : f.natDegree ≤ 12 :=
    (Polynomial.natDegree_map_le).trans
      (systemPoly_degree_le fermatAlpha (fermatSecond c) (fermatK p) fermatEndpoint)
  have hpos (i : Index) : f.coeff (equationDegree i) = 0 := by
    rw [Polynomial.coeff_map]
    exact conicCoefficients_equations p i
  have hc : f.coeff 0 = 0 := by
    rw [Polynomial.coeff_map, systemPoly_constant, fermat_endpoint_equation]
    simp
  have hf := eq_constant_of_positive_coefficients f hdeg hpos
  rw [hc, Polynomial.C_0] at hf
  change (systemPoly fermatAlpha (fermatSecond c) (fermatK p) fermatEndpoint).map e = 0 at hf
  rw [systemPoly_eval₂] at hf
  exact hf

theorem conicCurve_jacobian {c : Coupling} (p : ConicSeed c) :
    IsUnit (Matrix.det (fun i j : Index => coeffEval (conicCoefficients p)
      (MvPolynomial.pderiv j (equations (conicAlpha p) (conicSecond p)
        (conicK p) (conicEndpoint p) i)))) := by
  let J : Matrix Index Index (ConicCoefficientField p) :=
    fun i j => MvPolynomial.aeval (conicCoefficients p)
      (MvPolynomial.pderiv i (fermatEquations p j))
  have hmat : (fun i j : Index => coeffEval (conicCoefficients p)
      (MvPolynomial.pderiv j (equations (conicAlpha p) (conicSecond p)
        (conicK p) (conicEndpoint p) i))) = J.transpose := by
    funext i j
    rw [equations_pderiv_eval]
    exact (equations_pderiv_eval₂ (conicSourceMap p) fermatAlpha (fermatSecond c)
      (fermatK p) fermatEndpoint (conicCoefficients p) i j).symm
  rw [hmat, Matrix.det_transpose]
  exact conicCoefficients_jacobian p

theorem conicCurve_exists_normal {c : Coupling} (p : ConicSeed c) :
    ∃ psi : Fin 5 → Polynomial (ConicCoefficientField p),
      polynomialPairing
        (gradient (C (conicAlpha p)) (C (conicSecond p)) (conicCurve p)) psi = 1 ∧
      ∀ i, (psi i).coeff 0 = if i = 0 then (6 * conicEndpoint p 0 ^ 5)⁻¹ else 0 :=
  exists_polynomial_normal (conicAlpha p) (conicSecond p) (conicK p)
    (conicEndpoint p) (conicCoefficients p) (conicEndpoint_one p)
    (conicEndpoint_zero_ne p) (conicCurve_jacobian p)

end CoefficientFieldAndFamily

end FermatCover.Conic
end
