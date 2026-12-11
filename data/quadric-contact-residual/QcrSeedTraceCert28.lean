import Proposal.QcrSeedTraceTheorem
import Proposal.QcrSeedRegularPair

set_option autoImplicit false

noncomputable section

namespace QcrSeedTraceCert28

open QcrMonomials QcrPfaffianSeed QcrPfaffianFamily QcrCurveIncidence QcrEtaleCharts
open QcrHodgeFrame QcrTraceForm QcrTraceFormInstance QcrSeedBindingConcrete
open QcrSeedSpecialization QcrSeedTraceBinding QcrSeedTraceFinal QcrSeedTraceComplete
open QcrSeedTraceSealed QcrSeedTraceTheorem HodgeComputer.CechDeRham
open scoped BigOperators TensorProduct Matrix

/-- The integral spread already constructed from the actual Griffiths cocycle. -/
def concreteSpreadModel : ConcreteSpreadModel := QcrSeedTraceTheorem.concreteSpreadModel

/-- Chain rule for the finite list of parameters and spatial coordinates. -/
theorem derivation_aeval {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype σ] (D : Derivation R A A) (z : σ → A) (P : MvPolynomial σ R) :
    D (MvPolynomial.aeval z P) =
      ∑ j, MvPolynomial.aeval z (MvPolynomial.pderiv j P) * D (z j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, MvPolynomial.aeval_X,
      hp, MvPolynomial.pderiv_X, Pi.single_apply,
      map_add, apply_ite, map_one, map_zero, add_mul, Finset.sum_add_distrib]
    simp only [mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl

abbrev SeedVariable := Fin 6 ⊕ Fin 42

def integralInput : SeedVariable → IntegralRationalCurve :=
  Sum.elim integralSpatialCoordinate
    (fun j ↦ algebraMap SeedLocalRing IntegralRationalCurve (localParameters j))

def seedInput (j : SeedVariable) : SeedGenericCurve := integralToSeed (integralInput j)

def seedInputTangent (i : Fin 3) (j : SeedVariable) : SeedGenericCurve :=
  integralToSeed (integralCurveDerivation i (integralInput j))

def seedConstant : SeedField →+* SeedGenericCurve :=
  (algebraMap (Polynomial SeedField) SeedGenericCurve).comp Polynomial.C

theorem integralToSeed_local (c : SeedLocalRing) :
    integralToSeed (algebraMap SeedLocalRing IntegralRationalCurve c) =
      seedConstant (seedLocalEval c) := by
  have he : integralToSeed (algebraMap SeedLocalRing IntegralRationalCurve c) =
      algebraMap SeedRationalRing SeedGenericCurve (algebraMap SeedLocalRing SeedRationalRing c) :=
    seedRationalCurveToSeedGeneric.commutes (algebraMap SeedLocalRing SeedRationalRing c)
  rw [he]
  change algebraMap SeedFunctionField SeedGenericCurve
    (seedRationalToSeed (algebraMap (Polynomial SeedLocalRing) SeedRationalRing (Polynomial.C c))) = _
  rw [seedRationalToSeed_algebraMap]
  change algebraMap SeedFunctionField SeedGenericCurve
    (algebraMap (Polynomial SeedField) SeedFunctionField
      (Polynomial.map seedLocalEval (Polynomial.C c))) = _
  rw [Polynomial.map_C]
  exact (IsScalarTower.algebraMap_apply (Polynomial SeedField) SeedFunctionField
    SeedGenericCurve (Polynomial.C (seedLocalEval c))).symm

theorem seedInput_parameter (j : Fin 42) :
    seedInput (.inr j) = seedConstant (tinySeedZ j : SeedField) := by
  rw [seedInput, integralInput, Sum.elim_inr, integralToSeed_local]
  exact congrArg seedConstant (localParameters_specialize j)

theorem seedInput_spatial (j : Fin 6) :
    seedInput (.inl j) = seedRationalPolynomialMap (MvPolynomial.X j) := by
  change integralToSeed (integralCurveMap (localCurveMap (MvPolynomial.X j))) = _
  rw [integralToSeed_polynomial, MvPolynomial.map_X]

theorem integralInput_derivative_parameter (i : Fin 2) (j : Fin 42) :
    integralCurveDerivation (Fin.castAdd 1 i) (integralInput (.inr j)) =
      algebraMap SeedLocalRing IntegralRationalCurve
        (seedLocalCoordinateDerivation i (localParameters j)) := by
  change integralCurveDerivation (Fin.castAdd 1 i)
    (algebraMap SeedLocalRing IntegralRationalCurve (localParameters j)) = _
  rw [IsScalarTower.algebraMap_apply SeedLocalRing (Polynomial SeedLocalRing) IntegralRationalCurve]
  fin_cases i
  all_goals
    change etaleExtendDerivation (Polynomial SeedLocalRing) IntegralRationalCurve
      (localPolynomialCoordinateDerivation _) (algebraMap (Polynomial SeedLocalRing)
        IntegralRationalCurve (Polynomial.C (localParameters j))) = _
    rw [etaleExtendDerivation_algebraMap, localPolynomialCoordinateDerivation_C]
    exact (IsScalarTower.algebraMap_apply SeedLocalRing (Polynomial SeedLocalRing)
      IntegralRationalCurve _).symm

theorem seedInputTangent_parameter_zero (j : Fin 42) :
    seedInputTangent 0 (.inr j) = seedConstant (QcrSeedTrace.v1 j) := by
  change integralToSeed (integralCurveDerivation (Fin.castAdd 1 (0 : Fin 2))
    (integralInput (.inr j))) = _
  rw [integralInput_derivative_parameter, integralToSeed_local,
    seedLocalCoordinateDerivation_seed_zero]

theorem seedInputTangent_parameter_one (j : Fin 42) :
    seedInputTangent 1 (.inr j) = seedConstant (QcrSeedTrace.v2 j) := by
  change integralToSeed (integralCurveDerivation (Fin.castAdd 1 (1 : Fin 2))
    (integralInput (.inr j))) = _
  rw [integralInput_derivative_parameter, integralToSeed_local,
    seedLocalCoordinateDerivation_seed_one]

theorem seedInputTangent_parameter_two (j : Fin 42) : seedInputTangent 2 (.inr j) = 0 := by
  change integralToSeed (integralCurveDerivation 2
    (algebraMap SeedLocalRing IntegralRationalCurve (localParameters j))) = _
  rw [IsScalarTower.algebraMap_apply SeedLocalRing (Polynomial SeedLocalRing) IntegralRationalCurve]
  simp [integralCurveDerivation, etaleExtendDerivation_algebraMap]

/-- Evaluation in the seed of a polynomial in both spatial and family coordinates. -/
def seedPolynomialEval : MvPolynomial SeedVariable ℤ →+* SeedGenericCurve :=
  MvPolynomial.eval₂Hom (Int.castRingHom SeedGenericCurve) seedInput

theorem integralToSeed_eval (P : MvPolynomial SeedVariable ℤ) :
    integralToSeed (MvPolynomial.aeval integralInput P) = seedPolynomialEval P := by
  have h : integralToSeed.comp (MvPolynomial.aeval integralInput).toRingHom =
      seedPolynomialEval := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro j
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_X]
    simp [seedPolynomialEval, seedInput]
  exact congrArg (fun f : MvPolynomial SeedVariable ℤ →+* SeedGenericCurve ↦ f P) h

/-- The tangent coordinates satisfy the derivatives of every universal relation. -/
theorem seedInputTangent_relation (i : Fin 3) (P : MvPolynomial SeedVariable ℤ)
    (hP : MvPolynomial.aeval integralInput P = 0) :
    (∑ j : Fin 6, seedPolynomialEval (MvPolynomial.pderiv (.inl j) P) *
      seedInputTangent i (.inl j)) +
    (∑ j : Fin 42, seedPolynomialEval (MvPolynomial.pderiv (.inr j) P) *
      seedInputTangent i (.inr j)) = 0 := by
  have h := congrArg integralToSeed (derivation_aeval (integralCurveDerivation i) integralInput P)
  rw [hP, map_zero, map_zero] at h
  simpa only [map_sum, map_add, map_mul, integralToSeed_eval, Fintype.sum_sum_type,
    seedInputTangent] using h.symm

def universalCurveEquation (j : Fin 6) : MvPolynomial SeedVariable ℤ :=
  (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42)).symm
    (curveGenerators (familyB (MvPolynomial.X : Fin 42 → SeedBase))
      (familyQ (MvPolynomial.X : Fin 42 → SeedBase)) j)

theorem integralInput_evaluate (P : MvPolynomial SeedVariable ℤ) :
    MvPolynomial.aeval integralInput P =
      integralCurveMap (localCurveMap (MvPolynomial.map (algebraMap SeedBase SeedLocalRing)
        (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42) P))) := by
  have h : (MvPolynomial.aeval integralInput).toRingHom =
      (integralCurveMap.comp localCurveMap.toRingHom).comp
        ((MvPolynomial.map (algebraMap SeedBase SeedLocalRing)).comp
          (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42)).toRingHom) := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
      RingHom.comp_apply]
    cases j with
    | inl j =>
      change integralInput (.inl j) = integralCurveMap (localCurveMap
        (MvPolynomial.map (algebraMap SeedBase SeedLocalRing)
          (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42) (MvPolynomial.X (.inl j)))))
      rw [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.map_X]
      rfl
    | inr j =>
      change integralInput (.inr j) = integralCurveMap (localCurveMap
        (MvPolynomial.map (algebraMap SeedBase SeedLocalRing)
          (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42) (MvPolynomial.X (.inr j)))))
      rw [MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C]
      change algebraMap SeedLocalRing IntegralRationalCurve (localParameters j) =
        integralAffineMap (algebraMap SeedLocalRing LocalCurveAffine0 (localParameters j))
      rw [IsScalarTower.algebraMap_apply SeedLocalRing (Polynomial SeedLocalRing)
        LocalCurveAffine0, integralAffineMap.commutes]
      exact IsScalarTower.algebraMap_apply SeedLocalRing (Polynomial SeedLocalRing)
        IntegralRationalCurve _
  exact congrArg (fun f : MvPolynomial SeedVariable ℤ →+* IntegralRationalCurve ↦ f P) h

theorem universalCurveEquation_zero (j : Fin 6) :
    MvPolynomial.aeval integralInput (universalCurveEquation j) = 0 := by
  rw [integralInput_evaluate, universalCurveEquation, AlgEquiv.apply_symm_apply,
    map_curveGenerators, map_familyB, map_familyQ]
  have h : localCurveMap (curveGenerators localB localQ j) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [curveIdeal_eq_span_generators]
    exact Ideal.subset_span (Set.mem_range_self j)
  change integralCurveMap (localCurveMap (curveGenerators localB localQ j)) = 0
  rw [h, map_zero]

theorem seedInputTangent_curveEquation (i : Fin 3) (k : Fin 6) :
    (∑ j : Fin 6, seedPolynomialEval (MvPolynomial.pderiv (.inl j)
      (universalCurveEquation k)) * seedInputTangent i (.inl j)) +
    (∑ j : Fin 42, seedPolynomialEval (MvPolynomial.pderiv (.inr j)
      (universalCurveEquation k)) * seedInputTangent i (.inr j)) = 0 :=
  seedInputTangent_relation i _ (universalCurveEquation_zero k)

theorem seedInputTangent_ell0 (i : Fin 3) :
    seedInputTangent i (.inl 0) + seedInputTangent i (.inl 2) +
      seedInputTangent i (.inl 4) = if i = 2 then 1 else 0 := by
  have hE : integralSpatialCoordinate 0 + integralSpatialCoordinate 2 +
      integralSpatialCoordinate 4 = integralFreeCoordinate 2 := by
    simpa [localEll0, QcrSeedTrace.ell0, integralSpatialCoordinate, integralFreeCoordinate] using integralCurveMap_ell0
  have h := congrArg integralToSeed (congrArg (integralCurveDerivation i) hE)
  rw [integralCurveDerivation_free] at h
  simpa only [map_add, apply_ite, map_one, map_zero, seedInputTangent, integralInput,
    Sum.elim_inl, eq_comm] using h

theorem seedInputTangent_ell1 (i : Fin 3) :
    seedInputTangent i (.inl 1) + seedInputTangent i (.inl 3) +
      seedInputTangent i (.inl 5) = 0 := by
  have hE : integralSpatialCoordinate 1 + integralSpatialCoordinate 3 +
      integralSpatialCoordinate 5 = 1 := by
    simpa only [localEll1, QcrSeedTrace.ell1, map_add, integralSpatialCoordinate] using integralCurveMap_ell1
  have h := congrArg integralToSeed (congrArg (integralCurveDerivation i) hE)
  simpa only [map_add, Derivation.map_one_eq_zero, map_zero,
    seedInputTangent, integralInput, Sum.elim_inl] using h

def seedSpatialGradient (k j : Fin 6) : SeedGenericCurve :=
  seedPolynomialEval (MvPolynomial.pderiv (.inl j) (universalCurveEquation k))

def seedParameterContribution (i : Fin 3) (k : Fin 6) : SeedGenericCurve :=
  ∑ j : Fin 42, seedPolynomialEval (MvPolynomial.pderiv (.inr j)
    (universalCurveEquation k)) * seedInputTangent i (.inr j)

/-- The four independent coordinates after imposing the two projection hyperplanes. -/
def seedChartJacobian : Matrix (Fin 4) (Fin 4) SeedGenericCurve := fun k ↦
  ![seedSpatialGradient (Fin.natAdd 2 k) 2 - seedSpatialGradient (Fin.natAdd 2 k) 0,
    seedSpatialGradient (Fin.natAdd 2 k) 3 - seedSpatialGradient (Fin.natAdd 2 k) 1,
    seedSpatialGradient (Fin.natAdd 2 k) 4 - seedSpatialGradient (Fin.natAdd 2 k) 0,
    seedSpatialGradient (Fin.natAdd 2 k) 5 - seedSpatialGradient (Fin.natAdd 2 k) 1]

def seedChartTangent (i : Fin 3) : Fin 4 → SeedGenericCurve :=
  fun j ↦ seedInputTangent i (.inl (Fin.natAdd 2 j))

def seedChartRHS (i : Fin 3) (k : Fin 4) : SeedGenericCurve :=
  -seedParameterContribution i (Fin.natAdd 2 k) -
    seedSpatialGradient (Fin.natAdd 2 k) 0 * (if i = 2 then 1 else 0)

/-- A finite linear system for the actual specialized differential coordinates. -/
theorem seedChartJacobian_mulVec (i : Fin 3) :
    seedChartJacobian *ᵥ seedChartTangent i = seedChartRHS i := by
  ext k
  have he := seedInputTangent_curveEquation i (Fin.natAdd 2 k)
  change (∑ j : Fin 6, seedSpatialGradient (Fin.natAdd 2 k) j *
    seedInputTangent i (.inl j)) + seedParameterContribution i (Fin.natAdd 2 k) = 0 at he
  have h0 := seedInputTangent_ell0 i
  have h1 := seedInputTangent_ell1 i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at he
  change seedSpatialGradient (Fin.natAdd 2 k) 0 * seedInputTangent i (.inl 0) +
    (seedSpatialGradient (Fin.natAdd 2 k) 1 * seedInputTangent i (.inl 1) +
    (seedSpatialGradient (Fin.natAdd 2 k) 2 * seedInputTangent i (.inl 2) +
    (seedSpatialGradient (Fin.natAdd 2 k) 3 * seedInputTangent i (.inl 3) +
    (seedSpatialGradient (Fin.natAdd 2 k) 4 * seedInputTangent i (.inl 4) +
    (seedSpatialGradient (Fin.natAdd 2 k) 5 * seedInputTangent i (.inl 5) + 0))))) +
      seedParameterContribution i (Fin.natAdd 2 k) = 0 at he
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  change (seedSpatialGradient (Fin.natAdd 2 k) 2 - seedSpatialGradient (Fin.natAdd 2 k) 0) *
      seedInputTangent i (.inl 2) +
    ((seedSpatialGradient (Fin.natAdd 2 k) 3 - seedSpatialGradient (Fin.natAdd 2 k) 1) *
      seedInputTangent i (.inl 3) +
    ((seedSpatialGradient (Fin.natAdd 2 k) 4 - seedSpatialGradient (Fin.natAdd 2 k) 0) *
      seedInputTangent i (.inl 4) +
    ((seedSpatialGradient (Fin.natAdd 2 k) 5 - seedSpatialGradient (Fin.natAdd 2 k) 1) *
      seedInputTangent i (.inl 5) + 0))) = _
  change _ = -seedParameterContribution i (Fin.natAdd 2 k) -
    seedSpatialGradient (Fin.natAdd 2 k) 0 * (if i = 2 then 1 else 0)
  linear_combination he - seedSpatialGradient (Fin.natAdd 2 k) 0 * h0 -
    seedSpatialGradient (Fin.natAdd 2 k) 1 * h1

/-- Expansion of an interior product, with the signs retained as scalar coefficients. -/
theorem contraction_ιMulti {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (l : Module.Dual A M) (n : ℕ) (v : Fin (n + 1) → M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A M)) l
      (ExteriorAlgebra.ιMulti A (n + 1) v) =
    ∑ i : Fin (n + 1), ((-1 : A) ^ (i : ℕ) * l (v i)) •
      ExteriorAlgebra.ιMulti A n (fun j ↦ v (i.succAbove j)) := by
  induction n with
  | zero => simp [ExteriorAlgebra.ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι, Algebra.smul_def]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.zero_succAbove]
    rw [sub_eq_add_neg]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_mul, neg_smul,
      ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail, Function.comp_apply,
      Fin.succ_succAbove_zero]
    rw [mul_smul_comm]
    congr 3
    exact congrArg (ExteriorAlgebra.ιMulti A n)
      (funext fun j ↦ congrArg v (Fin.succ_succAbove_succ i j).symm)

theorem contractExteriorPower_ιMulti {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (l : Module.Dual A M) (n : ℕ)
    (v : Fin (n + 1) → M) :
    contractExteriorPower l n (exteriorPower.ιMulti A (n + 1) v) =
      ∑ i : Fin (n + 1), ((-1 : A) ^ (i : ℕ) * l (v i)) •
        exteriorPower.ιMulti A n (fun j ↦ v (i.succAbove j)) := by
  apply Subtype.ext
  simpa only [contractExteriorPower, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, exteriorPower.ιMulti_apply_coe] using
    contraction_ιMulti l n v

/-- Clearing the Jacobian denominator uses its adjugate, without a matrix inverse. -/
theorem seedChartTangent_clear (i : Fin 3) :
    seedChartJacobian.det • seedChartTangent i =
      seedChartJacobian.adjugate *ᵥ seedChartRHS i := by
  rw [← seedChartJacobian_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

theorem eulerCovector_basis {A : Type*} [CommRing A] (z : Fin 6 → A) (i : Fin 6) :
    (∑ k, z k • coordinateCovector A k) (Pi.basisFun A (Fin 6) i) = z i := by
  classical
  simp [LinearMap.sum_apply, coordinateCovector, Pi.basisFun_apply, Pi.single_apply]

/-- The Euler contraction as a finite sum of coordinate wedges. -/
theorem freeResidueTwo_expansion {A : Type*} [CommRing A] (z : Fin 6 → A) (i j : Fin 6) :
    freeResidueTwo z i j =
      ∑ k : Fin 6, ((-1 : A) ^ (k : ℕ) * z k) •
        ∑ l : Fin 5, ((-1 : A) ^ (l : ℕ) * (if i = k.succAbove l then 1 else 0)) •
          ∑ m : Fin 4, ((-1 : A) ^ (m : ℕ) *
            (if j = k.succAbove (l.succAbove m) then 1 else 0)) •
            exteriorPower.ιMulti A 3
              (fun q ↦ Pi.basisFun A (Fin 6) (k.succAbove (l.succAbove (m.succAbove q)))) := by
  classical
  have hz (k : Fin 6) : (∑ r, z r • coordinateCovector A r) (Pi.single k 1) = z k :=
    by simpa only [Pi.basisFun_apply] using eulerCovector_basis z k
  simp only [freeResidueTwo, freeResidueOne, freeEulerForm, freeCoordinateVolume,
    contractExteriorPower_ιMulti, map_sum, map_smul, hz,
    coordinateCovector_apply, Pi.basisFun_apply, Pi.single_apply]

/-- Evaluation of a coordinate wedge is the determinant of its three tangent columns. -/
theorem integralThreeFormEvaluation_coordinate_wedge (v : Fin 3 → Fin 6) :
    integralThreeFormEvaluation
      (exteriorPower.map 3 (coordinateDifferentialMap ℤ integralSpatialCoordinate)
        (exteriorPower.ιMulti IntegralRationalCurve 3
          (fun j ↦ Pi.basisFun IntegralRationalCurve (Fin 6) (v j)))) =
      Matrix.det (fun i j ↦ integralCurveDerivation i (integralSpatialCoordinate (v j))) := by
  rw [exteriorPower.map_apply_ιMulti]
  have he : (coordinateDifferentialMap ℤ integralSpatialCoordinate ∘
      (fun j ↦ Pi.basisFun IntegralRationalCurve (Fin 6) (v j))) =
      (fun j ↦ KaehlerDifferential.D ℤ IntegralRationalCurve (integralSpatialCoordinate (v j))) := by
    funext j
    exact Module.Basis.constr_basis _ _ _ _
  rw [he, integralThreeFormEvaluation_wedge]

/-- Finite arithmetic expression for contraction of the Euler form. -/
def eulerDeterminant {A : Type*} [CommRing A] (z : Fin 6 → A)
    (v : Fin 3 → Fin 6 → A) (i j : Fin 6) : A :=
  ∑ k : Fin 6, ((-1 : A) ^ (k : ℕ) * z k) *
    ∑ l : Fin 5, ((-1 : A) ^ (l : ℕ) * (if i = k.succAbove l then 1 else 0)) *
      ∑ m : Fin 4, ((-1 : A) ^ (m : ℕ) *
        (if j = k.succAbove (l.succAbove m) then 1 else 0)) *
        Matrix.det (fun r q ↦ v r (k.succAbove (l.succAbove (m.succAbove q))))

theorem eulerDeterminant_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (z : Fin 6 → A) (v : Fin 3 → Fin 6 → A) (i j : Fin 6) :
    f (eulerDeterminant z v i j) =
      eulerDeterminant (fun k ↦ f (z k)) (fun r k ↦ f (v r k)) i j := by
  simp only [eulerDeterminant, map_sum, map_mul, map_pow, map_neg, map_one,
    apply_ite, map_zero]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  exact f.map_det _

theorem integralEulerEvaluation_formula (i j : Fin 6) :
    integralThreeFormEvaluation (evaluatedEulerTwo ℤ integralSpatialCoordinate i j) =
      eulerDeterminant integralSpatialCoordinate
        (fun r k ↦ integralCurveDerivation r (integralSpatialCoordinate k)) i j := by
  rw [evaluatedEulerTwo, freeResidueTwo_expansion]
  simp only [map_sum, map_smul, integralThreeFormEvaluation_coordinate_wedge, smul_eq_mul]
  rfl

/-- A finite determinant expression for the specialized Euler form. -/
def seedEulerEvaluation (i j : Fin 6) : SeedGenericCurve :=
  eulerDeterminant (fun k ↦ seedInput (.inl k))
    (fun r k ↦ seedInputTangent r (.inl k)) i j

theorem seedEulerEvaluation_spec (i j : Fin 6) :
    integralToSeed (integralThreeFormEvaluation
      (evaluatedEulerTwo ℤ integralSpatialCoordinate i j)) = seedEulerEvaluation i j := by
  rw [integralEulerEvaluation_formula, eulerDeterminant_map]
  rfl

theorem eulerDeterminant_smul {A : Type*} [CommRing A] (c : A) (z : Fin 6 → A)
    (v : Fin 3 → Fin 6 → A) (i j : Fin 6) :
    eulerDeterminant z (fun r k ↦ c * v r k) i j = c ^ 3 * eulerDeterminant z v i j := by
  have hd (w : Fin 3 → Fin 6) :
      Matrix.det (fun r q ↦ c * v r (w q)) =
        c ^ 3 * Matrix.det (fun r q ↦ v r (w q)) := by
    have h := Matrix.det_smul (fun r q ↦ v r (w q) : Matrix (Fin 3) (Fin 3) A) c
    change Matrix.det (fun r q ↦ c * v r (w q)) =
      c ^ Fintype.card (Fin 3) * Matrix.det (fun r q ↦ v r (w q)) at h
    exact h
  simp only [eulerDeterminant, hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- The parameter velocities are fixed finite-field data. -/
def seedKnownDirection (i : Fin 3) (j : Fin 42) : SeedField :=
  if i = 0 then QcrSeedTrace.v1 j else if i = 1 then QcrSeedTrace.v2 j else 0

theorem seedInputTangent_parameter (i : Fin 3) (j : Fin 42) :
    seedInputTangent i (.inr j) = seedConstant (seedKnownDirection i j) := by
  fin_cases i <;> simp [seedKnownDirection, seedInputTangent_parameter_zero,
    seedInputTangent_parameter_one, seedInputTangent_parameter_two]

/-- Right hand side of the tangent system expressed only in seed polynomial data. -/
def seedKnownRHS (i : Fin 3) (k : Fin 4) : SeedGenericCurve :=
  -(∑ j : Fin 42, seedPolynomialEval (MvPolynomial.pderiv (.inr j)
      (universalCurveEquation (Fin.natAdd 2 k))) * seedConstant (seedKnownDirection i j)) -
    seedSpatialGradient (Fin.natAdd 2 k) 0 * (if i = 2 then 1 else 0)

theorem seedKnownRHS_eq (i : Fin 3) : seedKnownRHS i = seedChartRHS i := by
  funext k
  simp only [seedKnownRHS, seedChartRHS, seedParameterContribution, seedInputTangent_parameter]

def seedChartTangentNumerator (i : Fin 3) : Fin 4 → SeedGenericCurve :=
  seedChartJacobian.adjugate *ᵥ seedKnownRHS i

def seedTangentNumerator (i : Fin 3) : Fin 6 → SeedGenericCurve :=
  ![seedChartJacobian.det * (if i = 2 then 1 else 0) -
      seedChartTangentNumerator i 0 - seedChartTangentNumerator i 2,
    -seedChartTangentNumerator i 1 - seedChartTangentNumerator i 3,
    seedChartTangentNumerator i 0, seedChartTangentNumerator i 1,
    seedChartTangentNumerator i 2, seedChartTangentNumerator i 3]

/-- All six tangent coordinates have a common Jacobian denominator. -/
theorem seedTangentNumerator_spec (i : Fin 3) (j : Fin 6) :
    seedChartJacobian.det * seedInputTangent i (.inl j) = seedTangentNumerator i j := by
  have ht (k : Fin 4) : seedChartJacobian.det * seedInputTangent i (.inl (Fin.natAdd 2 k)) =
      seedChartTangentNumerator i k := by
    have h := congrFun (seedChartTangent_clear i) k
    change seedChartJacobian.det * seedInputTangent i (.inl (Fin.natAdd 2 k)) = _ at h
    simpa only [seedChartTangentNumerator, seedKnownRHS_eq] using h
  have h0 := seedInputTangent_ell0 i
  have h1 := seedInputTangent_ell1 i
  have ht0 := ht 0
  have ht1 := ht 1
  have ht2 := ht 2
  have ht3 := ht 3
  change seedChartJacobian.det * seedInputTangent i (.inl 2) = seedChartTangentNumerator i 0 at ht0
  change seedChartJacobian.det * seedInputTangent i (.inl 3) = seedChartTangentNumerator i 1 at ht1
  change seedChartJacobian.det * seedInputTangent i (.inl 4) = seedChartTangentNumerator i 2 at ht2
  change seedChartJacobian.det * seedInputTangent i (.inl 5) = seedChartTangentNumerator i 3 at ht3
  fin_cases j
  · change seedChartJacobian.det * seedInputTangent i (.inl 0) =
      seedChartJacobian.det * (if i = 2 then 1 else 0) -
      seedChartTangentNumerator i 0 - seedChartTangentNumerator i 2
    linear_combination seedChartJacobian.det * h0 - ht0 - ht2
  · change seedChartJacobian.det * seedInputTangent i (.inl 1) =
      -seedChartTangentNumerator i 1 - seedChartTangentNumerator i 3
    linear_combination seedChartJacobian.det * h1 - ht1 - ht3
  · exact ht0
  · exact ht1
  · exact ht2
  · exact ht3

def seedClearedEulerEvaluation (i j : Fin 6) : SeedGenericCurve :=
  eulerDeterminant (fun k ↦ seedInput (.inl k)) seedTangentNumerator i j

theorem seedEulerEvaluation_clear (i j : Fin 6) :
    seedChartJacobian.det ^ 3 * seedEulerEvaluation i j = seedClearedEulerEvaluation i j := by
  rw [seedEulerEvaluation, ← eulerDeterminant_smul]
  simp only [seedTangentNumerator_spec, seedClearedEulerEvaluation]

/-- A polynomial expression for the numerator after clearing the Jacobian denominator. -/
def seedClearedDifferentialNumerator (a : Fin 33) : SeedGenericCurve :=
  seedRationalPolynomialMap (orbitPoly SeedField (B6 a)) *
    ∑ i : Fin 6, ∑ j : Fin 6,
      (seedRationalPolynomialMap (QcrSeedTraceST.hyperplaneLift0 i) *
        seedRationalPolynomialMap (QcrSeedTraceST.hyperplaneLift1 j)) *
      seedClearedEulerEvaluation i j

/-- The denominator-clearing identity is attached to the actual Griffiths contraction. -/
theorem seedDifferentialNumerator_clear (a : Fin 33) :
    seedChartJacobian.det ^ 3 * seedDifferentialNumerator a =
      seedClearedDifferentialNumerator a := by
  simp only [seedDifferentialNumerator, seedClearedDifferentialNumerator,
    seedEulerEvaluation_spec, ← seedEulerEvaluation_clear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The mixed-variable evaluation is the ordinary specialized polynomial evaluation. -/
theorem seedPolynomialEval_flatten (P : MvPolynomial SeedVariable ℤ) :
    seedPolynomialEval P = seedRationalPolynomialMap
      (MvPolynomial.map seedBaseEval (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42) P)) := by
  rw [← integralToSeed_eval, integralInput_evaluate, integralToSeed_polynomial,
    MvPolynomial.map_map]
  have he : seedLocalEval.comp (algebraMap SeedBase SeedLocalRing) = seedBaseEval :=
    RingHom.ext seedLocalEval_algebraMap
  rw [he]

theorem universalCurveEquation_specialize (k : Fin 6) :
    MvPolynomial.map seedBaseEval (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42)
      (universalCurveEquation k)) = curveGenerators seedB6 seedQ6 k := by
  rw [universalCurveEquation, AlgEquiv.apply_symm_apply]
  have hb : (familyB (MvPolynomial.X : Fin 42 → SeedBase)).map
      (MvPolynomial.map seedBaseEval) = seedB6 := by
    rw [map_familyB]
    simp only [seedBaseEval, MvPolynomial.eval₂Hom_X']
    exact (map_familyB (Int.castRingHom SeedField) tinySeedZ).symm
  have hq : MvPolynomial.map seedBaseEval
      (familyQ (MvPolynomial.X : Fin 42 → SeedBase)) = seedQ6 := by
    rw [map_familyQ]
    simp only [seedBaseEval, MvPolynomial.eval₂Hom_X']
    exact (map_familyQ (Int.castRingHom SeedField) tinySeedZ).symm
  rw [map_curveGenerators, hb, hq]

/-- Entries of the tangent Jacobian are evaluations of explicit seed polynomials. -/
theorem seedSpatialGradient_eq (k j : Fin 6) :
    seedSpatialGradient k j = seedRationalPolynomialMap
      (MvPolynomial.pderiv j (curveGenerators seedB6 seedQ6 k)) := by
  rw [seedSpatialGradient, seedPolynomialEval_flatten, ← MvPolynomial.pderiv_sumAlgEquiv,
    ← MvPolynomial.pderiv_map, universalCurveEquation_specialize]

def seedJacobianPolynomialMatrix : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 6) SeedField) :=
  fun k ↦ ![
    MvPolynomial.pderiv 2 (curveGenerators seedB6 seedQ6 (Fin.natAdd 2 k)) -
      MvPolynomial.pderiv 0 (curveGenerators seedB6 seedQ6 (Fin.natAdd 2 k)),
    MvPolynomial.pderiv 3 (curveGenerators seedB6 seedQ6 (Fin.natAdd 2 k)) -
      MvPolynomial.pderiv 1 (curveGenerators seedB6 seedQ6 (Fin.natAdd 2 k)),
    MvPolynomial.pderiv 4 (curveGenerators seedB6 seedQ6 (Fin.natAdd 2 k)) -
      MvPolynomial.pderiv 0 (curveGenerators seedB6 seedQ6 (Fin.natAdd 2 k)),
    MvPolynomial.pderiv 5 (curveGenerators seedB6 seedQ6 (Fin.natAdd 2 k)) -
      MvPolynomial.pderiv 1 (curveGenerators seedB6 seedQ6 (Fin.natAdd 2 k))]

theorem seedChartJacobian_eq :
    seedChartJacobian = seedRationalPolynomialMap.mapMatrix seedJacobianPolynomialMatrix := by
  ext k j
  fin_cases j <;>
    simp [seedChartJacobian, seedJacobianPolynomialMatrix, RingHom.mapMatrix_apply,
      seedSpatialGradient_eq]

theorem seedChartJacobian_det_eq :
    seedChartJacobian.det = seedRationalPolynomialMap seedJacobianPolynomialMatrix.det := by
  rw [seedChartJacobian_eq, ← RingHom.map_det]

namespace Packed

/-- Arithmetic circuits are evaluated with carry-free natural-number digits. -/
inductive Circuit where
  | data : Dense → Circuit
  | add : Circuit → Circuit → Circuit
  | mul : Circuit → Circuit → Circuit
  | neg : Circuit → Circuit

noncomputable def naturalPoly : Dense → Polynomial ℕ
  | [] => 0
  | a :: p => Polynomial.C a + Polynomial.X * naturalPoly p

noncomputable def natural : Circuit → Polynomial ℕ × Polynomial ℕ
  | .data p => (naturalPoly p, 0)
  | .add a b => ((natural a).1 + (natural b).1, (natural a).2 + (natural b).2)
  | .mul a b => ((natural a).1 * (natural b).1 + (natural a).2 * (natural b).2,
      (natural a).1 * (natural b).2 + (natural a).2 * (natural b).1)
  | .neg a => ((natural a).2, (natural a).1)

def evalData (b : ℕ) : Dense → ℕ
  | [] => 0
  | a :: p => a + b * evalData b p

def eval (b : ℕ) : Circuit → ℕ × ℕ
  | .data p => (evalData b p, 0)
  | .add a c => ((eval b a).1 + (eval b c).1, (eval b a).2 + (eval b c).2)
  | .mul a c => ((eval b a).1 * (eval b c).1 + (eval b a).2 * (eval b c).2,
      (eval b a).1 * (eval b c).2 + (eval b a).2 * (eval b c).1)
  | .neg a => ((eval b a).2, (eval b a).1)

noncomputable def denote : Circuit → Polynomial SeedField
  | .data p => densePoly p
  | .add a b => denote a + denote b
  | .mul a b => denote a * denote b
  | .neg a => -denote a

theorem evalData_sound (b : ℕ) (p : Dense) : (naturalPoly p).eval b = evalData b p := by
  induction p <;> simp_all [naturalPoly, evalData]

theorem eval_sound (b : ℕ) (c : Circuit) :
    ((natural c).1.eval b, (natural c).2.eval b) = eval b c := by
  induction c <;> simp_all [Prod.ext_iff, natural, eval, evalData_sound]

theorem map_naturalPoly (p : Dense) :
    (naturalPoly p).map (Nat.castRingHom SeedField) = densePoly p := by
  induction p <;> simp_all [naturalPoly, densePoly]

theorem natural_sound (c : Circuit) :
    (natural c).1.map (Nat.castRingHom SeedField) -
      (natural c).2.map (Nat.castRingHom SeedField) = denote c := by
  induction c with
  | data p => simp [natural, denote, map_naturalPoly]
  | add a b ha hb =>
    simp only [natural, denote, Polynomial.map_add]
    rw [← ha, ← hb]
    ring
  | mul a b ha hb =>
    simp only [natural, denote, Polynomial.map_add, Polynomial.map_mul]
    rw [← ha, ← hb]
    ring
  | neg a ha =>
    simp only [natural, denote]
    rw [← ha]
    ring

theorem naturalPoly_degree (p : Dense) : (naturalPoly p).natDegree ≤ p.length := by
  induction p with
  | nil => simp [naturalPoly]
  | cons a p ih =>
    change (Polynomial.C a + Polynomial.X * naturalPoly p).natDegree ≤ p.length + 1
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · simpa [add_comm] using Polynomial.natDegree_mul_le_of_le
        (by simp : (Polynomial.X : Polynomial ℕ).natDegree ≤ 1) ih

def degree : Circuit → ℕ
  | .data p => p.length
  | .add a b => max (degree a) (degree b)
  | .mul a b => degree a + degree b
  | .neg a => degree a

theorem natural_degree (c : Circuit) :
    (natural c).1.natDegree ≤ degree c ∧ (natural c).2.natDegree ≤ degree c := by
  induction c with
  | data p => exact ⟨naturalPoly_degree p, by simp [natural, degree]⟩
  | add a b ha hb => exact ⟨Polynomial.natDegree_add_le_of_le ha.1 hb.1,
      Polynomial.natDegree_add_le_of_le ha.2 hb.2⟩
  | mul a b ha hb =>
    exact ⟨Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_mul_le_of_le ha.1 hb.1)
      (Polynomial.natDegree_mul_le_of_le ha.2 hb.2),
      Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_mul_le_of_le ha.1 hb.2)
      (Polynomial.natDegree_mul_le_of_le ha.2 hb.1)⟩
  | neg a ha => exact ⟨ha.2, ha.1⟩

def value (b : ℕ) (c : Circuit) : ℕ := (eval b c).1 + 108 * (eval b c).2

def check (c : Circuit) : Bool :=
  decide (value 1 c < 2 ^ 128) &&
    QcrSeedTraceCert.allZeroLand1 (QcrSeedTraceCert.limbMask 128 121 (degree c + 1))
      (value (2 ^ 128) c)

theorem check_sound (c : Circuit) (hc : check c = true) : denote c = 0 := by
  let p := (natural c).1 + Polynomial.C 108 * (natural c).2
  have he (b : ℕ) : p.eval b = value b c := by
    simpa only [p, value, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using
      congrArg (fun q : ℕ × ℕ ↦ q.1 + 108 * q.2) (eval_sound b c)
  have hd : p.natDegree < degree c + 1 := by
    apply Nat.lt_succ_of_le
    apply Polynomial.natDegree_add_le_of_degree_le (natural_degree c).1
    simpa only [zero_add] using Polynomial.natDegree_mul_le_of_le
      (by simp : (Polynomial.C 108 : Polynomial ℕ).natDegree ≤ 0) (natural_degree c).2
  have hp : p.map (Nat.castRingHom SeedField) = denote c := by
    simp only [p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    change (natural c).1.map (Nat.castRingHom SeedField) + Polynomial.C (108 : SeedField) *
      (natural c).2.map (Nat.castRingHom SeedField) = denote c
    have h108 : (108 : SeedField) = -1 := by decide +kernel
    rw [h108, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, natural_sound]
  have hh := hc
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hh
  rw [← hp]
  exact QcrSeedRegularPair.BinaryPacked.map_zero_of_check 128 121 (degree c + 1)
    (value (2 ^ 128) c) p (by decide) (by decide) (by decide) hd
    (he 1 ▸ hh.1) (he (2 ^ 128)).symm hh.2

def power (c : Circuit) : ℕ → Circuit
  | 0 => .data [1]
  | n + 1 => .mul c (power c n)

theorem power_sound (c : Circuit) (n : ℕ) : denote (power c n) = denote c ^ n := by
  induction n with
  | zero => simp [power, denote, densePoly_single]
  | succ n ih => simp only [power, denote, ih, pow_succ']

def ofExpr : QcrSeedTraceST.Expr → Circuit
  | .num n => .data [n]
  | .var j => .data (fiberCoordinates j)
  | .add a b => .add (ofExpr a) (ofExpr b)
  | .mul a b => .mul (ofExpr a) (ofExpr b)
  | .neg a => .neg (ofExpr a)
  | .pow a n => power (ofExpr a) n

theorem ofExpr_sound (e : QcrSeedTraceST.Expr) :
    denote (ofExpr e) = fiberPolyEval109 (QcrSeedTraceST.Expr.denote e) := by
  induction e with
  | num n => simp [ofExpr, QcrSeedTraceST.Expr.denote, denote, densePoly_single, fiberPolyEval109]
  | var j => simp [ofExpr, QcrSeedTraceST.Expr.denote, denote, fiberPolyEval109]
  | add a b ha hb => simp [ofExpr, QcrSeedTraceST.Expr.denote, denote, ha, hb]
  | mul a b ha hb => simp [ofExpr, QcrSeedTraceST.Expr.denote, denote, ha, hb]
  | neg a ha => simp [ofExpr, QcrSeedTraceST.Expr.denote, denote, ha]
  | pow a n ha => simp [ofExpr, QcrSeedTraceST.Expr.denote, power_sound, ha]

def sum (n : ℕ) (v : Fin n → Circuit) : Circuit :=
  (List.ofFn v).foldr Circuit.add (.data [])

theorem sum_sound (n : ℕ) (v : Fin n → Circuit) : denote (sum n v) = ∑ i, denote (v i) := by
  induction n with
  | zero => simp [sum, denote, densePoly]
  | succ n ih =>
    simp only [sum, List.ofFn_succ, List.foldr_cons, denote, Fin.sum_univ_succ]
    exact congrArg (denote (v 0) + ·) (ih (fun i ↦ v i.succ))

def det : (n : ℕ) → (Fin n → Fin n → Dense) → Circuit
  | 0, _ => .data [1]
  | n + 1, M => sum (n + 1) (fun j ↦ .mul
      (.mul (power (.neg (.data [1])) (j : ℕ)) (.data (M 0 j)))
      (det n (fun a b ↦ M a.succ (j.succAbove b))))

theorem det_sound (n : ℕ) (M : Fin n → Fin n → Dense) :
    denote (det n M) = (Matrix.of (fun i j ↦ densePoly (M i j))).det := by
  induction n with
  | zero => simp [det, denote, densePoly_single, Matrix.of]
  | succ n ih =>
    rw [det, sum_sound, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp only [denote, power_sound, densePoly_single, Nat.cast_one,
      Polynomial.C_1, ih, Matrix.of_apply]
    rfl

end Packed

/-- Compact coefficient arithmetic for the remaining polynomial certificates. -/
def densePower (p : Dense) : ℕ → Dense
  | 0 => [1]
  | n + 1 => denseMulFast 6 p (densePower p n)

theorem densePoly_power (p : Dense) (n : ℕ) :
    densePoly (densePower p n) = densePoly p ^ n := by
  induction n with
  | zero => simp [densePower, densePoly_single]
  | succ n ih => rw [densePower, densePoly_mulFast, ih, pow_succ']

def denseMulNonzero (p q : Dense) : Dense :=
  if denseCheckZero p || denseCheckZero q then [] else denseMulFast 6 p q

theorem densePoly_mulNonzero (p q : Dense) :
    densePoly (denseMulNonzero p q) = densePoly p * densePoly q := by
  unfold denseMulNonzero
  split_ifs with h
  · simp only [Bool.or_eq_true_eq_eq_true_or_eq_true] at h
    rcases h with hp | hq
    · rw [denseCheckZero_sound p hp, zero_mul]
      rfl
    · rw [denseCheckZero_sound q hq, mul_zero]
      rfl
  · exact densePoly_mulFast 6 p q

def fiberExpr : QcrSeedTraceST.Expr → Dense
  | .num n => [n]
  | .var j => fiberCoordinates j
  | .add a b => denseAdd (fiberExpr a) (fiberExpr b)
  | .mul a b => denseMulNonzero (fiberExpr a) (fiberExpr b)
  | .neg a => denseNeg (fiberExpr a)
  | .pow a n => densePower (fiberExpr a) n

theorem fiberExpr_sound (e : QcrSeedTraceST.Expr) :
    densePoly (fiberExpr e) = fiberPolyEval109 (QcrSeedTraceST.Expr.denote e) := by
  induction e with
  | num n => simp [fiberExpr, QcrSeedTraceST.Expr.denote, densePoly_single, fiberPolyEval109]
  | var j => simp [fiberExpr, QcrSeedTraceST.Expr.denote, fiberPolyEval109]
  | add a b ha hb => simp [fiberExpr, QcrSeedTraceST.Expr.denote, densePoly_add, ha, hb]
  | mul a b ha hb => simp [fiberExpr, QcrSeedTraceST.Expr.denote, densePoly_mulNonzero, ha, hb]
  | neg a ha => simp [fiberExpr, QcrSeedTraceST.Expr.denote, densePoly_neg, ha]
  | pow a n ha => simp [fiberExpr, QcrSeedTraceST.Expr.denote, densePoly_power, ha]

def signedCurveExpr (j : Fin 6) : QcrSeedTraceST.Expr :=
  if j = 1 ∨ j = 3 then -QcrSeedTraceST.curveExpr j else QcrSeedTraceST.curveExpr j

theorem signedCurveExpr_sound (j : Fin 6) :
    QcrSeedTraceST.Expr.denote (signedCurveExpr j) = curveGenerators seedB6 seedQ6 j := by
  have he (i : Fin 5) : pf5 seedB6 i =
      MvPolynomial.map (Int.castRingHom SeedField) (seedPf5 i) :=
    pf5_map (MvPolynomial.map (Int.castRingHom SeedField)) seedB i
  fin_cases j
  · change QcrSeedTraceST.Expr.denote (QcrSeedTraceST.curveExpr 0) = pf5 seedB6 0
    rw [QcrSeedTraceST.curveExpr_eq]
    exact (he 0).symm
  · change -QcrSeedTraceST.Expr.denote (QcrSeedTraceST.curveExpr 1) = pf5 seedB6 1
    rw [QcrSeedTraceST.curveExpr_eq]
    change -(-MvPolynomial.map (Int.castRingHom SeedField) (seedPf5 1)) = _
    rw [neg_neg, he]
  · change QcrSeedTraceST.Expr.denote (QcrSeedTraceST.curveExpr 2) = pf5 seedB6 2
    rw [QcrSeedTraceST.curveExpr_eq]
    exact (he 2).symm
  · change -QcrSeedTraceST.Expr.denote (QcrSeedTraceST.curveExpr 3) = pf5 seedB6 3
    rw [QcrSeedTraceST.curveExpr_eq]
    change -(-MvPolynomial.map (Int.castRingHom SeedField) (seedPf5 3)) = _
    rw [neg_neg, he]
  · change QcrSeedTraceST.Expr.denote (QcrSeedTraceST.curveExpr 4) = pf5 seedB6 4
    rw [QcrSeedTraceST.curveExpr_eq]
    exact (he 4).symm
  · change QcrSeedTraceST.Expr.denote (QcrSeedTraceST.curveExpr 5) = seedQ6
    exact QcrSeedTraceST.curveExpr_eq 5

def seedJacobianExpr (k : Fin 4) : Fin 4 → QcrSeedTraceST.Expr :=
  let F := signedCurveExpr (Fin.natAdd 2 k)
  ![QcrSeedTraceST.Expr.deriv 2 F - QcrSeedTraceST.Expr.deriv 0 F,
    QcrSeedTraceST.Expr.deriv 3 F - QcrSeedTraceST.Expr.deriv 1 F,
    QcrSeedTraceST.Expr.deriv 4 F - QcrSeedTraceST.Expr.deriv 0 F,
    QcrSeedTraceST.Expr.deriv 5 F - QcrSeedTraceST.Expr.deriv 1 F]

theorem seedJacobianExpr_sound (k j : Fin 4) :
    QcrSeedTraceST.Expr.denote (seedJacobianExpr k j) = seedJacobianPolynomialMatrix k j := by
  fin_cases j <;>
    simp only [seedJacobianExpr, seedJacobianPolynomialMatrix, Matrix.cons_val_zero',
      Matrix.cons_val_succ', QcrSeedTraceST.Expr.denote_sub,
      QcrSeedTraceST.Expr.denote_deriv, signedCurveExpr_sound]

def denseSum (n : ℕ) (v : Fin n → Dense) : Dense :=
  (List.ofFn v).foldr denseAdd []

theorem densePoly_sum (n : ℕ) (v : Fin n → Dense) :
    densePoly (denseSum n v) = ∑ i, densePoly (v i) := by
  induction n with
  | zero => simp [denseSum, densePoly]
  | succ n ih =>
    simp only [denseSum, List.ofFn_succ, List.foldr_cons, densePoly_add, Fin.sum_univ_succ]
    exact congrArg (densePoly (v 0) + ·) (ih (fun i ↦ v i.succ))

def denseDet : (n : ℕ) → (Fin n → Fin n → Dense) → Dense
  | 0, _ => [1]
  | n + 1, M => denseSum (n + 1) (fun j ↦ denseMulFast 6
      (denseMulFast 6 (densePower (denseNeg [1]) (j : ℕ)) (M 0 j))
      (denseDet n (fun a b ↦ M a.succ (j.succAbove b))))

theorem densePoly_det (n : ℕ) (M : Fin n → Fin n → Dense) :
    densePoly (denseDet n M) = (Matrix.of (fun i j ↦ densePoly (M i j))).det := by
  induction n with
  | zero => simp [denseDet, densePoly_single, Matrix.of]
  | succ n ih =>
    rw [denseDet, densePoly_sum, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp only [densePoly_mulFast, densePoly_power, densePoly_neg, densePoly_single,
      Nat.cast_one, Polynomial.C_1, ih, Matrix.of_apply]
    rfl

noncomputable def fiberJacobianData : Fin 4 → Fin 4 → Dense :=
  ![![[90, 59, 90, 71, 4, 86, 88, 100, 8, 104, 89, 30, 50, 34, 3, 29, 94, 108, 91, 91,
      74, 66, 14, 6, 63, 35, 65, 54, 13, 25, 41, 102, 100, 19, 92, 107, 24, 76, 23, 43,
      83, 25, 38, 104, 3, 86, 18, 73, 17, 78, 62, 60, 39, 57, 97, 42, 35, 27, 59, 71,
      25, 60, 51, 92, 23, 38, 55, 103, 33, 73, 97, 78, 96, 50, 106, 0, 7, 83, 76, 12,
      88, 75, 44, 102, 32, 49, 60, 104, 67, 45, 99, 101, 60, 107, 86, 51, 27, 24, 94, 92,
      15, 101, 29, 10, 35, 51, 1, 4, 54, 44, 49, 41, 19, 60, 20, 26, 8, 71, 104, 83,
      91, 94, 84, 29, 57, 76, 21, 84, 70, 96, 19, 105, 69, 65, 99, 88, 91, 26, 83, 95,
      63, 21, 21, 5, 50, 46, 29, 50, 95, 30, 47, 61, 48, 68, 59, 44, 48, 92, 12, 7,
      11, 8, 29, 40, 42, 54, 96, 10, 95, 51, 100, 77, 36, 65, 1, 97, 90, 81, 42, 51,
      2, 1, 64, 44, 5, 36, 102, 29, 105, 92, 83, 61, 34, 67, 96, 76, 92, 77, 94, 23,
      73, 104, 11, 78, 40, 86, 39, 0, 34, 25, 41, 104, 92, 43, 63, 92, 97, 40, 84, 107,
      59, 5, 48, 3, 0, 17, 100, 24, 54, 26, 61, 93, 84, 14, 67, 36, 26, 49],
      [98, 90, 81, 47, 98, 103, 66, 56, 104, 63, 10, 21, 104, 90, 64, 43, 39, 48, 24, 100,
      61, 38, 89, 16, 85, 75, 92, 69, 15, 70, 31, 93, 23, 104, 69, 65, 31, 16, 34, 3,
      30, 24, 44, 17, 46, 23, 88, 97, 52, 88, 27, 29, 52, 73, 108, 104, 20, 74, 66, 81,
      17, 57, 8, 53, 89, 84, 84, 79, 7, 49, 17, 44, 31, 98, 64, 40, 99, 9, 106, 9,
      86, 20, 73, 43, 71, 72, 50, 60, 18, 24, 98, 0, 108, 76, 38, 3, 32, 60, 22, 103,
      77, 58, 90, 103, 94, 79, 107, 68, 33, 20, 27, 12, 54, 61, 81, 100, 74, 61, 80, 22,
      91, 73, 40, 51, 70, 2, 49, 71, 17, 94, 23, 93, 35, 101, 17, 38, 45, 28, 89, 30,
      54, 29, 95, 2, 81, 47, 7, 42, 79, 94, 3, 27, 21, 37, 29, 88, 63, 104, 44, 53,
      75, 41, 49, 92, 77, 20, 22, 73, 52, 43, 7, 59, 53, 67, 41, 93, 107, 77, 5, 15,
      72, 64, 49, 105, 36, 45, 48, 100, 92, 94, 54, 21, 22, 7, 66, 97, 92, 0, 25, 33,
      85, 106, 74, 77, 5, 7, 65, 63, 66, 60, 102, 7, 39, 13, 55, 43, 29, 27, 2, 32,
      79, 2, 58, 65, 88, 96, 64, 20, 6, 52, 108, 108, 52, 108, 105, 47, 90, 5],
      [80, 55, 16, 3, 10, 3, 76, 91, 29, 31, 59, 52, 49, 86, 84, 56, 43, 76, 43, 25,
      44, 39, 10, 46, 35, 9, 39, 73, 92, 94, 96, 76, 9, 68, 23, 92, 61, 64, 37, 48,
      38, 23, 0, 49, 4, 82, 86, 27, 64, 90, 84, 104, 14, 32, 36, 61, 26, 4, 17, 15,
      6, 105, 76, 85, 98, 31, 6, 54, 44, 27, 56, 35, 15, 83, 36, 3, 96, 40, 26, 20,
      62, 36, 69, 62, 17, 30, 90, 67, 108, 67, 75, 70, 41, 76, 58, 23, 68, 26, 98, 97,
      98, 98, 39, 1, 13, 71, 72, 78, 16, 103, 10, 75, 34, 15, 62, 16, 92, 7, 59, 4,
      3, 8, 35, 81, 64, 102, 85, 61, 38, 98, 59, 40, 60, 87, 72, 94, 89, 9, 25, 64,
      26, 64, 4, 20, 98, 3, 6, 81, 45, 96, 83, 67, 86, 45, 20, 7, 49, 80, 84, 55,
      16, 79, 87, 35, 35, 32, 97, 93, 32, 63, 21, 40, 33, 4, 44, 65, 49, 36, 69, 24,
      59, 34, 26, 62, 67, 73, 103, 104, 55, 71, 103, 106, 26, 108, 87, 19, 56, 74, 66, 39,
      81, 52, 43, 27, 51, 56, 102, 82, 20, 47, 8, 55, 25, 16, 107, 21, 42, 44, 65, 76,
      41, 57, 94, 7, 7, 12, 50, 27, 45, 88, 36, 22, 71, 84, 14, 55, 5, 45],
      [74, 24, 61, 46, 77, 74, 17, 67, 0, 90, 104, 24, 53, 108, 78, 70, 102, 84, 41, 37,
      92, 88, 61, 75, 3, 21, 93, 89, 8, 84, 102, 91, 69, 40, 18, 98, 34, 70, 29, 87,
      75, 33, 89, 51, 66, 85, 90, 44, 58, 81, 43, 32, 13, 47, 80, 74, 56, 81, 89, 39,
      90, 7, 59, 107, 35, 63, 0, 64, 58, 5, 10, 43, 85, 75, 12, 79, 40, 24, 21, 66,
      43, 63, 52, 26, 84, 15, 15, 39, 108, 90, 8, 39, 47, 37, 23, 77, 57, 92, 81, 86,
      21, 79, 38, 53, 64, 105, 43, 31, 84, 26, 50, 3, 55, 18, 13, 73, 99, 34, 35, 20,
      61, 78, 50, 39, 5, 29, 55, 85, 104, 41, 97, 93, 26, 1, 43, 76, 32, 85, 76, 36,
      3, 92, 99, 57, 100, 22, 81, 72, 55, 50, 107, 80, 32, 20, 44, 28, 92, 19, 94, 91,
      41, 101, 90, 73, 78, 35, 88, 69, 89, 93, 78, 89, 100, 53, 30, 12, 65, 46, 90, 85,
      33, 89, 100, 93, 27, 7, 22, 10, 73, 61, 16, 53, 40, 76, 13, 17, 103, 79, 70, 42,
      66, 64, 6, 68, 78, 13, 26, 36, 97, 80, 11, 1, 98, 88, 22, 88, 55, 104, 14, 31,
      7, 23, 102, 26, 15, 9, 101, 6, 23, 24, 2, 53, 80, 103, 58, 93, 63, 3]],
    ![[8, 43, 55, 14, 56, 87, 72, 82, 40, 97, 15, 77, 64, 94, 85, 32, 24, 72, 49, 9,
      79, 24, 2, 46, 80, 23, 102, 83, 61, 75, 75, 86, 43, 8, 94, 92, 9, 2, 99, 94,
      10, 6, 22, 36, 68, 7, 37, 14, 51, 45, 21, 40, 1, 91, 94, 36, 75, 27, 78, 64,
      15, 108, 32, 52, 36, 72, 69, 63, 84, 8, 58, 29, 103, 8, 89, 54, 17, 43, 28, 56,
      78, 20, 102, 56, 89, 106, 89, 32, 3, 89, 91, 35, 33, 0, 102, 108, 108, 46, 36, 107,
      75, 86, 11, 53, 55, 76, 30, 0, 21, 38, 9, 96, 73, 29, 60, 75, 41, 102, 86, 96,
      28, 59, 29, 1, 56, 42, 18, 79, 38, 20, 87, 78, 75, 55, 108, 28, 25, 77, 78, 51,
      100, 88, 49, 27, 26, 83, 20, 55, 46, 55, 46, 38, 59, 37, 9, 27, 43, 21, 16, 5,
      0, 22, 24, 36, 84, 73, 100, 50, 89, 29, 69, 27, 99, 83, 95, 30, 29, 55, 44, 57,
      71, 34, 11, 98, 66, 68, 97, 73, 5, 91, 13, 106, 59, 12, 36, 61, 30, 11, 101, 30,
      19, 13, 2, 75, 7, 38, 17, 6, 71, 6, 19, 36, 3, 108, 45, 26, 102, 54, 102, 23,
      65, 20, 83, 74, 32, 23, 90, 17, 23, 76, 105, 34, 102, 1, 75, 13, 76, 70],
      [68, 72, 59, 39, 23, 105, 49, 29, 55, 104, 85, 56, 45, 53, 18, 75, 88, 6, 12, 0,
      68, 20, 87, 40, 104, 97, 43, 101, 67, 42, 64, 100, 103, 43, 40, 85, 13, 24, 21, 34,
      61, 84, 31, 86, 108, 4, 82, 52, 103, 98, 30, 29, 9, 47, 13, 28, 99, 70, 67, 65,
      100, 64, 45, 66, 11, 78, 84, 26, 9, 98, 99, 81, 74, 67, 15, 106, 71, 53, 71, 29,
      105, 5, 53, 91, 67, 85, 80, 80, 95, 58, 94, 5, 42, 86, 59, 91, 66, 61, 98, 29,
      30, 79, 34, 74, 69, 57, 93, 107, 70, 94, 85, 97, 102, 74, 70, 63, 5, 5, 6, 11,
      106, 51, 102, 38, 76, 104, 85, 85, 38, 54, 84, 95, 76, 2, 91, 32, 66, 107, 98, 17,
      4, 11, 66, 30, 79, 42, 45, 25, 103, 73, 24, 34, 83, 13, 16, 71, 34, 93, 26, 38,
      84, 93, 67, 13, 29, 86, 49, 58, 63, 64, 68, 20, 97, 93, 85, 48, 69, 72, 97, 103,
      87, 68, 26, 63, 56, 43, 103, 14, 67, 11, 55, 104, 78, 89, 99, 70, 101, 103, 4, 79,
      16, 17, 104, 10, 34, 16, 2, 99, 14, 2, 61, 103, 41, 58, 21, 60, 80, 25, 64, 26,
      96, 83, 19, 0, 93, 97, 6, 51, 69, 62, 6, 26, 106, 75, 73, 64, 59, 24],
      [99, 4, 73, 1, 68, 35, 29, 10, 83, 43, 69, 79, 49, 61, 30, 98, 105, 61, 44, 69,
      72, 90, 35, 41, 100, 21, 102, 18, 45, 11, 23, 31, 58, 51, 6, 105, 88, 102, 93, 17,
      46, 100, 53, 61, 77, 38, 45, 74, 19, 60, 21, 86, 84, 22, 59, 47, 106, 33, 68, 18,
      36, 64, 82, 99, 2, 28, 76, 17, 52, 101, 20, 54, 97, 79, 46, 46, 36, 104, 1, 100,
      74, 73, 63, 25, 98, 7, 103, 93, 20, 70, 11, 66, 73, 68, 44, 24, 56, 75, 31, 77,
      59, 72, 62, 31, 45, 45, 53, 1, 6, 101, 101, 53, 56, 45, 105, 81, 86, 96, 87, 85,
      44, 69, 51, 10, 2, 25, 66, 93, 8, 62, 104, 23, 17, 31, 50, 4, 20, 67, 99, 48,
      5, 3, 103, 59, 106, 25, 26, 73, 96, 17, 45, 39, 1, 74, 39, 62, 35, 12, 10, 20,
      18, 82, 60, 72, 101, 15, 49, 27, 26, 31, 51, 50, 35, 17, 68, 2, 34, 1, 8, 22,
      88, 46, 8, 8, 99, 60, 97, 8, 46, 94, 6, 37, 57, 25, 38, 20, 58, 76, 71, 9,
      107, 68, 97, 1, 1, 25, 69, 25, 63, 4, 96, 17, 83, 14, 68, 48, 104, 63, 71, 87,
      85, 107, 97, 61, 101, 80, 87, 50, 39, 101, 39, 45, 107, 91, 32, 32, 25, 27],
      [36, 74, 29, 86, 100, 15, 90, 29, 96, 18, 8, 104, 106, 24, 24, 13, 94, 32, 75, 105,
      92, 32, 95, 22, 46, 20, 65, 48, 45, 59, 70, 65, 63, 62, 61, 27, 21, 16, 17, 44,
      81, 35, 22, 46, 92, 57, 25, 91, 28, 71, 85, 55, 84, 57, 25, 104, 66, 88, 55, 105,
      103, 92, 62, 101, 54, 12, 107, 45, 59, 104, 105, 102, 79, 102, 87, 60, 108, 49, 108, 87,
      94, 93, 86, 41, 85, 58, 78, 44, 95, 87, 28, 70, 27, 28, 1, 46, 106, 15, 6, 52,
      103, 54, 86, 77, 97, 104, 15, 6, 7, 91, 16, 85, 13, 4, 21, 95, 15, 56, 65, 35,
      99, 62, 90, 98, 39, 56, 29, 45, 89, 29, 63, 104, 45, 56, 41, 47, 74, 104, 25, 49,
      7, 45, 84, 3, 17, 25, 59, 92, 93, 103, 93, 9, 100, 84, 1, 12, 60, 80, 6, 22,
      96, 72, 42, 17, 76, 62, 63, 106, 53, 85, 82, 8, 75, 48, 7, 25, 13, 14, 34, 20,
      85, 37, 43, 10, 101, 20, 99, 41, 71, 82, 100, 104, 51, 78, 1, 78, 62, 83, 66, 80,
      4, 32, 21, 57, 50, 50, 26, 54, 76, 17, 102, 2, 44, 58, 97, 46, 13, 85, 71, 102,
      48, 55, 31, 74, 82, 89, 2, 7, 65, 7, 79, 62, 54, 12, 20, 86, 90, 46]],
    ![[7, 91, 62, 68, 24, 47, 6, 61, 44, 10, 95, 24, 56, 31, 76, 53, 77, 42, 100, 23,
      53, 13, 51, 38, 20, 91, 59, 0, 97, 73, 16, 96, 99, 91, 14, 66, 102, 21, 99, 8,
      7, 39, 107, 102, 35, 6, 66, 17, 16, 90, 76, 55, 72, 81, 60, 40, 35, 93, 74, 28,
      95, 93, 15, 59, 30, 17, 51, 69, 73, 21, 64, 36, 29, 9, 8, 47, 91, 98, 19, 3,
      2, 44, 100, 19, 24, 76, 47, 100, 63, 30, 90, 86, 81, 20, 23, 37, 45, 54, 96, 71,
      51, 105, 75, 43, 39, 67, 19, 65, 55, 3, 78, 7, 108, 108, 91, 77, 66, 45, 65, 58,
      63, 87, 87, 86, 96, 78, 23, 63, 16, 43, 78, 61, 58, 43, 90, 27, 48, 92, 56, 105,
      65, 47, 69, 48, 14, 101, 96, 104, 38, 92, 78, 32, 61, 74, 71, 107, 92, 12, 30, 8,
      102, 56, 108, 66, 27, 61, 13, 27, 30, 95, 18, 20, 103, 22, 55, 81, 41, 95, 60, 15,
      76, 41, 5, 44, 61, 42, 51, 40, 105, 24, 62, 64, 18, 57, 39, 40, 3, 47, 31, 95,
      43, 60, 7, 54, 41, 24, 95, 88, 43, 58, 67, 5, 89, 42, 75, 17, 101, 58, 10, 41,
      90, 21, 52, 52, 106, 93, 2, 31, 10, 61, 70, 26, 85, 51, 17, 29, 67, 43],
      [39, 7, 2, 82, 97, 39, 29, 18, 4, 78, 43, 65, 10, 92, 89, 31, 45, 30, 18, 17,
      101, 50, 101, 102, 89, 12, 49, 14, 78, 32, 92, 49, 86, 10, 33, 77, 95, 16, 51, 7,
      60, 65, 106, 12, 6, 88, 9, 106, 85, 82, 93, 66, 69, 62, 24, 93, 31, 97, 3, 93,
      49, 6, 36, 101, 49, 11, 101, 93, 10, 85, 99, 82, 20, 16, 8, 6, 103, 22, 75, 61,
      63, 106, 18, 15, 73, 103, 58, 16, 17, 8, 88, 5, 21, 85, 1, 92, 18, 40, 53, 18,
      41, 84, 104, 96, 86, 45, 37, 35, 75, 93, 21, 68, 8, 30, 9, 98, 9, 65, 99, 94,
      104, 78, 83, 107, 10, 51, 4, 91, 106, 17, 27, 44, 45, 95, 18, 46, 62, 57, 19, 45,
      84, 77, 99, 94, 48, 75, 52, 24, 0, 63, 94, 55, 6, 26, 72, 72, 84, 105, 25, 1,
      36, 1, 11, 99, 88, 93, 67, 35, 103, 6, 55, 0, 102, 73, 12, 85, 47, 59, 76, 97,
      14, 28, 11, 85, 62, 41, 105, 15, 42, 6, 5, 9, 45, 64, 17, 78, 88, 75, 0, 58,
      59, 89, 4, 99, 28, 4, 20, 31, 12, 9, 58, 104, 70, 9, 30, 77, 5, 68, 26, 90,
      83, 3, 9, 22, 106, 82, 82, 108, 82, 105, 22, 1, 12, 37, 38, 93, 16, 5],
      [70, 35, 75, 89, 54, 19, 78, 2, 58, 53, 32, 81, 103, 50, 69, 32, 6, 20, 76, 28,
      101, 58, 79, 74, 70, 5, 21, 104, 73, 19, 79, 75, 94, 62, 56, 41, 97, 13, 9, 18,
      82, 8, 48, 35, 20, 87, 46, 99, 107, 6, 18, 99, 5, 95, 11, 31, 92, 19, 33, 7,
      5, 21, 39, 57, 80, 80, 102, 104, 98, 59, 84, 15, 7, 13, 27, 92, 40, 2, 61, 27,
      85, 75, 53, 50, 107, 17, 40, 53, 104, 61, 49, 103, 72, 52, 73, 92, 54, 46, 80, 89,
      0, 34, 60, 19, 97, 26, 2, 78, 107, 13, 83, 14, 2, 7, 39, 90, 20, 40, 69, 38,
      12, 8, 48, 54, 107, 69, 59, 75, 87, 98, 37, 5, 4, 90, 19, 23, 90, 47, 84, 76,
      0, 31, 45, 10, 103, 15, 8, 13, 56, 16, 38, 40, 45, 87, 18, 30, 44, 78, 96, 2,
      16, 22, 24, 64, 100, 0, 48, 106, 105, 64, 74, 82, 6, 58, 40, 83, 90, 105, 21, 49,
      15, 5, 7, 49, 0, 1, 93, 72, 108, 45, 66, 60, 14, 48, 39, 69, 23, 96, 3, 33,
      1, 90, 89, 5, 42, 71, 79, 37, 68, 74, 1, 72, 1, 86, 91, 31, 92, 73, 3, 9,
      76, 7, 21, 49, 101, 94, 59, 5, 61, 96, 36, 51, 89, 50, 9, 81, 80, 90],
      [3, 96, 37, 103, 50, 106, 75, 80, 73, 69, 16, 51, 16, 46, 46, 84, 75, 92, 34, 72,
      43, 32, 103, 21, 73, 72, 65, 28, 22, 56, 51, 63, 48, 16, 78, 69, 36, 52, 0, 56,
      66, 56, 6, 77, 61, 10, 61, 78, 65, 34, 34, 21, 45, 42, 2, 22, 67, 35, 99, 69,
      80, 53, 2, 77, 83, 78, 11, 22, 0, 18, 64, 63, 49, 48, 30, 14, 44, 35, 12, 18,
      72, 58, 21, 63, 66, 52, 95, 93, 4, 6, 91, 84, 60, 83, 68, 0, 3, 61, 83, 27,
      77, 90, 35, 16, 37, 88, 84, 79, 70, 25, 97, 91, 81, 12, 2, 47, 70, 36, 28, 39,
      76, 76, 52, 32, 86, 80, 58, 56, 64, 86, 84, 23, 88, 29, 42, 34, 47, 84, 33, 17,
      57, 85, 107, 9, 79, 41, 55, 59, 41, 62, 66, 24, 40, 62, 9, 93, 80, 69, 33, 88,
      44, 92, 93, 69, 70, 34, 15, 60, 7, 13, 91, 45, 13, 47, 104, 108, 101, 71, 26, 106,
      98, 42, 74, 11, 59, 23, 93, 55, 19, 59, 105, 26, 64, 92, 66, 57, 4, 20, 101, 9,
      105, 80, 25, 105, 78, 87, 54, 38, 17, 94, 48, 85, 91, 26, 71, 84, 80, 81, 31, 25,
      8, 20, 108, 35, 61, 106, 1, 19, 55, 37, 39, 68, 46, 66, 86, 37, 63, 102]],
    ![[11, 64, 81, 21, 11, 3, 32, 105, 88, 52, 74, 48, 104, 62, 26, 76, 1, 48, 73, 50,
      90, 61, 3, 23, 84, 94, 52, 61, 103, 45, 71, 35, 51, 44, 97, 65, 89, 56, 1, 83,
      76, 48, 32, 52, 7, 20, 107, 32, 93, 26, 59, 74, 74, 108, 30, 39, 108, 94, 97, 34,
      2, 48, 88, 86, 33, 39, 9, 96, 83, 86, 68, 46, 91, 79, 11, 56, 59, 14, 24, 61],
      [19, 8, 84, 2, 3, 78, 17, 102, 57, 86, 14, 35, 74, 9, 103, 87, 88, 39, 39, 7,
      59, 96, 17, 79, 94, 93, 26, 103, 92, 22, 21, 69, 93, 11, 51, 83, 103, 34, 44, 64,
      85, 19, 10, 43, 98, 62, 36, 11, 77, 78, 32, 29, 8, 2, 1, 50, 79, 26, 100, 44,
      62, 95, 81, 18, 81, 66, 36, 12, 45, 94, 97, 54, 66, 84, 77, 66, 48, 77, 84, 20],
      [25, 57, 14, 5, 67, 29, 43, 45, 83, 52, 62, 97, 46, 37, 19, 78, 14, 0, 97, 53,
      104, 48, 68, 96, 37, 26, 79, 62, 75, 93, 31, 84, 49, 108, 6, 6, 34, 78, 78, 94,
      69, 45, 28, 32, 43, 92, 11, 107, 21, 53, 20, 28, 105, 74, 69, 25, 92, 37, 83, 10,
      6, 80, 72, 88, 101, 67, 83, 38, 92, 67, 60, 80, 83, 1, 16, 5, 100, 106, 85, 1],
      [42, 12, 59, 4, 6, 47, 34, 95, 5, 63, 28, 70, 39, 18, 97, 65, 67, 78, 78, 14,
      9, 83, 34, 49, 79, 77, 52, 97, 75, 44, 42, 29, 77, 22, 102, 57, 97, 68, 88, 19,
      61, 38, 20, 86, 87, 15, 72, 22, 45, 47, 64, 58, 16, 4, 2, 100, 49, 52, 91, 88,
      15, 81, 53, 36, 53, 23, 72, 24, 90, 79, 85, 108, 23, 59, 45, 23, 96, 45, 59, 40]]]

noncomputable def fiberJacobianDetData : Dense :=
  [43, 89, 30, 9, 38, 6, 15, 87, 1, 17, 53, 90, 51, 61, 8, 50, 36, 106, 97, 28,
      90, 85, 19, 25, 17, 1, 46, 27, 74, 65, 105, 102, 42, 90, 14, 62, 25, 0, 106, 80,
      52, 89, 83, 12, 58, 24, 57, 44, 5, 13, 18, 48, 25, 33, 63, 102, 8, 18, 104, 64,
      42, 64, 3, 40, 51, 21, 54, 90, 42, 107, 98, 49, 82, 58, 70, 99, 25, 89, 29, 5,
      31, 96, 55, 82, 6, 10, 12, 57, 71, 83, 77, 15, 36, 101, 46, 53, 78, 90, 71, 50,
      33, 102, 43, 101, 22, 7, 48, 76, 2, 48, 23, 85, 22, 29, 40, 59, 8, 30, 52, 74,
      30, 85, 6, 41, 52, 48, 92, 59, 0, 101, 74, 38, 59, 50, 15, 0, 82, 25, 52, 82,
      42, 25, 25, 90, 66, 37, 41, 29, 12, 102, 72, 92, 93, 53, 40, 56, 13, 48, 79, 42,
      9, 83, 33, 30, 30, 98, 84, 52, 11, 8, 78, 88, 107, 76, 34, 99, 62, 20, 50, 71,
      98, 96, 33, 92, 76, 79, 9, 87, 43, 74, 102, 100, 22, 93, 80, 54, 15, 102, 81, 59,
      51, 67, 33, 37, 14, 3, 99, 22, 28, 26, 40, 10, 21, 28, 86, 94, 0, 76, 74, 25,
      11, 44, 97, 66, 81, 101, 63, 54, 84, 1, 82, 44, 93, 63, 44, 89, 75, 106, 14, 107,
      103, 88, 62, 56, 93, 25, 21, 17, 67, 38, 78, 19, 35, 98, 85, 29, 47, 84, 94, 101,
      9, 65, 22, 64, 55, 94, 46, 60, 99, 81, 48, 107, 96, 71, 2, 103, 100, 44, 92, 48,
      7, 97, 96, 64, 2, 97, 90, 72, 108, 1, 28, 67, 4, 34, 100, 94, 23, 100, 47, 108,
      30, 46, 28, 93, 34, 68, 70, 88, 65, 51, 79, 6, 17, 100, 102, 93, 59, 46, 63, 53,
      20, 54, 71, 80, 9, 48, 106, 24, 23, 59, 56, 84, 36, 69, 52, 86, 64, 59, 51, 14,
      28, 76, 9, 7, 48, 34, 59, 78, 39, 0, 87, 91, 77, 46, 38, 38, 79, 76, 106, 33,
      83, 94, 50, 70, 106, 100, 77, 41, 93, 59, 75, 27, 30, 2, 19, 102, 94, 99, 9, 50,
      60, 77, 0, 96, 103, 10, 35, 78, 95, 23, 102, 5, 72, 42, 61, 94, 51, 92, 98, 39,
      67, 45, 32, 36, 43, 18, 90, 24, 106, 98, 56, 88, 79, 97, 70, 65, 38, 43, 37, 80,
      66, 4, 41, 47, 104, 105, 66, 74, 107, 67, 78, 100, 98, 96, 49, 59, 6, 12, 46, 74,
      98, 71, 73, 43, 15, 26, 65, 80, 3, 104, 26, 40, 0, 86, 60, 3, 19, 46, 29, 35,
      5, 84, 70, 106, 7, 62, 106, 55, 108, 19, 61, 60, 103, 8, 94, 56, 4, 16, 79, 15,
      41, 64, 39, 6, 62, 42, 66, 39, 60, 68, 101, 2, 104, 24, 93, 34, 38, 83, 67, 65,
      51, 86, 107, 95, 0, 35, 37, 2, 30, 42, 81, 79, 54, 25, 22, 42, 41, 88, 67, 74,
      91, 31, 60, 78, 84, 47, 42, 86, 100, 50, 94, 49, 14, 53, 92, 100, 19, 11, 26, 84,
      2, 70, 21, 23, 36, 62, 91, 59, 70, 86, 40, 41, 18, 95, 56, 79, 24, 89, 95, 52,
      77, 24, 108, 0, 76, 79, 64, 76, 22, 63, 87, 60, 48, 76, 89, 87, 7, 19, 36, 54,
      82, 64, 20, 23, 86, 30, 87, 13, 2, 4, 30, 57, 38, 68, 46, 0, 91, 87, 96, 67,
      96, 47, 32, 43, 78, 74, 45, 92, 93, 45, 100, 83, 8, 36, 106, 11, 42, 38, 71, 40,
      39, 107, 59, 102, 40, 74, 52, 104, 34, 93, 61, 9, 59, 54, 57, 8, 13, 16, 23, 10,
      16, 27, 32, 33, 58, 93, 83, 63, 56, 100, 105, 39, 104, 88, 71, 87, 106, 6, 28, 15,
      100, 29, 1, 87, 105, 56, 41, 98, 94, 89, 93, 58, 26, 36, 64, 33, 78, 101, 18, 55,
      38, 102, 24, 64, 51, 31, 82, 71, 33, 85, 71, 40, 46, 11, 95, 101, 9, 51, 73, 40,
      53, 26, 34, 35, 0, 65, 25, 108, 18, 93, 89, 80, 6, 70, 65, 73, 3, 64, 4, 55,
      55, 60, 57, 25, 83, 25, 41, 78, 51, 83, 94, 50, 79, 103, 77, 105, 82, 8, 46, 18,
      76, 86, 58, 13, 17, 104, 54, 108, 46, 60, 76, 90, 18, 97, 35, 46, 62, 60, 103, 81,
      29, 72, 67, 46, 96, 27, 44, 18, 72, 7, 22, 11, 96, 38, 92, 11, 54, 37, 0, 3,
      6, 98, 1, 36, 94, 93, 65, 101, 28, 17, 59]

noncomputable def fiberJacobianInverseData : Dense :=
  [43, 86, 86, 56, 80, 96, 6, 62, 78, 10, 52, 9, 4, 50, 107, 73, 49, 93, 39, 106,
      78, 60, 56, 23, 46, 64, 53, 68, 8, 105, 1, 74, 93, 104, 105, 1, 93, 21, 70, 96,
      86, 57, 56, 51, 47, 0, 58, 59, 17, 28, 108, 87, 22, 54, 94, 19, 69, 12, 60, 23,
      93, 26, 21, 93, 1, 76, 74, 6, 52, 87, 96, 89, 11, 65, 71, 99, 5, 51, 16, 5]

noncomputable def fiberJacobianQuotientData : Dense :=
  [59, 26, 5, 72, 31, 87, 21, 15, 70, 89, 60, 95, 82, 24, 92, 26, 55, 50, 19, 16,
      105, 102, 24, 84, 96, 73, 32, 97, 9, 55, 56, 22, 39, 21, 13, 102, 61, 40, 82, 45,
      10, 24, 39, 92, 43, 71, 76, 2, 16, 100, 31, 98, 45, 5, 20, 86, 45, 32, 60, 10,
      76, 94, 26, 42, 93, 54, 52, 23, 41, 70, 62, 25, 76, 72, 74, 34, 22, 72, 45, 86,
      38, 62, 81, 71, 50, 18, 87, 7, 76, 89, 108, 28, 96, 46, 92, 17, 80, 17, 4, 62,
      64, 108, 106, 17, 103, 79, 69, 41, 103, 101, 86, 35, 60, 60, 57, 7, 13, 81, 35, 77,
      25, 47, 23, 8, 82, 105, 35, 36, 62, 48, 21, 59, 28, 56, 72, 1, 11, 27, 50, 105,
      76, 51, 107, 53, 78, 46, 48, 70, 61, 101, 56, 77, 92, 60, 68, 53, 80, 95, 68, 68,
      57, 96, 92, 57, 19, 43, 7, 39, 24, 104, 69, 56, 72, 58, 78, 79, 10, 89, 73, 95,
      72, 44, 79, 75, 63, 34, 93, 74, 2, 0, 71, 98, 43, 63, 34, 61, 107, 88, 30, 71,
      43, 40, 55, 78, 52, 0, 80, 107, 37, 3, 94, 69, 55, 24, 95, 44, 52, 35, 74, 70,
      38, 89, 106, 96, 33, 97, 26, 48, 33, 89, 89, 75, 16, 79, 78, 89, 20, 100, 58, 91,
      53, 46, 56, 102, 106, 18, 64, 33, 20, 71, 94, 24, 17, 29, 99, 97, 2, 47, 24, 17,
      93, 43, 35, 105, 96, 38, 106, 77, 82, 67, 43, 33, 32, 3, 31, 0, 32, 40, 89, 71,
      59, 49, 45, 77, 46, 37, 95, 103, 67, 56, 41, 46, 104, 68, 23, 100, 68, 57, 68, 7,
      29, 82, 5, 49, 91, 86, 34, 26, 43, 12, 63, 26, 54, 6, 92, 35, 94, 89, 97, 34,
      54, 64, 53, 4, 93, 28, 72, 90, 34, 84, 78, 90, 47, 82, 74, 47, 24, 54, 27, 81,
      86, 29, 52, 76, 38, 105, 53, 24, 56, 60, 73, 33, 98, 82, 100, 48, 1, 77, 27, 39,
      5, 70, 5, 48, 44, 0, 40, 100, 65, 72, 74, 61, 95, 31, 23, 19, 3, 48, 55, 21,
      67, 20, 106, 2, 40, 69, 75, 0, 45, 69, 46, 22, 0, 19, 90, 39, 31, 102, 104, 71,
      64, 22, 33, 94, 82, 63, 65, 58, 68, 79, 83, 21, 69, 78, 15, 57, 108, 14, 93, 20,
      33, 59, 59, 24, 103, 73, 10, 15, 59, 97, 18, 90, 85, 28, 64, 34, 61, 83, 78, 20,
      46, 53, 52, 67, 50, 96, 82, 76, 70, 5, 46, 104, 58, 96, 82, 49, 72, 35, 96, 92,
      1, 52, 103, 46, 16, 51, 68, 49, 62, 63, 63, 44, 85, 6, 21, 89, 52, 36, 86, 28,
      46, 26, 70, 67, 18, 56, 86, 49, 44, 25, 0, 2, 75, 21, 104, 86, 67, 93, 53, 14,
      68, 87, 77, 3, 88, 55, 58, 70, 21, 75, 42, 19, 49, 65, 35, 29, 38, 38, 5, 92,
      29, 80, 11, 38, 66, 95, 22, 104, 105, 74, 18, 32, 53, 54, 68, 39, 4, 57, 82, 34,
      94, 30, 88, 104, 83, 74, 38, 35, 1, 15, 26, 74, 81, 55, 91, 25, 56, 18, 86, 19,
      58, 81, 32, 61, 67, 64, 11, 104, 97, 24, 57, 62, 15, 23, 107, 35, 74, 40, 13, 22,
      61, 11, 72, 10, 75, 90, 77, 35, 5, 95, 73, 73, 62, 56, 70, 76, 39, 69, 1, 39,
      38, 42, 85, 0, 11, 39, 107, 27, 97, 40, 86, 82, 43, 87, 11, 81, 89, 13, 105, 96,
      24, 27, 62, 12, 91, 58, 51, 22, 95, 73, 72, 13, 8, 78, 103, 92, 1, 43, 20, 68,
      87, 2, 62, 78, 23, 68, 103, 21, 16, 89, 22, 30, 104, 79, 24, 60, 79, 31, 83, 67,
      104, 72, 61, 24, 108, 90, 52, 39, 40, 58, 43, 9, 97, 24, 47, 29, 16, 12, 3, 65,
      71, 10, 2, 58, 78, 43, 92, 44, 41, 20, 46, 21, 22, 39, 59, 52, 83, 18, 7, 96,
      23, 63, 40, 45, 58, 85, 2, 108, 77, 18, 80, 49, 73, 72, 100, 64, 7, 3, 66, 44,
      66, 34, 108, 6, 102, 5, 95, 9, 9, 47, 88, 38, 91, 4, 57, 92, 49, 93, 35, 94,
      45, 99, 8, 95, 99, 56, 39, 64, 42, 105, 107, 46, 6, 91, 107, 4, 3, 74, 70, 9,
      72, 38, 46, 100, 75, 47, 33, 96, 34, 3, 90, 104, 87, 15, 23, 36, 49, 57, 6, 12,
      7, 59, 40, 19, 75, 41, 100, 105, 52, 77]

theorem fiberJacobianData_check : ∀ k j : Fin 4,
    Packed.check (.add (Packed.ofExpr (seedJacobianExpr k j))
      (.neg (.data (fiberJacobianData k j)))) = true := by
  intro k j
  fin_cases k <;> fin_cases j <;> decide +kernel

theorem fiberJacobianData_sound (k j : Fin 4) :
    densePoly (fiberJacobianData k j) = fiberPolyEval109 (seedJacobianPolynomialMatrix k j) := by
  have h := Packed.check_sound _ (fiberJacobianData_check k j)
  change Packed.denote (Packed.ofExpr (seedJacobianExpr k j)) +
    -densePoly (fiberJacobianData k j) = 0 at h
  rw [← sub_eq_add_neg, Packed.ofExpr_sound, seedJacobianExpr_sound] at h
  exact (sub_eq_zero.mp h).symm

theorem fiberJacobianDet_check :
    Packed.check (.add (Packed.det 4 fiberJacobianData)
      (.neg (.data fiberJacobianDetData))) = true := by
  decide +kernel

theorem fiberJacobianDet_sound :
    densePoly fiberJacobianDetData = fiberPolyEval109 seedJacobianPolynomialMatrix.det := by
  have h := Packed.check_sound _ fiberJacobianDet_check
  change Packed.denote (Packed.det 4 fiberJacobianData) + -densePoly fiberJacobianDetData = 0 at h
  rw [← sub_eq_add_neg, Packed.det_sound] at h
  have he := (sub_eq_zero.mp h).symm
  rw [he]
  have hm : (fun i j ↦ densePoly (fiberJacobianData i j)) =
      (fiberPolyEval109.mapMatrix seedJacobianPolynomialMatrix) := by
    funext i j
    exact fiberJacobianData_sound i j
  rw [hm]
  exact (fiberPolyEval109.map_det seedJacobianPolynomialMatrix).symm

theorem fiberJacobianInverse_check :
    Packed.check (.add (.mul (.data fiberJacobianDetData) (.data fiberJacobianInverseData))
      (.neg (.add (.data [1])
        (.mul (.data fiberPolynomialCoeffs) (.data fiberJacobianQuotientData))))) = true := by
  decide +kernel

theorem fiberJacobian_isUnit : IsUnit (fiberRootMk (densePoly fiberJacobianDetData)) := by
  have h := Packed.check_sound _ fiberJacobianInverse_check
  change densePoly fiberJacobianDetData * densePoly fiberJacobianInverseData +
    -(densePoly [1] + densePoly fiberPolynomialCoeffs * densePoly fiberJacobianQuotientData) = 0 at h
  simp only [densePoly_single, Nat.cast_one, Polynomial.C_1] at h
  have hp : densePoly fiberJacobianDetData * densePoly fiberJacobianInverseData =
      1 + fiberPolynomial * densePoly fiberJacobianQuotientData :=
    sub_eq_zero.mp (by simpa only [sub_eq_add_neg, fiberPolynomial] using h)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨fiberRootMk (densePoly fiberJacobianInverseData), ?_⟩
  rw [← map_mul, hp, map_add, map_one, map_mul]
  have hf : fiberRootMk fiberPolynomial = 0 := AdjoinRoot.mk_self
  rw [hf, zero_mul, add_zero]

/-- The pivot chart's Jacobian is invertible on the seed generic curve. -/
theorem seedChartJacobian_det_isUnit : IsUnit seedChartJacobian.det := by
  let z : SeedCurveAffine0 := seedAffineMap (QcrSeedTraceST.curveMap seedJacobianPolynomialMatrix.det)
  have hp : IsUnit (seedPointMap z) := by
    apply (isUnit_map_iff seedPointEquiv _).mp
    change IsUnit (seedPointToRoot (seedPointMap z))
    rw [seedPointToRoot_map]
    change IsUnit (seedAffineToRoot (seedAffineMap
      (QcrSeedTraceST.curveMap seedJacobianPolynomialMatrix.det)))
    rw [seedAffineToRoot_mk, seedCurveToRoot_mk]
    change IsUnit (fiberRootMk (fiberPolyEval109 seedJacobianPolynomialMatrix.det))
    rw [← fiberJacobianDet_sound]
    exact fiberJacobian_isUnit
  have hg := seedGeneric_isUnit_of_point z hp
  rw [seedChartJacobian_det_eq]
  exact hg

def seedChartJacobianUnit : SeedGenericCurveˣ := seedChartJacobian_det_isUnit.unit

theorem seedChartJacobianUnit_val : (seedChartJacobianUnit : SeedGenericCurve) =
    seedChartJacobian.det := seedChartJacobian_det_isUnit.unit_spec

/-- The actual numerator is an explicit polynomial divided by the cube of the Jacobian. -/
theorem seedDifferentialNumerator_ratio (a : Fin 33) :
    seedDifferentialNumerator a =
      (↑(seedChartJacobianUnit⁻¹) : SeedGenericCurve) ^ 3 * seedClearedDifferentialNumerator a := by
  have h := congrArg (fun z : SeedGenericCurve ↦
    (↑(seedChartJacobianUnit⁻¹) : SeedGenericCurve) ^ 3 * z) (seedDifferentialNumerator_clear a)
  rw [← mul_assoc, ← mul_pow, ← seedChartJacobianUnit_val, Units.inv_mul,
    one_pow, one_mul] at h
  exact h

/-- The cleared scalar trace is the multiplication trace of the explicit Jacobian quotient. -/
theorem seedTraceScalar_jacobian_ratio (a : Fin 33) :
    seedProjectionParameter ^ 9 * seedTraceScalar a =
      Algebra.trace SeedFunctionField SeedGenericCurve
        ((↑(seedChartJacobianUnit⁻¹) : SeedGenericCurve) ^ 3 *
          seedClearedDifferentialNumerator a) := by
  rw [seedTraceScalar_clear_ninth_power, seedDifferentialNumerator_ratio]

end QcrSeedTraceCert28
