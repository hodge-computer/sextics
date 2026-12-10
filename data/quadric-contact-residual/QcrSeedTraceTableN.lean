import Proposal.QcrSeedTraceSealed28

/-!
# Polynomial and vector interfaces for the index-28 numerator

The polynomial below retains the adjugate, Euler contraction, and both
hyperplane lifts from the differential numerator. Its image in the generic
curve is exactly the cleared differential numerator. The arithmetic equality
between `numeratorVector` and the frozen table remains an explicit hypothesis
of `numerator_identification_of_vector`.
-/

set_option autoImplicit false

noncomputable section

namespace QcrSeedTraceTableN

open QcrMonomials QcrTraceFormInstance QcrSeedSpecialization QcrSeedTraceBinding
open QcrSeedTraceFinal QcrSeedTraceComplete QcrSeedTraceTheorem QcrSeedTraceCert28
open QcrSeedTraceKernelCert QcrSeedTraceKernelCert.Model
open scoped BigOperators Matrix

abbrev P := QcrSeedTraceST.P

def parameterGradient (k : Fin 4) (j : Fin 42) : P :=
  MvPolynomial.map seedBaseEval (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42)
    (MvPolynomial.pderiv (.inr j) (universalCurveEquation (Fin.natAdd 2 k))))

def rhsPolynomial (i : Fin 3) (k : Fin 4) : P :=
  -(∑ j : Fin 42, parameterGradient k j * MvPolynomial.C (seedKnownDirection i j)) -
    MvPolynomial.pderiv 0 (QcrCurveIncidence.curveGenerators
      QcrSeedBindingConcrete.seedB6 QcrSeedBindingConcrete.seedQ6 (Fin.natAdd 2 k)) *
      (if i = 2 then 1 else 0)

theorem rationalPolynomialMap_C (c : SeedField) :
    seedRationalPolynomialMap (MvPolynomial.C c) = seedConstant c := by
  change seedAffineToGeneric (seedAffineMap (QcrSeedTraceST.curveMap (MvPolynomial.C c))) = _
  rw [← seedAffine_algebraMap_C, seedAffineToGeneric.commutes]
  rfl

theorem rhsPolynomial_spec (i : Fin 3) (k : Fin 4) :
    seedRationalPolynomialMap (rhsPolynomial i k) = seedKnownRHS i k := by
  by_cases h : i = 2 <;>
    simp only [rhsPolynomial, seedKnownRHS, map_sub, map_neg, map_sum, map_mul,
      parameterGradient, ← seedPolynomialEval_flatten, rationalPolynomialMap_C,
      seedSpatialGradient_eq, h, ↓reduceIte, map_one, map_zero]

def chartTangentPolynomial (i : Fin 3) : Fin 4 → P :=
  seedJacobianPolynomialMatrix.adjugate *ᵥ rhsPolynomial i

theorem chartTangentPolynomial_spec (i : Fin 3) (k : Fin 4) :
    seedRationalPolynomialMap (chartTangentPolynomial i k) =
      seedChartTangentNumerator i k := by
  simp only [chartTangentPolynomial, RingHom.map_mulVec, seedChartTangentNumerator,
    seedChartJacobian_eq]
  change ((seedRationalPolynomialMap.mapMatrix seedJacobianPolynomialMatrix.adjugate) *ᵥ
    (fun j ↦ seedRationalPolynomialMap (rhsPolynomial i j))) k = _
  rw [RingHom.map_adjugate]
  simp only [rhsPolynomial_spec]

def tangentPolynomial (i : Fin 3) : Fin 6 → P :=
  ![seedJacobianPolynomialMatrix.det * (if i = 2 then 1 else 0) -
      chartTangentPolynomial i 0 - chartTangentPolynomial i 2,
    -chartTangentPolynomial i 1 - chartTangentPolynomial i 3,
    chartTangentPolynomial i 0, chartTangentPolynomial i 1,
    chartTangentPolynomial i 2, chartTangentPolynomial i 3]

theorem tangentPolynomial_spec (i : Fin 3) (j : Fin 6) :
    seedRationalPolynomialMap (tangentPolynomial i j) = seedTangentNumerator i j := by
  fin_cases j <;> by_cases h : i = 2 <;>
    simp only [tangentPolynomial, seedTangentNumerator, Matrix.cons_val_zero',
      Matrix.cons_val_succ', map_sub, map_neg, map_mul, chartTangentPolynomial_spec,
      ← seedChartJacobian_det_eq, h, ↓reduceIte, map_one, map_zero]

def numeratorPolynomial : P :=
  orbitPoly SeedField (B6 ⟨28, by decide⟩) *
    ∑ i : Fin 6, ∑ j : Fin 6,
      (QcrSeedTraceST.hyperplaneLift0 i * QcrSeedTraceST.hyperplaneLift1 j) *
        eulerDeterminant MvPolynomial.X tangentPolynomial i j

theorem numeratorPolynomial_spec :
    seedRationalPolynomialMap numeratorPolynomial =
      seedClearedDifferentialNumerator ⟨28, by decide⟩ := by
  simp only [numeratorPolynomial, seedClearedDifferentialNumerator, map_mul,
    map_sum, eulerDeterminant_map, tangentPolynomial_spec, ← seedInput_spatial,
    seedClearedEulerEvaluation]

/-- Actions of the original spatial coordinates after the hyperplane shift. -/
def spatialAction (i : Fin 6) (v : Fin 80 → Poly) : Fin 80 → Poly :=
  ![(Polynomial.X : Poly) • v - QcrSeedRegularPair.SeedData.U 0 *ᵥ v - QcrSeedRegularPair.SeedData.U 2 *ᵥ v,
    v - QcrSeedRegularPair.SeedData.U 1 *ᵥ v - QcrSeedRegularPair.SeedData.U 3 *ᵥ v,
    QcrSeedRegularPair.SeedData.U 0 *ᵥ v, QcrSeedRegularPair.SeedData.U 1 *ᵥ v,
    QcrSeedRegularPair.SeedData.U 2 *ᵥ v, QcrSeedRegularPair.SeedData.U 3 *ᵥ v] i

theorem spatialAction_spec (i : Fin 6) (v : Fin 80 → Poly) :
    spatialAction i v =
      rhoShift (QcrSeedTraceCert.shiftAlg (MvPolynomial.X i)) *ᵥ v := by
  have h0 : rhoShift (MvPolynomial.X 2) = QcrSeedRegularPair.SeedData.U 0 :=
    rhoShift_retained 0
  have h1 : rhoShift (MvPolynomial.X 3) = QcrSeedRegularPair.SeedData.U 1 :=
    rhoShift_retained 1
  have h2 : rhoShift (MvPolynomial.X 4) = QcrSeedRegularPair.SeedData.U 2 :=
    rhoShift_retained 2
  have h3 : rhoShift (MvPolynomial.X 5) = QcrSeedRegularPair.SeedData.U 3 :=
    rhoShift_retained 3
  fin_cases i <;>
    simp only [spatialAction, QcrSeedTraceCert.shiftAlg, MvPolynomial.aeval_X,
      Matrix.cons_val_zero', Matrix.cons_val_succ', map_sub, Matrix.sub_mulVec,
      rhoShift_X0, rhoShift_X1, h0, h1, h2, h3, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Evaluate a spatial expression by vector operations and sparse generator actions. -/
def expressionAction : QcrSeedTraceST.Expr → (Fin 80 → Poly) → (Fin 80 → Poly)
  | .num n, v => Polynomial.C (n : SeedField) • v
  | .var i, v => spatialAction i v
  | .add a b, v => expressionAction a v + expressionAction b v
  | .mul a b, v => expressionAction a (expressionAction b v)
  | .neg a, v => -expressionAction a v
  | .pow a n, v => (expressionAction a)^[n] v

theorem expressionAction_spec (e : QcrSeedTraceST.Expr) (v : Fin 80 → Poly) :
    expressionAction e v =
      rhoShift (QcrSeedTraceCert.shiftAlg (QcrSeedTraceST.Expr.denote e)) *ᵥ v := by
  induction e generalizing v with
  | num n =>
    change Polynomial.C (n : SeedField) • v =
      rhoShift (QcrSeedTraceCert.shiftAlg (MvPolynomial.C (n : SeedField))) *ᵥ v
    rw [show QcrSeedTraceCert.shiftAlg (MvPolynomial.C (n : SeedField)) =
      MvPolynomial.C (n : SeedField) from QcrSeedTraceCert.shiftAlg.commutes _,
      rhoShift_C, Matrix.smul_mulVec, Matrix.one_mulVec]
  | var i => exact spatialAction_spec i v
  | add a b ha hb =>
    simp only [expressionAction, QcrSeedTraceST.Expr.denote, map_add,
      Matrix.add_mulVec, ha, hb]
  | mul a b ha hb =>
    simp only [expressionAction, QcrSeedTraceST.Expr.denote, map_mul,
      ← Matrix.mulVec_mulVec, ha, hb]
  | neg a ha =>
    simp only [expressionAction, QcrSeedTraceST.Expr.denote, map_neg,
      Matrix.neg_mulVec, ha]
  | pow a n ha =>
    induction n generalizing v with
    | zero =>
      simp only [expressionAction, Function.iterate_zero_apply, QcrSeedTraceST.Expr.denote,
        pow_zero, map_one, Matrix.one_mulVec]
    | succ n ih =>
      simp only [expressionAction, Function.iterate_succ_apply', QcrSeedTraceST.Expr.denote,
        pow_succ', map_mul, ← Matrix.mulVec_mulVec, ha]
      exact congrArg (fun w : Fin 80 → Poly ↦
        rhoShift (QcrSeedTraceCert.shiftAlg (QcrSeedTraceST.Expr.denote a)) *ᵥ w) (ih v)

/-- Polynomial coordinates of the numerator, before passing to the function field. -/
def numeratorVector : Fin 80 → Poly :=
  rhoShift (QcrSeedTraceCert.shiftAlg numeratorPolynomial) *ᵥ Pi.single 79 1

theorem numerator_coordinates :
    QcrSeedTraceSealed28.coordinates (seedClearedDifferentialNumerator ⟨28, by decide⟩) =
      fun i ↦ algebraMap Poly SeedFunctionField (numeratorVector i) := by
  rw [← numeratorPolynomial_spec]
  change QcrSeedTraceSealed28.genericRepresentation
      (seedAffineToGeneric (seedAffineMap (QcrSeedTraceST.curveMap numeratorPolynomial))) *ᵥ
        Pi.single 79 1 = _
  rw [QcrSeedTraceSealed28.genericRepresentation_affine]
  change (algebraMap Poly SeedFunctionField).mapMatrix
      (rhoShift (QcrSeedTraceCert.shiftAlg numeratorPolynomial)) *ᵥ Pi.single 79 1 = _
  funext i
  simp only [numeratorVector, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    RingHom.mapMatrix_apply]
  rfl

/-- The remaining arithmetic obligation is a single polynomial-vector equality. -/
theorem numerator_identification_of_vector
    (h : vector QcrSeedTraceKernelData.numerator = numeratorVector) :
    QcrSeedTraceKernelCert.functionFieldVector QcrSeedTraceKernelData.numerator =
      QcrSeedTraceSealed28.coordinates
        (seedClearedDifferentialNumerator ⟨28, by decide⟩) := by
  rw [numerator_coordinates, ← h]
  rfl

end QcrSeedTraceTableN
