import Proposal.QcrSeedTraceKernelCert

/-!
# QcrSeedTraceTableN

Consolidated module combining: `QcrSeedTraceTableN`, `QcrSeedTraceTableNClose`, `QcrSeedTraceTableNSeal`, `QcrSeedTraceTableNFinish`, `QcrSeedTraceTableNDet`, `QcrSeedTraceTableNEval`, `QcrSeedTraceTableNAlg`.
-/

set_option autoImplicit false

section

/-!
# Polynomial and vector interfaces for the index-28 numerator

The polynomial below retains the adjugate, Euler contraction, and both
hyperplane lifts from the differential numerator. Its image in the generic
curve is exactly the cleared differential numerator. The arithmetic equality
between `numeratorVector` and the frozen table remains an explicit hypothesis
of `numerator_identification_of_vector`.
-/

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

end

end

section

/-!
# Packed arithmetic for the index-28 numerator comparison

The interpreter and the geometric closing implication are proved here.
Supplying numerator syntax and proving its concrete `numeratorCheck` remain open.
-/

namespace QcrSeedTraceTableNClose

open QcrSeedTraceST QcrSeedTraceTableN QcrSeedTraceKernelCert
open QcrSeedTraceCert28 QcrSeedSpecialization QcrSeedRegularPair
open QcrSeedTraceFinal
open scoped BigOperators Matrix

/-- A polynomial with seven-bit coefficient limbs. -/
abbrev PackedPoly := Nat

noncomputable def unpack (a : PackedPoly) : Poly :=
  if a = 0 then 0 else Polynomial.C ((a % 128 : Nat) : SeedField) +
    Polynomial.X * unpack (a / 128)
termination_by a
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by decide)

private theorem unpack_zero : unpack 0 = 0 := by simp only [unpack, ↓reduceIte]

private theorem unpack_cons (c a : Nat) (hc : c < 128) :
    unpack (c + 128 * a) = Polynomial.C (c : SeedField) +
      Polynomial.X * unpack a := by
  by_cases h : c + 128 * a = 0
  · have hca : c = 0 ∧ a = 0 := by omega
    simp [hca.1, hca.2, unpack_zero]
  · rw [unpack]; simp only [h, ↓reduceIte]
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    rw [show (c + 128 * a) / 128 = a by omega]

private def packedAdd (a b : PackedPoly) : PackedPoly :=
  if a = 0 then b else if b = 0 then a else
    (a % 128 + b % 128) % 109 + 128 * packedAdd (a / 128) (b / 128)
termination_by a + b
decreasing_by
  have ha := Nat.div_lt_self (Nat.pos_of_ne_zero ‹a ≠ 0›) (by decide : 1 < 128)
  have hb := Nat.div_lt_self (Nat.pos_of_ne_zero ‹b ≠ 0›) (by decide : 1 < 128)
  omega

private def packedScale (c : Nat) (a : PackedPoly) : PackedPoly :=
  if a = 0 then 0 else (c * (a % 128)) % 109 + 128 * packedScale c (a / 128)
termination_by a
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by decide)

private theorem unpack_step (a : Nat) : unpack a =
    Polynomial.C ((a % 128 : Nat) : SeedField) + Polynomial.X * unpack (a / 128) := by
  by_cases h : a = 0
  · simp [h, unpack_zero]
  · rw [unpack]; simp only [h, ↓reduceIte]

private theorem packedAdd_sound (a b : PackedPoly) :
    unpack (packedAdd a b) = unpack a + unpack b := by
  fun_induction packedAdd a b with
  | case1 b => simp only [unpack_zero, zero_add]
  | case2 a ha => simp only [unpack_zero, add_zero]
  | case3 a b ha hb ih =>
    rw [unpack_cons _ _ (lt_trans (Nat.mod_lt _ (by decide)) (by decide)), ih,
      unpack_step a, unpack_step b]
    simp only [ZMod.natCast_mod, Nat.cast_add, map_add]
    ring

private theorem packedScale_sound (c a : Nat) :
    unpack (packedScale c a) = Polynomial.C (c : SeedField) * unpack a := by
  fun_induction packedScale c a with
  | case1 => simp only [unpack_zero, mul_zero]
  | case2 a ha ih =>
    rw [unpack_cons _ _ (lt_trans (Nat.mod_lt _ (by decide)) (by decide)), ih,
      unpack_step a]
    simp only [ZMod.natCast_mod, Nat.cast_mul, map_mul]
    ring

private def packedMul (a b : PackedPoly) : PackedPoly :=
  if a = 0 then 0 else packedAdd (packedScale (a % 128) b)
    (128 * packedMul (a / 128) b)
termination_by a
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by decide)

private theorem unpack_shift (a : Nat) : unpack (128 * a) = Polynomial.X * unpack a := by
  simpa using unpack_cons 0 a (by decide)

private theorem packedMul_sound (a b : Nat) :
    unpack (packedMul a b) = unpack a * unpack b := by
  fun_induction packedMul a b with
  | case1 => simp only [unpack_zero, zero_mul]
  | case2 a ha ih =>
    rw [packedAdd_sound, packedScale_sound, unpack_shift, ih, unpack_step a]
    ring

private def repack (W : Nat) : Nat → Nat → PackedPoly
  | 0, _ => 0
  | n + 1, a => ((a % 2 ^ W) % 109) + 128 * repack W n (a / 2 ^ W)

private theorem decode_succ (W n a : Nat) :
    BinaryPacked.decode W (n + 1) a =
      Polynomial.C (a % 2 ^ W) + Polynomial.X * BinaryPacked.decode W n (a / 2 ^ W) := by
  ext j
  cases j with
  | zero => simp [BinaryPacked.coeff_decode]
  | succ j =>
    simp only [BinaryPacked.coeff_decode, Polynomial.coeff_add, Polynomial.coeff_C,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      Polynomial.coeff_X_mul, zero_add, Nat.succ_lt_succ_iff]
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    rw [show W * (j + 1) = W + W * j by ring]

private theorem repack_sound (W n a : Nat) : unpack (repack W n a) =
    (BinaryPacked.decode W n a).map (Nat.castRingHom SeedField) := by
  induction n generalizing a with
  | zero => simp [repack, unpack_zero, BinaryPacked.decode]
  | succ n ih =>
    rw [repack, unpack_cons _ _ (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      ih, decode_succ]
    simp only [ZMod.natCast_mod, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]
    rfl

private def packedSum : List PackedPoly → PackedPoly
  | [] => 0
  | a :: as => packedAdd a (packedSum as)

private theorem packedSum_sound (as : List PackedPoly) :
    unpack (packedSum as) = (as.map unpack).sum := by
  induction as with
  | nil => exact unpack_zero
  | cons a as ih => simp only [packedSum, packedAdd_sound, List.map_cons, List.sum_cons, ih]

private def packedGenerator (cols : Fin 4 → Fin 80 → BinaryPacked.Column) (i : Fin 4) (v : Fin 80 → PackedPoly) (r : Fin 80) : PackedPoly :=
  packedSum ((List.finRange 80).map (fun c ↦ packedSum ((cols i c).map
    (fun t ↦ if BinaryPacked.columnRow t = r then
      packedMul (repack 32 10 t.2.1) (v c) else 0))))

private theorem packedColumn_sound (c : BinaryPacked.Column) (v : PackedPoly) (r : Fin 80) :
    unpack (packedSum (c.map (fun t ↦ if BinaryPacked.columnRow t = r then
      packedMul (repack 32 10 t.2.1) v else 0))) =
      BinaryPacked.reduceVector (BinaryPacked.columnVector c false) r * unpack v := by
  induction c with
  | nil => simp [packedSum, unpack_zero]
  | cons t c ih =>
    simp only [List.map_cons, packedSum, packedAdd_sound, ih,
      BinaryPacked.columnVector_cons, map_add, BinaryPacked.reduceVector_single,
      Pi.add_apply]
    rw [add_mul]
    congr 1
    by_cases h : BinaryPacked.columnRow t = r
    · simp only [h, ↓reduceIte, packedMul_sound, repack_sound, Pi.single_apply,
        BinaryPacked.columnScalar, Bool.false_eq_true]
    · simp only [h, ↓reduceIte, unpack_zero, Pi.single_apply, Ne.symm h, ↓reduceIte, zero_mul]

private theorem packedGenerator_sound (cols : Fin 4 → Fin 80 → BinaryPacked.Column) (i : Fin 4) (v : Fin 80 → PackedPoly) :
    (fun r ↦ unpack (packedGenerator cols i v r)) = BinaryPacked.univariateMatrix cols i *ᵥ (fun r ↦ unpack (v r)) := by
  funext r
  rw [packedGenerator, packedSum_sound]
  simp only [Function.comp_def, List.finRange, List.map_ofFn, List.sum_ofFn,
    packedColumn_sound, Matrix.mulVec, dotProduct]
  rfl

private def packedSpatial (i : Fin 6) (v : Fin 80 → PackedPoly) : Fin 80 → PackedPoly :=
  let u := packedGenerator SeedData.cols
  ![fun r ↦ packedAdd (packedAdd (128 * v r) (packedScale 108 (u 0 v r)))
      (packedScale 108 (u 2 v r)),
    fun r ↦ packedAdd (packedAdd (v r) (packedScale 108 (u 1 v r)))
      (packedScale 108 (u 3 v r)), u 0 v, u 1 v, u 2 v, u 3 v] i

private theorem unpack_spatial (i : Fin 6) (v : Fin 80 → PackedPoly) :
    (fun r ↦ unpack (packedSpatial i v r)) = spatialAction i (fun r ↦ unpack (v r)) := by
  have h108 : ((108 : Nat) : SeedField) = -1 := by decide +kernel
  have hg (j : Fin 4) (r : Fin 80) := congrFun (packedGenerator_sound SeedData.cols j v) r
  fin_cases i <;> funext r <;>
    simp only [packedSpatial, spatialAction, Matrix.cons_val_zero', Matrix.cons_val_succ',
      packedAdd_sound, packedScale_sound, unpack_shift, hg, h108,
      map_neg, map_one, neg_one_mul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, sub_eq_add_neg]

/-- Evaluate spatial syntax using coefficient limbs reduced modulo 109. -/
def packedAction : Expr → (Fin 80 → PackedPoly) → (Fin 80 → PackedPoly)
  | .num n, v => fun r ↦ packedScale n (v r)
  | .var i, v => packedSpatial i v
  | .add a b, v => fun r ↦ packedAdd (packedAction a v r) (packedAction b v r)
  | .mul a b, v => packedAction a (packedAction b v)
  | .neg a, v => fun r ↦ packedScale 108 (packedAction a v r)
  | .pow a n, v => (packedAction a)^[n] v

/-- The packed interpreter implements the frozen polynomial-vector action. -/
theorem packedAction_sound (e : Expr) (v : Fin 80 → PackedPoly) :
    (fun r ↦ unpack (packedAction e v r)) = expressionAction e (fun r ↦ unpack (v r)) := by
  have h108 : ((108 : Nat) : SeedField) = -1 := by decide +kernel
  induction e generalizing v with
  | num n =>
    funext r
    simp only [packedAction, expressionAction, packedScale_sound, Pi.smul_apply, smul_eq_mul]
  | var i => exact unpack_spatial i v
  | add a b ha hb =>
    funext r
    simp only [packedAction, packedAdd_sound, expressionAction, Pi.add_apply,
      congrFun (ha v) r, congrFun (hb v) r]
  | mul a b ha hb =>
    exact (ha (packedAction b v)).trans (congrArg (expressionAction a) (hb v))
  | neg a ha =>
    funext r
    simp only [packedAction, packedScale_sound, expressionAction, h108,
      map_neg, map_one, neg_one_mul, Pi.neg_apply, congrFun (ha v) r]
  | pow a n ha =>
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      change (fun r ↦ unpack (((packedAction a)^[n + 1]) v r)) =
        ((expressionAction a)^[n + 1]) (fun r ↦ unpack (v r))
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (ha _).trans (congrArg (expressionAction a) (ih v))

/-- Packed coordinates of the unit vector in the frozen cyclic basis. -/
def packedUnit (i : Fin 80) : PackedPoly := if i = 79 then 1 else 0

private theorem packedUnit_sound :
    (fun i ↦ unpack (packedUnit i)) = Pi.single 79 (1 : Poly) := by
  have h1 : unpack 1 = 1 := by
    simpa [unpack_zero] using unpack_cons 1 0 (by decide)
  funext i
  by_cases h : i = 79 <;> simp [packedUnit, h, h1, unpack_zero]

/-- One finite comparison is sufficient once the numerator syntax is supplied. -/
noncomputable def numeratorCheck (e : Expr) : Bool :=
  (List.finRange 80).all (fun i ↦
    packedAction e packedUnit i == repack 40 200 (QcrSeedTraceKernelData.numerator i).large)

/-- Soundness of the concrete packed numerator comparison. -/
theorem numerator_vector_of_check (e : Expr)
    (he : Expr.denote e = numeratorPolynomial) (hc : numeratorCheck e = true) :
    vector QcrSeedTraceKernelData.numerator = numeratorVector := by
  have hp := packedAction_sound e packedUnit
  rw [packedUnit_sound, expressionAction_spec, he] at hp
  have hh (i : Fin 80) : packedAction e packedUnit i =
      repack 40 200 (QcrSeedTraceKernelData.numerator i).large :=
    Nat.eq_of_beq_eq_true (List.all_eq_true.mp hc i (List.mem_finRange i))
  rw [show (fun i ↦ unpack (packedAction e packedUnit i)) =
      vector QcrSeedTraceKernelData.numerator by
    funext i
    rw [hh i, repack_sound]
    rfl] at hp
  exact hp

/-- The checked expression comparison discharges the frozen geometric interface. -/
theorem numerator_identification_of_check (e : Expr)
    (he : Expr.denote e = numeratorPolynomial) (hc : numeratorCheck e = true) :
    QcrSeedTraceKernelCert.functionFieldVector QcrSeedTraceKernelData.numerator =
      QcrSeedTraceSealed28.coordinates
        (QcrSeedTraceCert28.seedClearedDifferentialNumerator ⟨28, by decide⟩) :=
  numerator_identification_of_vector (numerator_vector_of_check e he hc)

end QcrSeedTraceTableNClose

end

section

namespace QcrSeedTraceTableNDet.Syntax

open QcrSeedTraceST QcrSeedTraceTableN QcrSeedTraceCert28 QcrSeedSpecialization
open QcrMonomials QcrPfaffianSeed QcrCurveIncidence
open scoped BigOperators Matrix

def smartAdd : Expr → Expr → Expr
  | .num 0, b => b
  | a, .num 0 => a
  | .num a, .num b => .num (a + b)
  | a, b => a + b

theorem smartAdd_denote (a b : Expr) :
    Expr.denote (smartAdd a b) = Expr.denote a + Expr.denote b := by
  fun_cases smartAdd a b <;> simp [Expr.denote, Nat.cast_add]

def smartMul : Expr → Expr → Expr
  | .num 0, _ => 0
  | _, .num 0 => 0
  | .num 1, b => b
  | a, .num 1 => a
  | .num a, .num b => .num (a * b)
  | a, b => a * b

theorem smartMul_denote (a b : Expr) :
    Expr.denote (smartMul a b) = Expr.denote a * Expr.denote b := by
  fun_cases smartMul a b <;> simp [Expr.denote, Nat.cast_mul]

def smartNeg : Expr → Expr
  | .num 0 => 0
  | .neg a => a
  | a => -a

theorem smartNeg_denote (a : Expr) :
    Expr.denote (smartNeg a) = -Expr.denote a := by
  fun_cases smartNeg a <;> simp [Expr.denote]

def smartPow : Expr → ℕ → Expr
  | _, 0 => 1
  | a, 1 => a
  | .num 0, _ + 2 => 0
  | .num 1, _ + 2 => 1
  | a, n => a ^ n

theorem smartPow_denote (a : Expr) (n : ℕ) :
    Expr.denote (smartPow a n) = Expr.denote a ^ n := by
  fun_cases smartPow a n <;> simp [Expr.denote]

def normalizeExpr : Expr → Expr
  | .num n => .num n
  | .var i => .var i
  | .add a b => smartAdd (normalizeExpr a) (normalizeExpr b)
  | .mul a b => smartMul (normalizeExpr a) (normalizeExpr b)
  | .neg a => smartNeg (normalizeExpr a)
  | .pow a n => smartPow (normalizeExpr a) n

theorem normalizeExpr_denote (e : Expr) :
    Expr.denote (normalizeExpr e) = Expr.denote e := by
  induction e with
  | num n => rfl
  | var i => rfl
  | add a b ha hb => exact (smartAdd_denote _ _).trans (congrArg₂ (· + ·) ha hb)
  | mul a b ha hb => exact (smartMul_denote _ _).trans (congrArg₂ (· * ·) ha hb)
  | neg a ha => exact (smartNeg_denote _).trans (congrArg Neg.neg ha)
  | pow a n ha => exact (smartPow_denote _ _).trans (congrArg (· ^ n) ha)

def sumExpr : List Expr → Expr
  | [] => 0
  | e :: es => smartAdd e (sumExpr es)

theorem sumExpr_denote (es : List Expr) :
    Expr.denote (sumExpr es) = (es.map Expr.denote).sum := by
  induction es with
  | nil => exact Expr.denote_zero
  | cons e es ih => simp only [sumExpr, smartAdd_denote, List.map_cons, List.sum_cons, ih]

def prodExpr : List Expr → Expr
  | [] => 1
  | e :: es => smartMul e (prodExpr es)

theorem prodExpr_denote (es : List Expr) :
    Expr.denote (prodExpr es) = (es.map Expr.denote).prod := by
  induction es with
  | nil => exact Expr.denote_one
  | cons e es ih => simp only [prodExpr, smartMul_denote, List.map_cons, List.prod_cons, ih]

def monomialExpr (a : Fin 6 → ℕ) : Expr :=
  prodExpr (List.ofFn (fun i : Fin 6 ↦ smartPow (.var i) (a i)))

theorem monomialExpr_denote (a : Fin 6 → ℕ) :
    Expr.denote (monomialExpr a) = MvPolynomial.monomial (toExp a) (1 : SeedField) := by
  simp only [monomialExpr, prodExpr_denote, List.map_ofFn, List.prod_ofFn,
    Function.comp_def, smartPow_denote, Expr.denote_var, monomial_toExp]

def sparseExpr (p : Sparse6) : Expr :=
  sumExpr (p.map (fun t ↦ Expr.num t.2 *
    monomialExpr (fun i ↦ (t.1 + 1).factorization (coordinatePrime i))))

theorem sparseExpr_denote (p : Sparse6) : Expr.denote (sparseExpr p) = sparsePoly6 p := by
  simp only [sparseExpr, sumExpr_denote, List.map_map, Function.comp_def,
    Expr.denote_mul, Expr.denote_num, monomialExpr_denote,
    MvPolynomial.C_mul_monomial, mul_one, sparsePoly6, toExp, exp6]

def lift0Expr (i : Fin 6) : Expr :=
  sparseExpr (![l0_6, l0_7, l0_8, l0_9, l0_10, l0_11] i)

def lift1Expr (i : Fin 6) : Expr :=
  sparseExpr (![l1_6, l1_7, l1_8, l1_9, l1_10, l1_11] i)

theorem lift0Expr_denote (i : Fin 6) : Expr.denote (lift0Expr i) = hyperplaneLift0 i := by
  fin_cases i <;> exact sparseExpr_denote _

theorem lift1Expr_denote (i : Fin 6) : Expr.denote (lift1Expr i) = hyperplaneLift1 i := by
  fin_cases i <;> exact sparseExpr_denote _

/-- Mixed syntax is used only to obtain the parameter derivatives structurally. -/
inductive Mixed where
  | num : ℕ → Mixed
  | var : SeedVariable → Mixed
  | add : Mixed → Mixed → Mixed
  | mul : Mixed → Mixed → Mixed
  | neg : Mixed → Mixed
  | pow : Mixed → ℕ → Mixed

instance (n : ℕ) : OfNat Mixed n := ⟨.num n⟩
instance : Add Mixed := ⟨.add⟩
instance : Mul Mixed := ⟨.mul⟩
instance : Neg Mixed := ⟨.neg⟩
instance : Sub Mixed := ⟨fun a b ↦ .add a (.neg b)⟩
instance : Pow Mixed ℕ := ⟨.pow⟩

noncomputable def Mixed.denote : Mixed → MvPolynomial SeedVariable ℤ
  | .num n => MvPolynomial.C (n : ℤ)
  | .var i => MvPolynomial.X i
  | .add a b => a.denote + b.denote
  | .mul a b => a.denote * b.denote
  | .neg a => -a.denote
  | .pow a n => a.denote ^ n

@[simp] theorem Mixed.denote_pow (a : Mixed) (n : ℕ) :
    (a ^ n).denote = a.denote ^ n := rfl

def Mixed.deriv (i : SeedVariable) : Mixed → Mixed
  | .num _ => 0
  | .var j => if i = j then 1 else 0
  | .add a b => a.deriv i + b.deriv i
  | .mul a b => a.deriv i * b + a * b.deriv i
  | .neg a => -(a.deriv i)
  | .pow a n => .num n * a ^ (n - 1) * a.deriv i

theorem Mixed.deriv_denote (e : Mixed) (i : SeedVariable) :
    (e.deriv i).denote = MvPolynomial.pderiv i e.denote := by
  induction e with
  | num n => simp [Mixed.deriv, Mixed.denote]
  | var j => by_cases h : i = j <;> simp [Mixed.deriv, Mixed.denote, h, eq_comm]
  | add a b ha hb => simp [Mixed.deriv, Mixed.denote, ha, hb]
  | mul a b ha hb => simp [Mixed.deriv, Mixed.denote, ha, hb, mul_comm, add_comm]
  | neg a ha => simp [Mixed.deriv, Mixed.denote, ha]
  | pow a n ha => simp [Mixed.deriv, Mixed.denote, ha, smul_eq_mul, mul_assoc]

private def integerExpr : ℤ → Expr
  | .ofNat n => .num n
  | .negSucc n => -(.num (n + 1))

private theorem integerExpr_denote (n : ℤ) :
    Expr.denote (integerExpr n) = MvPolynomial.C (n : SeedField) := by
  cases n <;> simp [integerExpr, Expr.denote, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]

def Mixed.specialize : Mixed → Expr
  | .num n => .num n
  | .var (.inl i) => .var i
  | .var (.inr j) => integerExpr (tinySeedZ j)
  | .add a b => a.specialize + b.specialize
  | .mul a b => a.specialize * b.specialize
  | .neg a => -a.specialize
  | .pow a n => a.specialize ^ n

noncomputable def specializeMap : MvPolynomial SeedVariable ℤ →+* QcrSeedTraceST.P :=
  (MvPolynomial.map seedBaseEval).comp (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42)).toRingHom

theorem Mixed.specialize_denote (e : Mixed) :
    Expr.denote e.specialize = specializeMap e.denote := by
  induction e with
  | num n => simp [Mixed.specialize, Mixed.denote, specializeMap]
  | var j =>
    cases j with
    | inl i => simp [Mixed.specialize, Mixed.denote, specializeMap]
    | inr j =>
      change Expr.denote (integerExpr (tinySeedZ j)) =
        MvPolynomial.map seedBaseEval (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42)
          (MvPolynomial.X (.inr j)))
      simpa only [
        MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C,
        seedBaseEval, MvPolynomial.eval₂Hom_X'] using integerExpr_denote (tinySeedZ j)
  | add a b ha hb => simp [Mixed.specialize, Mixed.denote, ha, hb]
  | mul a b ha hb => simp [Mixed.specialize, Mixed.denote, ha, hb]
  | neg a ha => simp [Mixed.specialize, Mixed.denote, ha]
  | pow a n ha => simp [Mixed.specialize, Mixed.denote, ha]

private def mixedZ : Fin 4 → Mixed :=
  ![Mixed.var (.inl 0) ^ 2 + Mixed.var (.inl 3) ^ 2,
    Mixed.var (.inl 1) ^ 2 + Mixed.var (.inl 4) ^ 2,
    Mixed.var (.inl 2) ^ 2, Mixed.var (.inl 5) ^ 2]

private def mixedP : Fin 3 → Mixed :=
  ![Mixed.var (.inl 0) * Mixed.var (.inl 3),
    Mixed.var (.inl 1) * Mixed.var (.inl 4),
    Mixed.var (.inl 2) * Mixed.var (.inl 5)]

private def mixedN (i j : Fin 3) : Mixed :=
  let t (k : Fin 4) := Mixed.var (.inr ⟨1 + 4 * (3 * i.val + j.val) + k.val, by omega⟩)
  t 0 * mixedZ 0 + (t 1 * mixedZ 1 + (t 2 * mixedZ 2 + (t 3 * mixedZ 3 + 0)))

private def mixedM : Fin 6 → Fin 6 → Mixed :=
  let c := Mixed.var (.inr 0)
  let N := mixedN
  let p := mixedP
  ![![0, c*p 2, -c*p 1, c*N 0 0, c*N 0 1, c*N 0 2],
    ![-c*p 2, 0, c*p 0, c*N 1 0, c*N 1 1, c*N 1 2],
    ![c*p 1, -c*p 0, 0, c*N 2 0, c*N 2 1, c*N 2 2],
    ![-c*N 0 0, -c*N 1 0, -c*N 2 0, 0, -p 2, p 1],
    ![-c*N 0 1, -c*N 1 1, -c*N 2 1, p 2, 0, -p 0],
    ![-c*N 0 2, -c*N 1 2, -c*N 2 2, -p 1, p 0, 0]]

private def mixedB (i j : Fin 5) : Mixed :=
  let r : Fin 5 → Mixed := ![1, 2, 3, 4, 5]
  mixedM (Fin.castSucc i) (Fin.castSucc j) + r j * mixedM (Fin.castSucc i) 5 +
    r i * mixedM 5 (Fin.castSucc j)

def mixedCurve : Fin 6 → Mixed :=
  let B := mixedB
  Fin.snoc
    ![B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3,
      -(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3),
      B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3,
      -(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2),
      B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2]
    (Mixed.var (.inl 0) ^ 2 - Mixed.var (.inl 3) ^ 2 +
      Mixed.var (.inr 41) * (Mixed.var (.inl 1) ^ 2 - Mixed.var (.inl 4) ^ 2))

private noncomputable def flattenMixed (e : Mixed) :=
  MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42) e.denote

@[simp] private theorem flattenMixed_num (n : ℕ) : flattenMixed (.num n) = n := by
  simp [flattenMixed, Mixed.denote]
@[simp] private theorem flattenMixed_0 : flattenMixed (0 : Mixed) = 0 := by simp [flattenMixed, Mixed.denote]
@[simp] private theorem flattenMixed_1 : flattenMixed (1 : Mixed) = 1 := flattenMixed_num 1
@[simp] private theorem flattenMixed_2 : flattenMixed (2 : Mixed) = 2 := flattenMixed_num 2
@[simp] private theorem flattenMixed_3 : flattenMixed (3 : Mixed) = 3 := flattenMixed_num 3
@[simp] private theorem flattenMixed_4 : flattenMixed (4 : Mixed) = 4 := flattenMixed_num 4
@[simp] private theorem flattenMixed_5 : flattenMixed (5 : Mixed) = 5 := flattenMixed_num 5
@[simp] private theorem flattenMixed_spatial (i : Fin 6) :
    flattenMixed (.var (.inl i)) = MvPolynomial.X i := by
  simp [flattenMixed, Mixed.denote]
@[simp] private theorem flattenMixed_parameter (i : Fin 42) :
    flattenMixed (.var (.inr i)) = MvPolynomial.C (MvPolynomial.X i) := by
  simp [flattenMixed, Mixed.denote]
@[simp] private theorem flattenMixed_add (a b : Mixed) :
    flattenMixed (a + b) = flattenMixed a + flattenMixed b := map_add _ _ _
@[simp] private theorem flattenMixed_mul (a b : Mixed) :
    flattenMixed (a * b) = flattenMixed a * flattenMixed b := map_mul _ _ _
@[simp] private theorem flattenMixed_neg (a : Mixed) :
    flattenMixed (-a) = -flattenMixed a := map_neg _ _
@[simp] private theorem flattenMixed_sub (a b : Mixed) :
    flattenMixed (a - b) = flattenMixed a - flattenMixed b := by
  change flattenMixed (a + -b) = _
  rw [flattenMixed_add, flattenMixed_neg, sub_eq_add_neg]
@[simp] private theorem flattenMixed_pow (a : Mixed) (n : ℕ) :
    flattenMixed (a ^ n) = flattenMixed a ^ n := map_pow _ _ _

private theorem mixedZ_flat (i : Fin 4) : flattenMixed (mixedZ i) = z i := by
  fin_cases i <;> simp [mixedZ, z, z0, z1, z2, z3]

private theorem mixedP_flat (i : Fin 3) : flattenMixed (mixedP i) = p i := by
  fin_cases i <;> simp [mixedP, p, QcrPfaffianSeed.p0, QcrPfaffianSeed.p1, QcrPfaffianSeed.p2]

private theorem mixedN_flat (i j : Fin 3) :
    flattenMixed (mixedN i j) = polyN (paramN (MvPolynomial.X : Fin 42 → SeedBase)) i j := by
  simp [mixedN, mixedZ_flat, polyN, paramN, Fin.sum_univ_succ]

private theorem mixedM_flat (i j : Fin 6) :
    flattenMixed (mixedM i j) = familyM (MvPolynomial.X : Fin 42 → SeedBase) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [mixedM, familyM, calM, mixedN_flat, mixedP_flat] <;> ring

private theorem mixedB_flat (i j : Fin 5) :
    flattenMixed (mixedB i j) = familyB (MvPolynomial.X : Fin 42 → SeedBase) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [mixedB, familyB, skewBlock, seedC_row, mixedM_flat, map_ofNat]

theorem mixedCurve_denote (j : Fin 6) :
    (mixedCurve j).denote = universalCurveEquation j := by
  apply (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42)).injective
  change flattenMixed (mixedCurve j) = _
  fin_cases j <;>
    simp [mixedCurve, mixedB_flat, universalCurveEquation,
      QcrCurveIncidence.curveGenerators, pf5, familyQ, qMap, d0, d1]

def parameterGradientExpr (k : Fin 4) (j : Fin 42) : Expr :=
  ((mixedCurve (Fin.natAdd 2 k)).deriv (.inr j)).specialize

theorem parameterGradientExpr_denote (k : Fin 4) (j : Fin 42) :
    Expr.denote (parameterGradientExpr k j) = parameterGradient k j := by
  rw [parameterGradientExpr, Mixed.specialize_denote, Mixed.deriv_denote, mixedCurve_denote]
  rfl

def spatialGradientExpr (k : Fin 4) : Expr :=
  Expr.deriv 0 (signedCurveExpr (Fin.natAdd 2 k))

theorem spatialGradientExpr_denote (k : Fin 4) :
    Expr.denote (spatialGradientExpr k) = MvPolynomial.pderiv 0
      (QcrCurveIncidence.curveGenerators QcrSeedBindingConcrete.seedB6
        QcrSeedBindingConcrete.seedQ6 (Fin.natAdd 2 k)) := by
  rw [spatialGradientExpr, Expr.denote_deriv, signedCurveExpr_sound]

def directionExpr (i : Fin 3) (j : Fin 42) : Expr :=
  .num (if i = 0 then (QcrSeedTrace.v1 j).val else
    if i = 1 then (QcrSeedTrace.v2 j).val else 0)

theorem directionExpr_denote (i : Fin 3) (j : Fin 42) :
    Expr.denote (directionExpr i j) = MvPolynomial.C (seedKnownDirection i j) := by
  fin_cases i <;> simp [directionExpr, seedKnownDirection]

def rawRhsExpr (i : Fin 3) (k : Fin 4) : Expr :=
  -sumExpr (List.ofFn (fun j : Fin 42 ↦ parameterGradientExpr k j * directionExpr i j)) -
    spatialGradientExpr k * (if i = 2 then 1 else 0)

def rhsExprTable : List.Vector (List.Vector Expr 4) 3 :=
  List.Vector.ofFn (fun i ↦ List.Vector.ofFn (fun k ↦ normalizeExpr (rawRhsExpr i k)))

def rhsExpr (i : Fin 3) (k : Fin 4) : Expr := (rhsExprTable.get i).get k

theorem rhsExpr_denote (i : Fin 3) (k : Fin 4) :
    Expr.denote (rhsExpr i k) = rhsPolynomial i k := by
  by_cases h : i = 2 <;>
    simp only [rhsExpr, rhsExprTable, List.Vector.get_ofFn, normalizeExpr_denote,
      rawRhsExpr, rhsPolynomial, Expr.denote_sub, Expr.denote_neg,
      sumExpr_denote, List.map_ofFn, List.sum_ofFn, Function.comp_def,
      Expr.denote_mul, parameterGradientExpr_denote, directionExpr_denote,
      spatialGradientExpr_denote, h, ↓reduceIte, Expr.denote_one, Expr.denote_zero]

def finSumExpr (n : ℕ) (f : Fin n → Expr) : Expr := sumExpr (List.ofFn f)

theorem finSumExpr_denote (n : ℕ) (f : Fin n → Expr) :
    Expr.denote (finSumExpr n f) = ∑ i, Expr.denote (f i) := by
  simp only [finSumExpr, sumExpr_denote, List.map_ofFn, List.sum_ofFn, Function.comp_def]

def jacobianExprTable : List.Vector (List.Vector Expr 4) 4 :=
  List.Vector.ofFn (fun i ↦ List.Vector.ofFn (fun j ↦ normalizeExpr (seedJacobianExpr i j)))

def jacobianExpr (i j : Fin 4) : Expr := (jacobianExprTable.get i).get j

theorem jacobianExpr_denote (i j : Fin 4) :
    Expr.denote (jacobianExpr i j) = seedJacobianPolynomialMatrix i j := by
  simp only [jacobianExpr, jacobianExprTable, List.Vector.get_ofFn,
    normalizeExpr_denote, seedJacobianExpr_sound]

def detExpr : (n : ℕ) → (Fin n → Fin n → Expr) → Expr
  | 0, _ => 1
  | n + 1, M => finSumExpr (n + 1) (fun j ↦
      smartMul (smartMul (normalizeExpr ((-1 : Expr) ^ j.val)) (M 0 j))
        (detExpr n (fun a b ↦ M a.succ (j.succAbove b))))

theorem detExpr_denote (n : ℕ) (M : Fin n → Fin n → Expr) :
    Expr.denote (detExpr n M) = (Matrix.of (fun i j ↦ Expr.denote (M i j))).det := by
  induction n with
  | zero => simp [detExpr, Matrix.of]
  | succ n ih =>
    rw [detExpr, finSumExpr_denote, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp only [smartMul_denote, normalizeExpr_denote, Expr.denote_pow, Expr.denote_neg, Expr.denote_one, ih,
      Matrix.of_apply]
    rfl

def adjugateExpr (i j : Fin 4) : Expr :=
  (-1 : Expr) ^ (j.val + i.val) *
    detExpr 3 (fun a b ↦ jacobianExpr (j.succAbove a) (i.succAbove b))

theorem adjugateExpr_denote (i j : Fin 4) :
    Expr.denote (adjugateExpr i j) = seedJacobianPolynomialMatrix.adjugate i j := by
  simp only [adjugateExpr, Expr.denote_mul, Expr.denote_pow, Expr.denote_neg,
    Expr.denote_one, detExpr_denote, jacobianExpr_denote,
    Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.submatrix]

def chartTangentExpr (i : Fin 3) (j : Fin 4) : Expr :=
  finSumExpr 4 (fun k ↦ adjugateExpr j k * rhsExpr i k)

theorem chartTangentExpr_denote (i : Fin 3) (j : Fin 4) :
    Expr.denote (chartTangentExpr i j) = chartTangentPolynomial i j := by
  simp only [chartTangentExpr, finSumExpr_denote, Expr.denote_mul,
    adjugateExpr_denote, rhsExpr_denote, chartTangentPolynomial, Matrix.mulVec, dotProduct]

def rawTangentExpr (i : Fin 3) : Fin 6 → Expr :=
  ![detExpr 4 jacobianExpr * (if i = 2 then 1 else 0) -
      chartTangentExpr i 0 - chartTangentExpr i 2,
    -chartTangentExpr i 1 - chartTangentExpr i 3,
    chartTangentExpr i 0, chartTangentExpr i 1, chartTangentExpr i 2, chartTangentExpr i 3]

theorem rawTangentExpr_denote (i : Fin 3) (j : Fin 6) :
    Expr.denote (rawTangentExpr i j) = tangentPolynomial i j := by
  fin_cases j <;> by_cases h : i = 2 <;>
    simp only [rawTangentExpr, tangentPolynomial, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Expr.denote_sub, Expr.denote_neg, Expr.denote_mul, chartTangentExpr_denote,
      detExpr_denote, jacobianExpr_denote, h, ↓reduceIte, Expr.denote_one, Expr.denote_zero] <;> rfl

def tangentExprTable : List.Vector (List.Vector Expr 6) 3 :=
  List.Vector.ofFn (fun i ↦ List.Vector.ofFn (fun j ↦ normalizeExpr (rawTangentExpr i j)))

def tangentExpr (i : Fin 3) (j : Fin 6) : Expr := (tangentExprTable.get i).get j

theorem tangentExpr_denote (i : Fin 3) (j : Fin 6) :
    Expr.denote (tangentExpr i j) = tangentPolynomial i j := by
  simp only [tangentExpr, tangentExprTable, List.Vector.get_ofFn,
    normalizeExpr_denote, rawTangentExpr_denote]

def orbitExpr : Expr := .var 0 ^ 3 * .var 3 ^ 3

theorem orbitExpr_denote :
    Expr.denote orbitExpr = orbitPoly SeedField (B6 ⟨28, by decide⟩) := by
  have hs : orbitFinset (B6 ⟨28, by decide⟩) = {B6 ⟨28, by decide⟩} := by decide +kernel
  rw [orbitPoly, hs, Finset.sum_singleton, monomial_toExp]
  simp [orbitExpr, B6, Fin.prod_univ_succ]

end QcrSeedTraceTableNDet.Syntax

end

section

/-!
# Polynomial syntax for the index-28 numerator

The syntax retains the two hyperplane lifts, Euler contraction, and adjugate
chart tangents. Its exact polynomial denotation is proved structurally, without
expanding the full numerator. The frozen table's arithmetic comparison remains
undischarged.
-/

namespace QcrSeedTraceTableNSeal

open QcrSeedTraceST QcrSeedTraceTableN QcrSeedTraceCert28 QcrSeedSpecialization
open QcrMonomials QcrPfaffianSeed QcrCurveIncidence
open scoped BigOperators Matrix

open QcrSeedTraceTableNDet.Syntax

private def eulerExpr (i j : Fin 6) : Expr :=
  finSumExpr 6 (fun k ↦ smartMul ((-1 : Expr) ^ k.val * .var k)
    (finSumExpr 5 (fun l ↦ if i = k.succAbove l then
      smartMul ((-1 : Expr) ^ l.val) (finSumExpr 4 (fun m ↦
        if j = k.succAbove (l.succAbove m) then
          smartMul ((-1 : Expr) ^ m.val) (detExpr 3 (fun r q ↦
            tangentExpr r (k.succAbove (l.succAbove (m.succAbove q)))))
        else 0))
    else 0)))

private theorem eulerExpr_denote (i j : Fin 6) :
    Expr.denote (eulerExpr i j) = eulerDeterminant MvPolynomial.X tangentPolynomial i j := by
  simp only [eulerExpr, eulerDeterminant, finSumExpr_denote, smartMul_denote, Expr.denote_mul,
    Expr.denote_pow, Expr.denote_neg, Expr.denote_one, Expr.denote_var, apply_ite,
    Expr.denote_zero, detExpr_denote, tangentExpr_denote, ite_mul, mul_one, zero_mul, mul_zero]
  rfl

/-- One of the 36 lift/Euler contributions, including the orbit monomial. -/
private def summandExpr (i j : Fin 6) : Expr :=
  smartMul orbitExpr (smartMul (smartMul (lift0Expr i) (lift1Expr j)) (eulerExpr i j))

/-- The formula retains the two lifts, Euler contraction and adjugate tangents. -/
def numeratorExpr : Expr := finSumExpr 6 (fun i ↦ finSumExpr 6 (fun j ↦ summandExpr i j))

theorem numeratorExpr_denote :
    Expr.denote numeratorExpr = QcrSeedTraceTableN.numeratorPolynomial := by
  simp only [numeratorExpr, summandExpr, finSumExpr_denote, smartMul_denote,
    orbitExpr_denote, lift0Expr_denote, lift1Expr_denote, eulerExpr_denote,
    numeratorPolynomial, Finset.mul_sum]

end QcrSeedTraceTableNSeal

end

section

/-!
# Bordered-determinant reduction of the index-28 numerator

The lift/Euler sum is a single determinant. This reduction avoids expanding
its coefficients. The arithmetic comparison with the frozen numerator vector
remains open; this module does not yet export `numerator_identification`.
-/

namespace QcrSeedTraceTableNFinish
open QcrSeedTraceCert28
open scoped BigOperators Matrix

/-- Euler, lift, and tangent rows in their original coordinate order. -/
def borderedMatrix {R : Type*} (z a b : Fin 6 → R) (v : Fin 3 → Fin 6 → R) :
    Matrix (Fin 6) (Fin 6) R := ![z, a, b, v 0, v 1, v 2]

private theorem rows_det {R : Type*} [CommRing R]
    (z a b : Fin 6 → R) (v : Fin 3 → Fin 6 → R) :
    (borderedMatrix z a b v).det =
      ∑ k : Fin 6, (-1 : R) ^ k.val * z k *
        ∑ l : Fin 5, (-1 : R) ^ l.val * a (k.succAbove l) *
          ∑ m : Fin 4, (-1 : R) ^ m.val * b (k.succAbove (l.succAbove m)) *
            Matrix.det (fun r q ↦ v r (k.succAbove (l.succAbove (m.succAbove q)))) := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro k _
  simp only [borderedMatrix, Matrix.cons_val_zero]
  congr 1
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro m _
  congr 1

/-- The lift/Euler contraction is a single bordered determinant. -/
theorem euler_sum_det {R : Type*} [CommRing R]
    (z a b : Fin 6 → R) (v : Fin 3 → Fin 6 → R) :
    (∑ i : Fin 6, ∑ j : Fin 6, (a i * b j) * eulerDeterminant z v i j) =
      (borderedMatrix z a b v).det := by
  rw [rows_det]
  simp only [eulerDeterminant, Finset.mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, k, 2, i]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, k, 2, l, 2, i]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, k, 2, l]
    rw [Finset.sum_comm]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

open QcrSeedTraceTableN QcrSeedTraceST QcrMonomials QcrSeedSpecialization

/-- The six rows used in the index-28 lift/Euler numerator. -/
noncomputable def numeratorMatrix : Matrix (Fin 6) (Fin 6) QcrSeedTraceST.P :=
  borderedMatrix MvPolynomial.X hyperplaneLift0 hyperplaneLift1 tangentPolynomial

/-- A determinant formula for the numerator, without expanding its coefficients. -/
theorem numeratorPolynomial_eq_determinant :
    numeratorPolynomial = orbitPoly SeedField (B6 ⟨28, by decide⟩) * numeratorMatrix.det := by
  exact congrArg (orbitPoly SeedField (B6 ⟨28, by decide⟩) * ·)
    (euler_sum_det MvPolynomial.X hyperplaneLift0 hyperplaneLift1 tangentPolynomial)

end QcrSeedTraceTableNFinish

end

section

/-!
# Twenty-term determinant interface for the index-28 numerator

The block Laplace identity and its polynomial denotation express the numerator
vector as twenty successive top and bottom minor actions for scalar evaluation.
-/

namespace QcrSeedTraceTableNDet

open QcrSeedTraceST QcrSeedTraceTableN QcrSeedTraceTableNSeal QcrSeedTraceTableNClose
open Syntax
open scoped BigOperators Matrix

/-- The twenty increasing triples of columns. -/
noncomputable def columns : Fin 20 → Fin 3 → Fin 6 :=
  ![![0, 1, 2],
    ![0, 1, 3],
    ![0, 1, 4],
    ![0, 1, 5],
    ![0, 2, 3],
    ![0, 2, 4],
    ![0, 2, 5],
    ![0, 3, 4],
    ![0, 3, 5],
    ![0, 4, 5],
    ![1, 2, 3],
    ![1, 2, 4],
    ![1, 2, 5],
    ![1, 3, 4],
    ![1, 3, 5],
    ![1, 4, 5],
    ![2, 3, 4],
    ![2, 3, 5],
    ![2, 4, 5],
    ![3, 4, 5]]

noncomputable def complement : Fin 20 → Fin 3 → Fin 6 :=
  ![![3, 4, 5],
    ![2, 4, 5],
    ![2, 3, 5],
    ![2, 3, 4],
    ![1, 4, 5],
    ![1, 3, 5],
    ![1, 3, 4],
    ![1, 2, 5],
    ![1, 2, 4],
    ![1, 2, 3],
    ![0, 4, 5],
    ![0, 3, 5],
    ![0, 3, 4],
    ![0, 2, 5],
    ![0, 2, 4],
    ![0, 2, 3],
    ![0, 1, 5],
    ![0, 1, 4],
    ![0, 1, 3],
    ![0, 1, 2]]

noncomputable def laplaceSign (k : Fin 20) : ℕ :=
  ![0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1] k

private theorem det_submatrix_fin_three_aux {R : Type*} [CommRing R]
    (M : Matrix (Fin 6) (Fin 6) R) (r c : Fin 3 → Fin 6) :
    (M.submatrix r c).det =
      (M.submatrix ![r 0, r 1, r 2] ![c 0, c 1, c 2]).det := by
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Expansion along the first three rows, with each complementary minor used once. -/
theorem block_laplace {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R) :
    M.det = ∑ k : Fin 20, (-1 : R) ^ laplaceSign k *
      (Matrix.of (fun r c : Fin 3 ↦ M (Fin.castLE (by decide) r) (columns k c))).det *
      (Matrix.of (fun r c : Fin 3 ↦ M (Fin.natAdd 3 r) (complement k c))).det := by
  change M.det = ∑ k : Fin 20, (-1 : R) ^ laplaceSign k *
    (M.submatrix (Fin.castLE (by decide)) (columns k)).det *
    (M.submatrix (Fin.natAdd 3) (complement k)).det
  conv_rhs =>
    arg 2
    ext k
    arg 1
    arg 2
    rw [Matrix.det_fin_three]
  simp only [Matrix.det_succ_row_zero (n := 5), Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.submatrix_submatrix]
  conv =>
    pattern (occs := *) (Matrix.det (n := Fin 3) _) <;>
      rw [det_submatrix_fin_three_aux]
  dsimp [columns, complement, laplaceSign, Matrix.submatrix_apply, Matrix.of_apply,
    Function.comp_apply, Fin.succAbove, Fin.castLE, Fin.natAdd, Fin.castSucc, Fin.succ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  simp only [pow_succ, pow_zero, mul_one, one_mul, neg_mul, mul_neg, neg_neg, add_zero]
  simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul, neg_neg, neg_add,
    mul_assoc]
  abel

/-- Syntax for the top minor; the lift rows have degree four. -/
noncomputable def topMinorExpr (k : Fin 20) : Expr :=
  detExpr 3 (fun r c ↦ (![Expr.var, lift0Expr, lift1Expr] r) (columns k c))

/-- Syntax for the complementary tangent minor. -/
noncomputable def bottomMinorExpr (k : Fin 20) : Expr :=
  detExpr 3 (fun r c ↦ tangentExpr r (complement k c))

private theorem topMinorExpr_denote (k : Fin 20) :
    Expr.denote (topMinorExpr k) =
      (Matrix.of (fun r c : Fin 3 ↦ QcrSeedTraceTableNFinish.numeratorMatrix
        (Fin.castLE (by decide) r) (columns k c))).det := by
  rw [topMinorExpr, detExpr_denote]
  congr 1
  funext r c
  fin_cases r <;> simp [QcrSeedTraceTableNFinish.numeratorMatrix,
    QcrSeedTraceTableNFinish.borderedMatrix, lift0Expr_denote, lift1Expr_denote]

private theorem bottomMinorExpr_denote (k : Fin 20) :
    Expr.denote (bottomMinorExpr k) =
      (Matrix.of (fun r c : Fin 3 ↦ QcrSeedTraceTableNFinish.numeratorMatrix
        (Fin.natAdd 3 r) (complement k c))).det := by
  rw [bottomMinorExpr, detExpr_denote]
  congr 1
  funext r c
  fin_cases r <;> simp [QcrSeedTraceTableNFinish.numeratorMatrix,
    QcrSeedTraceTableNFinish.borderedMatrix, tangentExpr_denote]

/-- Twenty Laplace contributions in spatial polynomial syntax. -/
noncomputable def blockExpr : Expr :=
  finSumExpr 20 (fun k ↦ (-1 : Expr) ^ laplaceSign k * topMinorExpr k * bottomMinorExpr k)

theorem blockExpr_denote :
    Expr.denote blockExpr = QcrSeedTraceTableNFinish.numeratorMatrix.det := by
  simp only [blockExpr, finSumExpr_denote, Expr.denote_mul, Expr.denote_pow,
    Expr.denote_neg, Expr.denote_one, topMinorExpr_denote, bottomMinorExpr_denote]
  exact (block_laplace _).symm

/-- Orbit factor times the twenty-term determinant expansion. -/
noncomputable def numeratorBlockExpr : Expr := orbitExpr * blockExpr

theorem numeratorBlockExpr_denote :
    Expr.denote numeratorBlockExpr = numeratorPolynomial := by
  rw [numeratorBlockExpr, Expr.denote_mul, orbitExpr_denote, blockExpr_denote,
    QcrSeedTraceTableNFinish.numeratorPolynomial_eq_determinant]

/-- The orbit factor and signed top minor acting on a bottom-minor vector. -/
noncomputable def signedTopExpr (k : Fin 20) : Expr :=
  orbitExpr * ((-1 : Expr) ^ laplaceSign k * topMinorExpr k)

private theorem sum_blocks_polynomial :
    (∑ k : Fin 20, Expr.denote (signedTopExpr k) * Expr.denote (bottomMinorExpr k)) =
      numeratorPolynomial := by
  rw [← numeratorBlockExpr_denote]
  simp only [numeratorBlockExpr, signedTopExpr, Expr.denote_mul, blockExpr,
    finSumExpr_denote, Finset.mul_sum, mul_assoc]

/-- The numerator vector as twenty successive top and bottom actions. -/
theorem numeratorVector_eq_blocks :
    numeratorVector = ∑ k : Fin 20,
      expressionAction (signedTopExpr k)
        (expressionAction (bottomMinorExpr k) (Pi.single 79 1)) := by
  rw [numeratorVector, ← sum_blocks_polynomial]
  simp only [map_sum, Matrix.sum_mulVec, expressionAction_spec, map_mul,
    Matrix.mulVec_mulVec]

end QcrSeedTraceTableNDet

end

section

/-!
# Scalar evaluation of the index-28 numerator

Evaluation commutes with the spatial expression action. A degree bound and
scalar comparisons therefore suffice to identify the frozen numerator table.
The concrete scalar comparisons are not supplied here.
-/

namespace QcrSeedTraceTableNEval

open QcrSeedTraceST QcrSeedTraceTableN QcrSeedTraceTableNDet
open QcrSeedTraceKernelCert QcrSeedRegularPair QcrSeedSpecialization
open scoped BigOperators Matrix

abbrev ScalarVector := Fin 80 → SeedField

noncomputable def evaluateVector (c : SeedField) (v : Fin 80 → Poly) : ScalarVector :=
  fun r ↦ (v r).eval c

noncomputable def spatialAt (c : SeedField) (i : Fin 6) (v : ScalarVector) : ScalarVector :=
  let U := fun j ↦ (Polynomial.evalRingHom c).mapMatrix (SeedData.U j)
  ![c • v - U 0 *ᵥ v - U 2 *ᵥ v,
    v - U 1 *ᵥ v - U 3 *ᵥ v,
    U 0 *ᵥ v, U 1 *ᵥ v, U 2 *ᵥ v, U 3 *ᵥ v] i

noncomputable def evalAction (c : SeedField) : Expr → ScalarVector → ScalarVector
  | .num n, v => (n : SeedField) • v
  | .var i, v => spatialAt c i v
  | .add a b, v => evalAction c a v + evalAction c b v
  | .mul a b, v => evalAction c a (evalAction c b v)
  | .neg a, v => -evalAction c a v
  | .pow a n, v => (evalAction c a)^[n] v

theorem evaluateVector_mulVec (c : SeedField)
    (M : Matrix (Fin 80) (Fin 80) Poly) (v : Fin 80 → Poly) :
    evaluateVector c (M *ᵥ v) =
      (Polynomial.evalRingHom c).mapMatrix M *ᵥ evaluateVector c v := by
  funext r
  exact RingHom.map_mulVec (Polynomial.evalRingHom c) M v r

theorem evaluateVector_spatial (c : SeedField) (i : Fin 6) (v : Fin 80 → Poly) :
    evaluateVector c (spatialAction i v) = spatialAt c i (evaluateVector c v) := by
  fin_cases i <;> funext r <;>
    simp [spatialAction, spatialAt, evaluateVector, Matrix.mulVec, dotProduct,
      Polynomial.eval_finsetSum]

theorem evalAction_spec (c : SeedField) (e : Expr) (v : Fin 80 → Poly) :
    evaluateVector c (expressionAction e v) = evalAction c e (evaluateVector c v) := by
  induction e generalizing v with
  | num n =>
    funext r
    simp [expressionAction, evalAction, evaluateVector]
  | var i => exact evaluateVector_spatial c i v
  | add a b ha hb =>
    funext r
    simpa [expressionAction, evalAction, evaluateVector] using
      congrArg₂ (· + ·) (congrFun (ha v) r) (congrFun (hb v) r)
  | mul a b ha hb =>
    exact (ha (expressionAction b v)).trans (congrArg (evalAction c a) (hb v))
  | neg a ha =>
    funext r
    simpa [expressionAction, evalAction, evaluateVector] using
      congrArg Neg.neg (congrFun (ha v) r)
  | pow a n ha =>
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      change evaluateVector c (((expressionAction a)^[n + 1]) v) =
        ((evalAction c a)^[n + 1]) (evaluateVector c v)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (ha _).trans (congrArg (evalAction c a) (ih v))

/-- Distinct scalar evaluations detect polynomials of degree at most `D < 109`. -/
theorem polynomial_eq_of_scalar_evaluations (D : Nat) (hD : D < 109)
    (p q : Poly) (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (he : ∀ c : Fin (D + 1), p.eval (c.val : SeedField) = q.eval (c.val : SeedField)) :
    p = q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q
    (f := fun c : Fin (D + 1) ↦ (c.val : SeedField))
  · intro a b hab
    apply Fin.ext
    have ha : a.val < 109 := lt_of_lt_of_le a.isLt (by omega)
    have hb : b.val < 109 := lt_of_lt_of_le b.isLt (by omega)
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using
      congrArg ZMod.val hab
  · exact he
  · simpa only [Fintype.card_fin] using Nat.lt_succ_of_le (max_le hp hq)

private theorem numerator_short : ∀ r : Fin 80,
    (QcrSeedTraceKernelData.numerator r).large < 2 ^ (40 * (46 + 1)) := by
  decide +kernel

/-- The frozen table has no coefficients above degree 46. -/
theorem frozen_numerator_degree (r : Fin 80) :
    (vector QcrSeedTraceKernelData.numerator r).natDegree ≤ 46 := by
  exact Polynomial.natDegree_map_le.trans
    (BinaryPacked.degree_decode_of_lt 40 200 _ 46 (numerator_short r))

/-- The twenty Laplace blocks, evaluated entirely over the scalar field. -/
noncomputable def numeratorAt (c : SeedField) : ScalarVector :=
  ∑ k : Fin 20, evalAction c (signedTopExpr k)
    (evalAction c (bottomMinorExpr k) (Pi.single 79 1))

theorem numeratorAt_spec (c : SeedField) :
    evaluateVector c numeratorVector = numeratorAt c := by
  have hu : evaluateVector c (Pi.single 79 (1 : Poly)) = Pi.single 79 (1 : SeedField) := by
    funext r
    simp [evaluateVector, Pi.single_apply, apply_ite]
  have hs (v : Fin 20 → Fin 80 → Poly) :
      evaluateVector c (∑ k, v k) = ∑ k, evaluateVector c (v k) := by
    funext r
    simp [evaluateVector, Polynomial.eval_finsetSum]
  rw [numeratorVector_eq_blocks, hs]
  simp only [evalAction_spec, hu, numeratorAt]

/-- Degree bounds and finitely many scalar comparisons close the geometric interface. -/
theorem numerator_identification_of_scalar_evaluations (D : Nat)
    (h46 : 46 ≤ D) (hD : D < 109)
    (hd : ∀ r : Fin 80, (numeratorVector r).natDegree ≤ D)
    (he : ∀ c : Fin (D + 1),
      evaluateVector (c.val : SeedField) (vector QcrSeedTraceKernelData.numerator) =
        numeratorAt (c.val : SeedField)) :
    QcrSeedTraceKernelCert.functionFieldVector QcrSeedTraceKernelData.numerator =
      QcrSeedTraceSealed28.coordinates
        (QcrSeedTraceCert28.seedClearedDifferentialNumerator ⟨28, by decide⟩) := by
  apply numerator_identification_of_vector
  funext r
  apply polynomial_eq_of_scalar_evaluations D hD _ _
    ((frozen_numerator_degree r).trans h46) (hd r)
  intro c
  exact (congrFun (he c) r).trans
    (congrFun (numeratorAt_spec (c.val : SeedField)) r).symm

end QcrSeedTraceTableNEval

end

section

/-!
# The cyclic scalar algebra for the index-28 numerator

The product is computed through 79 generator actions and agrees with the
polynomial representation. The numerical determinant comparisons and the
unconditional numerator identification are not established in this module.
-/

namespace QcrSeedTraceTableNAlg

open QcrSeedTraceST QcrSeedTraceTableN QcrSeedTraceTableNEval
open QcrSeedTraceKernelCert QcrSeedTraceKernelCert.Model
open QcrSeedRegularPair QcrSeedSpecialization
open scoped BigOperators Matrix

abbrev P := QcrSeedTraceST.P

private def withNat {α : Type*} (v : Nat) (f : Nat → α) : α :=
  match v with
  | 0 => f 0
  | n + 1 => f (n + 1)

private theorem withNat_eq {α : Type*} (v : Nat) (f : Nat → α) :
    withNat v f = f v := by
  cases v <;> rfl

private def withVector {α : Type*} : (n : Nat) →
    (Fin n → SeedField) → ((Fin n → SeedField) → α) → α
  | 0, _, f => f Fin.elim0
  | n + 1, v, f => withNat (v 0).val fun a ↦
      withVector n (fun i ↦ v i.succ) fun w ↦ f (Fin.cons (a : SeedField) w)

private theorem withVector_eq {α : Type*} (n : Nat) (v : Fin n → SeedField)
    (f : (Fin n → SeedField) → α) : withVector n v f = f v := by
  induction n with
  | zero =>
    change f Fin.elim0 = f v
    exact congrArg f (funext fun i ↦ Fin.elim0 i)
  | succ n ih =>
    simp only [withVector, withNat_eq, ih, ZMod.natCast_zmod_val]
    exact congrArg f (Fin.cons_self_tail v)

noncomputable def rhoShiftAt (c : SeedField) :
    P →+* Matrix (Fin 80) (Fin 80) SeedField :=
  (Polynomial.evalRingHom c).mapMatrix.comp rhoShift

noncomputable def generatorAt (c : SeedField) (i : Fin 4) :
    Matrix (Fin 80) (Fin 80) SeedField :=
  (Polynomial.evalRingHom c).mapMatrix (SeedData.U i)

noncomputable def basisAction (c : SeedField) (y : ScalarVector) (i : Fin 80) :
    ScalarVector :=
  if _hi : i = 79 then y else
    generatorAt c (coordinate i) *ᵥ basisAction c y (parent i)
termination_by degree i
decreasing_by exact (basis_step i _hi).1

theorem basisAction_spec (c : SeedField) (y : ScalarVector) (i : Fin 80) :
    basisAction c y i = rhoShiftAt c (basisPolynomial i) *ᵥ y := by
  rw [basisAction]
  split_ifs with hi
  · subst i
    rw [basis_unit, map_one, Matrix.one_mulVec]
  · rw [(basis_step i hi).2.1, map_mul, ← Matrix.mulVec_mulVec,
      basisAction_spec c y (parent i)]
    simp only [rhoShiftAt, RingHom.comp_apply, rhoShift_retained, generatorAt]
termination_by degree i
decreasing_by exact (basis_step i hi).1

private theorem decode_succ (W n a : Nat) :
    BinaryPacked.decode W (n + 1) a =
      Polynomial.C (a % 2 ^ W) + Polynomial.X * BinaryPacked.decode W n (a / 2 ^ W) := by
  ext j
  cases j with
  | zero => simp [BinaryPacked.coeff_decode]
  | succ j =>
    simp only [BinaryPacked.coeff_decode, Polynomial.coeff_add, Polynomial.coeff_C,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      Polynomial.coeff_X_mul, zero_add, Nat.succ_lt_succ_iff]
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    rw [show W * (j + 1) = W + W * j by ring]

private def evalCode (c : SeedField) : Nat → Nat → SeedField
  | 0, _ => 0
  | n + 1, a => (a % 2 ^ 32 : Nat) + c * evalCode c n (a / 2 ^ 32)

private theorem evalCode_spec (c : SeedField) (n a : Nat) :
    evalCode c n a =
      ((BinaryPacked.decode 32 n a).map (Nat.castRingHom SeedField)).eval c := by
  induction n generalizing a with
  | zero => simp [evalCode, BinaryPacked.decode]
  | succ n ih =>
    rw [decode_succ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    exact congrArg ((a % 2 ^ 32 : Nat) + c * ·) (ih _)

private def sparseColumn (c : SeedField) (cs : BinaryPacked.Column) (r : Fin 80) :
    SeedField :=
  (cs.map fun t ↦ if BinaryPacked.columnRow t = r then evalCode c 10 t.2.1 else 0).sum

private theorem sparseColumn_spec (c : SeedField) (cs : BinaryPacked.Column)
    (r : Fin 80) :
    sparseColumn c cs r =
      ((BinaryPacked.reduceVector (BinaryPacked.columnVector cs false)) r).eval c := by
  induction cs with
  | nil => simp [sparseColumn, BinaryPacked.columnVector]
  | cons t cs ih =>
    simp only [sparseColumn, List.map_cons, List.sum_cons] at *
    rw [BinaryPacked.columnVector_cons, map_add, Pi.add_apply,
      Polynomial.eval_add, BinaryPacked.reduceVector_single]
    rw [ih]
    congr 1
    by_cases h : BinaryPacked.columnRow t = r
    · subst r
      simp [BinaryPacked.columnScalar, evalCode_spec]
    · simp [h, Ne.symm h]

private def sparseAction (c : SeedField) (i : Fin 4) (v : ScalarVector) :
    ScalarVector := fun r ↦
  ((List.finRange 80).map fun j ↦ sparseColumn c (SeedData.cols i j) r * v j).sum

private theorem sparseAction_spec (c : SeedField) (i : Fin 4) (v : ScalarVector) :
    sparseAction c i v = generatorAt c i *ᵥ v := by
  funext r
  simp only [sparseAction, sparseColumn_spec, List.finRange, List.map_ofFn,
    List.sum_ofFn, Function.comp_def, Matrix.mulVec, dotProduct]
  rfl

private theorem parent_later : ∀ i : Fin 80, i ≠ 79 → i.val < (parent i).val := by
  decide +kernel

private def withBasisTable {α : Type} (c : SeedField) (y : ScalarVector) :
    Nat → ((Fin 80 → ScalarVector) → α) → α
  | 0, f => f (fun _ ↦ y)
  | n + 1, f => withBasisTable c y n fun v ↦
      let i := Fin.ofNat 80 (78 - n)
      withVector 80 (sparseAction c (coordinate i) (v (parent i))) fun w ↦
        f (Function.update v i w)

private def basisTable (c : SeedField) (y : ScalarVector) (n : Nat) :
    Fin 80 → ScalarVector := withBasisTable c y n id

private theorem withBasisTable_eq {α : Type} (c : SeedField) (y : ScalarVector)
    (n : Nat) (f : (Fin 80 → ScalarVector) → α) :
    withBasisTable c y n f = f (basisTable c y n) := by
  induction n generalizing α with
  | zero => rfl
  | succ n ih =>
    simp only [basisTable, withBasisTable, withVector_eq, id_eq]
    rw [ih, ih]

private theorem basisTable_succ (c : SeedField) (y : ScalarVector) (n : Nat) :
    basisTable c y (n + 1) =
      Function.update (basisTable c y n) (Fin.ofNat 80 (78 - n))
        (sparseAction c (coordinate (Fin.ofNat 80 (78 - n)))
          (basisTable c y n (parent (Fin.ofNat 80 (78 - n))))) := by
  exact (withBasisTable_eq c y n _).trans (withVector_eq 80 _ _)

private theorem basisTable_spec (c : SeedField) (y : ScalarVector) (n : Nat)
    (hn : n ≤ 79) (i : Fin 80) (hi : 79 - n ≤ i.val) :
    basisTable c y n i = basisAction c y i := by
  induction n generalizing i with
  | zero =>
    have he : i = 79 := Fin.ext (by omega)
    subst i
    rw [basisTable, withBasisTable, basisAction]
    rfl
  | succ n ih =>
    rw [basisTable_succ, sparseAction_spec]
    have hn' : n ≤ 79 := by omega
    have hi0 : (Fin.ofNat 80 (78 - n)).val = 78 - n := by
      apply Nat.mod_eq_of_lt
      omega
    by_cases he : i = Fin.ofNat 80 (78 - n)
    · subst i
      rw [Function.update_self]
      have hne : Fin.ofNat 80 (78 - n) ≠ 79 := by
        intro h
        have := congrArg Fin.val h
        omega
      have hp := parent_later _ hne
      conv_rhs => rw [basisAction, dite_eq_right hne]
      rw [ih hn' _ (by omega)]
    · rw [Function.update_of_ne he]
      exact ih hn' i (by
        have hne : i.val ≠ 78 - n := by
          intro h
          apply he
          exact Fin.ext (h.trans hi0.symm)
        omega)

/-- Product using the 79 generator steps in the cyclic monomial basis. -/
def mulAt (c : SeedField) (x y : ScalarVector) : ScalarVector :=
  withBasisTable c y 79 fun v ↦ ∑ i, x i • v i

theorem rhoShiftAt_basis (c : SeedField) (i : Fin 80) :
    rhoShiftAt c (basisPolynomial i) *ᵥ Pi.single 79 1 = Pi.single i 1 := by
  have hu (j : Fin 80) :
      evaluateVector c (Pi.single j (1 : Poly)) = Pi.single j 1 := by
    funext r
    simp [evaluateVector, Pi.single_apply, apply_ite]
  calc
    _ = (Polynomial.evalRingHom c).mapMatrix (rhoShift (basisPolynomial i)) *ᵥ
        evaluateVector c (Pi.single 79 1) :=
      congrArg ((rhoShiftAt c (basisPolynomial i)) *ᵥ ·) (hu 79).symm
    _ = evaluateVector c (rhoShift (basisPolynomial i) *ᵥ Pi.single 79 1) :=
      (evaluateVector_mulVec c _ _).symm
    _ = evaluateVector c (Pi.single i 1) :=
      congrArg (evaluateVector c) (rhoShift_basis i)
    _ = _ := hu i

theorem mulAt_action (c : SeedField) (x : ScalarVector) (q : P) :
    mulAt c x (rhoShiftAt c q *ᵥ Pi.single 79 1) = rhoShiftAt c q *ᵥ x := by
  have hc (i : Fin 80) :
      rhoShiftAt c (basisPolynomial i) *ᵥ (rhoShiftAt c q *ᵥ Pi.single 79 1) =
        rhoShiftAt c q *ᵥ Pi.single i 1 := by
    have hm : rhoShiftAt c (basisPolynomial i) * rhoShiftAt c q =
        rhoShiftAt c q * rhoShiftAt c (basisPolynomial i) :=
      (map_mul (rhoShiftAt c) _ _).symm.trans
        ((congrArg (rhoShiftAt c) (mul_comm (basisPolynomial i) q)).trans
          (map_mul (rhoShiftAt c) _ _))
    exact (Matrix.mulVec_mulVec _ _ _).trans
      ((congrArg (· *ᵥ Pi.single 79 1) hm).trans
        ((Matrix.mulVec_mulVec _ _ _).symm.trans
          (congrArg (rhoShiftAt c q *ᵥ ·) (rhoShiftAt_basis c i))))
  have hs : (∑ i : Fin 80, x i • (Pi.single i 1 : ScalarVector)) = x := by
    funext r
    simp [Pi.smul_apply, Pi.single_apply]
  rw [mulAt, withBasisTable_eq]
  calc
    _ = ∑ i : Fin 80, x i • (rhoShiftAt c q *ᵥ Pi.single i 1) :=
      Finset.sum_congr rfl fun i _ ↦
        congrArg (x i • ·) (((basisTable_spec c _ 79 (by decide) i (by omega)).trans
          (basisAction_spec c _ i)).trans (hc i))
    _ = ∑ i : Fin 80, rhoShiftAt c q *ᵥ (x i • Pi.single i 1) :=
      Finset.sum_congr rfl fun i _ ↦ (Matrix.mulVec_smul _ _ _).symm
    _ = rhoShiftAt c q *ᵥ (∑ i : Fin 80, x i • Pi.single i 1) :=
      (Matrix.mulVec_sum _ _ _).symm
    _ = _ := congrArg (rhoShiftAt c q *ᵥ ·) hs

/-- Multiplication agrees with polynomial multiplication in the cyclic representation. -/
theorem mulAt_spec (c : SeedField) (p q : P) :
    mulAt c (rhoShiftAt c p *ᵥ Pi.single 79 1)
      (rhoShiftAt c q *ᵥ Pi.single 79 1) =
        rhoShiftAt c (p * q) *ᵥ Pi.single 79 1 := by
  rw [mulAt_action, Matrix.mulVec_mulVec, ← map_mul, mul_comm q p]

private theorem rhoShiftAt_C (c a : SeedField) :
    rhoShiftAt c (MvPolynomial.C a) = a • (1 : Matrix (Fin 80) (Fin 80) SeedField) := by
  change (Polynomial.evalRingHom c).mapMatrix (rhoShift (MvPolynomial.C a)) = _
  rw [rhoShift_C]
  funext r j
  by_cases h : r = j <;>
    simp [RingHom.mapMatrix_apply, Matrix.smul_apply, h]

/-- A polynomial representative of any vector in the cyclic algebra. -/
noncomputable def representative (x : ScalarVector) : P :=
  ∑ i, MvPolynomial.C (x i) * basisPolynomial i

/-- The cyclic polynomial representation is surjective. -/
theorem representative_spec (c : SeedField) (x : ScalarVector) :
    rhoShiftAt c (representative x) *ᵥ Pi.single 79 1 = x := by
  rw [representative, map_sum, Matrix.sum_mulVec]
  have hi (i : Fin 80) :
      rhoShiftAt c (MvPolynomial.C (x i) * basisPolynomial i) *ᵥ Pi.single 79 1 =
        x i • (Pi.single i 1 : ScalarVector) := by
    rw [map_mul, ← Matrix.mulVec_mulVec, rhoShiftAt_basis, rhoShiftAt_C,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [hi]
  funext r
  simp [Pi.smul_apply, Pi.single_apply]

/-- The scalar algebra product is commutative on all eighty-coordinate vectors. -/
theorem mulAt_comm (c : SeedField) (x y : ScalarVector) :
    mulAt c x y = mulAt c y x := by
  have hxy := mulAt_spec c (representative x) (representative y)
  have hyx := mulAt_spec c (representative y) (representative x)
  rw [representative_spec, representative_spec] at hxy hyx
  exact hxy.trans ((congrArg (fun p ↦ rhoShiftAt c p *ᵥ Pi.single 79 1)
    (mul_comm (representative x) (representative y))).trans hyx.symm)

end QcrSeedTraceTableNAlg

end
