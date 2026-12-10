import Proposal.QcrSeedTraceTableNClose

/-!
# Polynomial syntax for the index-28 numerator

The syntax retains the two hyperplane lifts, Euler contraction, and adjugate
chart tangents. Its exact polynomial denotation is proved structurally, without
expanding the full numerator. The frozen table's arithmetic comparison remains
undischarged.
-/

set_option autoImplicit false

namespace QcrSeedTraceTableNSeal

open QcrSeedTraceST QcrSeedTraceTableN QcrSeedTraceCert28 QcrSeedSpecialization
open QcrMonomials QcrPfaffianSeed QcrCurveIncidence
open scoped BigOperators Matrix

private def smartAdd : Expr → Expr → Expr
  | .num 0, b => b
  | a, .num 0 => a
  | .num a, .num b => .num (a + b)
  | a, b => a + b

private theorem smartAdd_denote (a b : Expr) :
    Expr.denote (smartAdd a b) = Expr.denote a + Expr.denote b := by
  fun_cases smartAdd a b <;> simp [Expr.denote, Nat.cast_add]

private def smartMul : Expr → Expr → Expr
  | .num 0, _ => 0
  | _, .num 0 => 0
  | .num 1, b => b
  | a, .num 1 => a
  | .num a, .num b => .num (a * b)
  | a, b => a * b

private theorem smartMul_denote (a b : Expr) :
    Expr.denote (smartMul a b) = Expr.denote a * Expr.denote b := by
  fun_cases smartMul a b <;> simp [Expr.denote, Nat.cast_mul]

private def smartNeg : Expr → Expr
  | .num 0 => 0
  | .neg a => a
  | a => -a

private theorem smartNeg_denote (a : Expr) :
    Expr.denote (smartNeg a) = -Expr.denote a := by
  fun_cases smartNeg a <;> simp [Expr.denote]

private def smartPow : Expr → ℕ → Expr
  | _, 0 => 1
  | a, 1 => a
  | .num 0, _ + 2 => 0
  | .num 1, _ + 2 => 1
  | a, n => a ^ n

private theorem smartPow_denote (a : Expr) (n : ℕ) :
    Expr.denote (smartPow a n) = Expr.denote a ^ n := by
  fun_cases smartPow a n <;> simp [Expr.denote]

private def normalizeExpr : Expr → Expr
  | .num n => .num n
  | .var i => .var i
  | .add a b => smartAdd (normalizeExpr a) (normalizeExpr b)
  | .mul a b => smartMul (normalizeExpr a) (normalizeExpr b)
  | .neg a => smartNeg (normalizeExpr a)
  | .pow a n => smartPow (normalizeExpr a) n

private theorem normalizeExpr_denote (e : Expr) :
    Expr.denote (normalizeExpr e) = Expr.denote e := by
  induction e with
  | num n => rfl
  | var i => rfl
  | add a b ha hb => exact (smartAdd_denote _ _).trans (congrArg₂ (· + ·) ha hb)
  | mul a b ha hb => exact (smartMul_denote _ _).trans (congrArg₂ (· * ·) ha hb)
  | neg a ha => exact (smartNeg_denote _).trans (congrArg Neg.neg ha)
  | pow a n ha => exact (smartPow_denote _ _).trans (congrArg (· ^ n) ha)

private def sumExpr : List Expr → Expr
  | [] => 0
  | e :: es => smartAdd e (sumExpr es)

private theorem sumExpr_denote (es : List Expr) :
    Expr.denote (sumExpr es) = (es.map Expr.denote).sum := by
  induction es with
  | nil => exact Expr.denote_zero
  | cons e es ih => simp only [sumExpr, smartAdd_denote, List.map_cons, List.sum_cons, ih]

private def prodExpr : List Expr → Expr
  | [] => 1
  | e :: es => smartMul e (prodExpr es)

private theorem prodExpr_denote (es : List Expr) :
    Expr.denote (prodExpr es) = (es.map Expr.denote).prod := by
  induction es with
  | nil => exact Expr.denote_one
  | cons e es ih => simp only [prodExpr, smartMul_denote, List.map_cons, List.prod_cons, ih]

private def monomialExpr (a : Fin 6 → ℕ) : Expr :=
  prodExpr (List.ofFn (fun i : Fin 6 ↦ smartPow (.var i) (a i)))

private theorem monomialExpr_denote (a : Fin 6 → ℕ) :
    Expr.denote (monomialExpr a) = MvPolynomial.monomial (toExp a) (1 : SeedField) := by
  simp only [monomialExpr, prodExpr_denote, List.map_ofFn, List.prod_ofFn,
    Function.comp_def, smartPow_denote, Expr.denote_var, monomial_toExp]

private def sparseExpr (p : Sparse6) : Expr :=
  sumExpr (p.map (fun t ↦ Expr.num t.2 *
    monomialExpr (fun i ↦ (t.1 + 1).factorization (coordinatePrime i))))

private theorem sparseExpr_denote (p : Sparse6) : Expr.denote (sparseExpr p) = sparsePoly6 p := by
  simp only [sparseExpr, sumExpr_denote, List.map_map, Function.comp_def,
    Expr.denote_mul, Expr.denote_num, monomialExpr_denote,
    MvPolynomial.C_mul_monomial, mul_one, sparsePoly6, toExp, exp6]

private def lift0Expr (i : Fin 6) : Expr :=
  sparseExpr (![l0_6, l0_7, l0_8, l0_9, l0_10, l0_11] i)

private def lift1Expr (i : Fin 6) : Expr :=
  sparseExpr (![l1_6, l1_7, l1_8, l1_9, l1_10, l1_11] i)

private theorem lift0Expr_denote (i : Fin 6) : Expr.denote (lift0Expr i) = hyperplaneLift0 i := by
  fin_cases i <;> exact sparseExpr_denote _

private theorem lift1Expr_denote (i : Fin 6) : Expr.denote (lift1Expr i) = hyperplaneLift1 i := by
  fin_cases i <;> exact sparseExpr_denote _

/-- Mixed syntax is used only to obtain the parameter derivatives structurally. -/
private inductive Mixed where
  | num : ℕ → Mixed
  | var : SeedVariable → Mixed
  | add : Mixed → Mixed → Mixed
  | mul : Mixed → Mixed → Mixed
  | neg : Mixed → Mixed
  | pow : Mixed → ℕ → Mixed

private instance (n : ℕ) : OfNat Mixed n := ⟨.num n⟩
private instance : Add Mixed := ⟨.add⟩
private instance : Mul Mixed := ⟨.mul⟩
private instance : Neg Mixed := ⟨.neg⟩
private instance : Sub Mixed := ⟨fun a b ↦ .add a (.neg b)⟩
private instance : Pow Mixed ℕ := ⟨.pow⟩

private noncomputable def Mixed.denote : Mixed → MvPolynomial SeedVariable ℤ
  | .num n => MvPolynomial.C (n : ℤ)
  | .var i => MvPolynomial.X i
  | .add a b => a.denote + b.denote
  | .mul a b => a.denote * b.denote
  | .neg a => -a.denote
  | .pow a n => a.denote ^ n

@[simp] private theorem Mixed.denote_pow (a : Mixed) (n : ℕ) :
    (a ^ n).denote = a.denote ^ n := rfl

private def Mixed.deriv (i : SeedVariable) : Mixed → Mixed
  | .num _ => 0
  | .var j => if i = j then 1 else 0
  | .add a b => a.deriv i + b.deriv i
  | .mul a b => a.deriv i * b + a * b.deriv i
  | .neg a => -(a.deriv i)
  | .pow a n => .num n * a ^ (n - 1) * a.deriv i

private theorem Mixed.deriv_denote (e : Mixed) (i : SeedVariable) :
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

private def Mixed.specialize : Mixed → Expr
  | .num n => .num n
  | .var (.inl i) => .var i
  | .var (.inr j) =>
      integerExpr (tinySeedZ j)
  | .add a b => a.specialize + b.specialize
  | .mul a b => a.specialize * b.specialize
  | .neg a => -a.specialize
  | .pow a n => a.specialize ^ n

private noncomputable def specializeMap : MvPolynomial SeedVariable ℤ →+* QcrSeedTraceST.P :=
  (MvPolynomial.map seedBaseEval).comp (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42)).toRingHom

private theorem Mixed.specialize_denote (e : Mixed) :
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

private def mixedCurve : Fin 6 → Mixed :=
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

private theorem mixedCurve_denote (j : Fin 6) :
    (mixedCurve j).denote = universalCurveEquation j := by
  apply (MvPolynomial.sumAlgEquiv ℤ (Fin 6) (Fin 42)).injective
  change flattenMixed (mixedCurve j) = _
  fin_cases j <;>
    simp [mixedCurve, mixedB_flat, universalCurveEquation,
      QcrCurveIncidence.curveGenerators, pf5, familyQ, qMap, d0, d1]

private def parameterGradientExpr (k : Fin 4) (j : Fin 42) : Expr :=
  ((mixedCurve (Fin.natAdd 2 k)).deriv (.inr j)).specialize

private theorem parameterGradientExpr_denote (k : Fin 4) (j : Fin 42) :
    Expr.denote (parameterGradientExpr k j) = parameterGradient k j := by
  rw [parameterGradientExpr, Mixed.specialize_denote, Mixed.deriv_denote, mixedCurve_denote]
  rfl

private def spatialGradientExpr (k : Fin 4) : Expr :=
  Expr.deriv 0 (signedCurveExpr (Fin.natAdd 2 k))

private theorem spatialGradientExpr_denote (k : Fin 4) :
    Expr.denote (spatialGradientExpr k) = MvPolynomial.pderiv 0
      (QcrCurveIncidence.curveGenerators QcrSeedBindingConcrete.seedB6
        QcrSeedBindingConcrete.seedQ6 (Fin.natAdd 2 k)) := by
  rw [spatialGradientExpr, Expr.denote_deriv, signedCurveExpr_sound]

private def directionExpr (i : Fin 3) (j : Fin 42) : Expr :=
  .num (if i = 0 then (QcrSeedTrace.v1 j).val else
    if i = 1 then (QcrSeedTrace.v2 j).val else 0)

private theorem directionExpr_denote (i : Fin 3) (j : Fin 42) :
    Expr.denote (directionExpr i j) = MvPolynomial.C (seedKnownDirection i j) := by
  fin_cases i <;> simp [directionExpr, seedKnownDirection]

private def rawRhsExpr (i : Fin 3) (k : Fin 4) : Expr :=
  -sumExpr (List.ofFn (fun j : Fin 42 ↦ parameterGradientExpr k j * directionExpr i j)) -
    spatialGradientExpr k * (if i = 2 then 1 else 0)

private def rhsExprTable : List.Vector (List.Vector Expr 4) 3 :=
  List.Vector.ofFn (fun i ↦ List.Vector.ofFn (fun k ↦ normalizeExpr (rawRhsExpr i k)))

private def rhsExpr (i : Fin 3) (k : Fin 4) : Expr := (rhsExprTable.get i).get k

private theorem rhsExpr_denote (i : Fin 3) (k : Fin 4) :
    Expr.denote (rhsExpr i k) = rhsPolynomial i k := by
  by_cases h : i = 2 <;>
    simp only [rhsExpr, rhsExprTable, List.Vector.get_ofFn, normalizeExpr_denote,
      rawRhsExpr, rhsPolynomial, Expr.denote_sub, Expr.denote_neg,
      sumExpr_denote, List.map_ofFn, List.sum_ofFn, Function.comp_def,
      Expr.denote_mul, parameterGradientExpr_denote, directionExpr_denote,
      spatialGradientExpr_denote, h, ↓reduceIte, Expr.denote_one, Expr.denote_zero]

private def finSumExpr (n : ℕ) (f : Fin n → Expr) : Expr := sumExpr (List.ofFn f)

private theorem finSumExpr_denote (n : ℕ) (f : Fin n → Expr) :
    Expr.denote (finSumExpr n f) = ∑ i, Expr.denote (f i) := by
  simp only [finSumExpr, sumExpr_denote, List.map_ofFn, List.sum_ofFn, Function.comp_def]

private def jacobianExprTable : List.Vector (List.Vector Expr 4) 4 :=
  List.Vector.ofFn (fun i ↦ List.Vector.ofFn (fun j ↦ normalizeExpr (seedJacobianExpr i j)))

private def jacobianExpr (i j : Fin 4) : Expr := (jacobianExprTable.get i).get j

private theorem jacobianExpr_denote (i j : Fin 4) :
    Expr.denote (jacobianExpr i j) = seedJacobianPolynomialMatrix i j := by
  simp only [jacobianExpr, jacobianExprTable, List.Vector.get_ofFn,
    normalizeExpr_denote, seedJacobianExpr_sound]

private def detExpr : (n : ℕ) → (Fin n → Fin n → Expr) → Expr
  | 0, _ => 1
  | n + 1, M => finSumExpr (n + 1) (fun j ↦
      smartMul (smartMul (normalizeExpr ((-1 : Expr) ^ j.val)) (M 0 j))
        (detExpr n (fun a b ↦ M a.succ (j.succAbove b))))

private theorem detExpr_denote (n : ℕ) (M : Fin n → Fin n → Expr) :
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

private def adjugateExpr (i j : Fin 4) : Expr :=
  (-1 : Expr) ^ (j.val + i.val) *
    detExpr 3 (fun a b ↦ jacobianExpr (j.succAbove a) (i.succAbove b))

private theorem adjugateExpr_denote (i j : Fin 4) :
    Expr.denote (adjugateExpr i j) = seedJacobianPolynomialMatrix.adjugate i j := by
  simp only [adjugateExpr, Expr.denote_mul, Expr.denote_pow, Expr.denote_neg,
    Expr.denote_one, detExpr_denote, jacobianExpr_denote,
    Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.submatrix]

private def chartTangentExpr (i : Fin 3) (j : Fin 4) : Expr :=
  finSumExpr 4 (fun k ↦ adjugateExpr j k * rhsExpr i k)

private theorem chartTangentExpr_denote (i : Fin 3) (j : Fin 4) :
    Expr.denote (chartTangentExpr i j) = chartTangentPolynomial i j := by
  simp only [chartTangentExpr, finSumExpr_denote, Expr.denote_mul,
    adjugateExpr_denote, rhsExpr_denote, chartTangentPolynomial, Matrix.mulVec, dotProduct]

private def rawTangentExpr (i : Fin 3) : Fin 6 → Expr :=
  ![detExpr 4 jacobianExpr * (if i = 2 then 1 else 0) -
      chartTangentExpr i 0 - chartTangentExpr i 2,
    -chartTangentExpr i 1 - chartTangentExpr i 3,
    chartTangentExpr i 0, chartTangentExpr i 1, chartTangentExpr i 2, chartTangentExpr i 3]

private theorem rawTangentExpr_denote (i : Fin 3) (j : Fin 6) :
    Expr.denote (rawTangentExpr i j) = tangentPolynomial i j := by
  fin_cases j <;> by_cases h : i = 2 <;>
    simp only [rawTangentExpr, tangentPolynomial, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Expr.denote_sub, Expr.denote_neg, Expr.denote_mul, chartTangentExpr_denote,
      detExpr_denote, jacobianExpr_denote, h, ↓reduceIte, Expr.denote_one, Expr.denote_zero] <;> rfl

private def tangentExprTable : List.Vector (List.Vector Expr 6) 3 :=
  List.Vector.ofFn (fun i ↦ List.Vector.ofFn (fun j ↦ normalizeExpr (rawTangentExpr i j)))

private def tangentExpr (i : Fin 3) (j : Fin 6) : Expr := (tangentExprTable.get i).get j

private theorem tangentExpr_denote (i : Fin 3) (j : Fin 6) :
    Expr.denote (tangentExpr i j) = tangentPolynomial i j := by
  simp only [tangentExpr, tangentExprTable, List.Vector.get_ofFn,
    normalizeExpr_denote, rawTangentExpr_denote]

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

private def orbitExpr : Expr := .var 0 ^ 3 * .var 3 ^ 3

private theorem orbitExpr_denote :
    Expr.denote orbitExpr = orbitPoly SeedField (B6 ⟨28, by decide⟩) := by
  have hs : orbitFinset (B6 ⟨28, by decide⟩) = {B6 ⟨28, by decide⟩} := by decide +kernel
  rw [orbitPoly, hs, Finset.sum_singleton, monomial_toExp]
  simp [orbitExpr, B6, Fin.prod_univ_succ]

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
