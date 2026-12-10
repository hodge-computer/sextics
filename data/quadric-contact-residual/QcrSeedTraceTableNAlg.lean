import Proposal.QcrSeedTraceTableNEval

/-!
# The cyclic scalar algebra for the index-28 numerator

The product is computed through 79 generator actions and agrees with the
polynomial representation. The numerical determinant comparisons and the
unconditional numerator identification are not established in this module.
-/

set_option autoImplicit false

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
