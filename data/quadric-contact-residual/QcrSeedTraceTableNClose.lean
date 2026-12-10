import Proposal.QcrSeedTraceTableN

/-!
# Packed arithmetic for the index-28 numerator comparison

The interpreter and the geometric closing implication are proved here.
Supplying numerator syntax and proving its concrete `numeratorCheck` remain open.
-/

set_option autoImplicit false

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
