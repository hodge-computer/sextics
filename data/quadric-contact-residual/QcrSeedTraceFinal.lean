import Proposal.QcrSeedTraceBinding
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Nilpotent.Lemmas

set_option autoImplicit false

/-!
The projection fiber at `t = 0` has an explicitly certified separable monogenic
presentation of degree eighty. Its nondegenerate trace pairing certifies the
seed projection discriminant. The reciprocal generic-fiber equivalence then
transports multiplication traces, polynomial descent, and the differential
coordinate factor to the frozen generic fiber.
-/

namespace QcrSeedTraceFinal

open QcrPfaffianSeed QcrPfaffianFamily QcrCurveIncidence QcrTraceForm
open QcrTraceFormInstance QcrSeedBindingConcrete QcrSeedSpecialization QcrSeedTraceBinding
open HodgeComputer.CechDeRham
open scoped BigOperators TensorProduct

attribute [local instance 50] Semifield.toCommSemiring IsOrderedCancelAddMonoid.toIsCancelAdd

/-- Dense coefficient lists provide executable certificates over the seed field. -/
abbrev Dense := List ℕ

def denseAdd : Dense → Dense → Dense
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => ((a + b) % 109) :: denseAdd p q

def denseNeg (p : Dense) : Dense := p.map (fun a : ℕ ↦ (-(a : ZMod 109)).val)

def denseScale (a : ℕ) (p : Dense) : Dense := p.map (fun b ↦ a * b % 109)

def denseMul : Dense → Dense → Dense
  | [], _ => []
  | a :: p, q => denseAdd (denseScale a q) (0 :: denseMul p q)

noncomputable def densePoly : Dense → Polynomial (ZMod 109)
  | [] => 0
  | a :: p => Polynomial.C (a : ZMod 109) + Polynomial.X * densePoly p

theorem densePoly_add (p q : Dense) :
    densePoly (denseAdd p q) = densePoly p + densePoly q := by
  induction p generalizing q with
  | nil => simp [denseAdd, densePoly]
  | cons a p ih =>
    cases q with
    | nil => simp [denseAdd, densePoly]
    | cons b q =>
      simp only [denseAdd, densePoly, ih, ZMod.natCast_mod, Nat.cast_add, map_add]
      ring

theorem densePoly_scale (a : ℕ) (p : Dense) :
    densePoly (denseScale a p) = Polynomial.C (a : ZMod 109) * densePoly p := by
  induction p with
  | nil => simp [denseScale, densePoly]
  | cons b p ih =>
    simp only [denseScale, List.map_cons, densePoly, ZMod.natCast_mod, Nat.cast_mul, map_mul]
    change Polynomial.C (a : ZMod 109) * Polynomial.C (b : ZMod 109) + Polynomial.X * densePoly (denseScale a p) = _
    rw [ih]
    ring

theorem densePoly_mul (p q : Dense) :
    densePoly (denseMul p q) = densePoly p * densePoly q := by
  induction p with
  | nil => simp [denseMul, densePoly]
  | cons a p ih =>
    rw [denseMul, densePoly_add, densePoly_scale, densePoly, densePoly, ih]
    simp only [Nat.cast_zero, map_zero, zero_add]
    ring

theorem densePoly_neg (p : Dense) : densePoly (denseNeg p) = -densePoly p := by
  induction p with
  | nil => simp [denseNeg, densePoly]
  | cons a p ih =>
    simp only [denseNeg, List.map_cons, densePoly, ZMod.natCast_zmod_val, map_neg]
    change -Polynomial.C (a : ZMod 109) + Polynomial.X * densePoly (denseNeg p) = _
    rw [ih]
    ring

def denseCheckZero (p : Dense) : Bool := p.all (fun a ↦ a == 0)

theorem denseCheckZero_sound (p : Dense) (h : denseCheckZero p = true) : densePoly p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [denseCheckZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [densePoly, h.1, Nat.cast_zero, map_zero, ih h.2, mul_zero, add_zero]

def denseDerivative : Dense → Dense
  | [] => []
  | _ :: p => denseAdd p (0 :: denseDerivative p)

theorem densePoly_derivative (p : Dense) :
    densePoly (denseDerivative p) = Polynomial.derivative (densePoly p) := by
  induction p with
  | nil => simp [denseDerivative, densePoly]
  | cons a p ih =>
    simp only [denseDerivative, densePoly_add, densePoly, ih, Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X,
      Nat.cast_zero, map_zero, zero_add, one_mul]

theorem densePoly_append_one_monic (p : Dense) : (densePoly (p ++ [1])).Monic := by
  induction p with
  | nil => simp [densePoly]
  | cons a p ih =>
    change (Polynomial.C (a : ZMod 109) + Polynomial.X * densePoly (p ++ [1])).Monic
    apply (Polynomial.monic_X.mul ih).add_of_right
    apply lt_of_le_of_lt Polynomial.degree_C_le
    rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X.mul ih).ne_zero,
      Polynomial.natDegree_X_mul ih.ne_zero]
    exact_mod_cast Nat.zero_lt_succ _

theorem densePoly_append_one_natDegree (p : Dense) :
    (densePoly (p ++ [1])).natDegree = p.length := by
  induction p with
  | nil => simp [densePoly]
  | cons a p ih =>
    change (Polynomial.C (a : ZMod 109) + Polynomial.X * densePoly (p ++ [1])).natDegree = p.length + 1
    rw [Polynomial.natDegree_C_add,
      Polynomial.natDegree_X_mul (densePoly_append_one_monic p).ne_zero, ih]

def denseShift (n : ℕ) (p : Dense) : Dense := List.replicate n 0 ++ p

theorem densePoly_append (p q : Dense) :
    densePoly (p ++ q) = densePoly p + Polynomial.X ^ p.length * densePoly q := by
  induction p with
  | nil => simp [densePoly]
  | cons a p ih =>
    simp only [List.cons_append, densePoly, ih, List.length_cons, pow_succ]
    ring

theorem densePoly_shift (n : ℕ) (p : Dense) :
    densePoly (denseShift n p) = Polynomial.X ^ n * densePoly p := by
  induction n with
  | zero => simp [denseShift]
  | succ n ih =>
    change Polynomial.C 0 + Polynomial.X * densePoly (denseShift n p) = _
    rw [map_zero, zero_add, ih, pow_succ]
    ring

theorem densePoly_split (p : Dense) (n : ℕ) (hn : n ≤ p.length) :
    densePoly p = densePoly (p.take n) + Polynomial.X ^ n * densePoly (p.drop n) := by
  have h := densePoly_append (p.take n) (p.drop n)
  simpa only [List.take_append_drop, List.length_take, Nat.min_eq_left hn] using h

/-- Karatsuba multiplication with a fixed recursion budget and an exact fallback. -/
def denseMulFast : ℕ → Dense → Dense → Dense
  | 0, p, q => denseMul p q
  | fuel + 1, p, q =>
    if min p.length q.length ≤ 16 then denseMul p q else
      let n := min p.length q.length / 2
      let a := p.take n
      let b := p.drop n
      let c := q.take n
      let d := q.drop n
      let ac := denseMulFast fuel a c
      let bd := denseMulFast fuel b d
      let mid := denseMulFast fuel (denseAdd a b) (denseAdd c d)
      denseAdd ac (denseAdd
        (denseShift n (denseAdd mid (denseNeg (denseAdd ac bd))))
        (denseShift (n + n) bd))

theorem densePoly_mulFast (fuel : ℕ) (p q : Dense) :
    densePoly (denseMulFast fuel p q) = densePoly p * densePoly q := by
  induction fuel generalizing p q with
  | zero => exact densePoly_mul p q
  | succ fuel ih =>
    simp only [denseMulFast]
    split
    · exact densePoly_mul p q
    · simp only [densePoly_add, densePoly_shift, densePoly_neg, ih]
      have hp : min p.length q.length / 2 ≤ p.length :=
        (Nat.div_le_self _ _).trans (min_le_left _ _)
      have hq : min p.length q.length / 2 ≤ q.length :=
        (Nat.div_le_self _ _).trans (min_le_right _ _)
      rw [densePoly_split p _ hp, densePoly_split q _ hq, pow_add]
      ring

private def unpack109 : ℕ → ℕ → Dense
  | 0, _ => []
  | n + 1, x => (x % 109) :: unpack109 n (x / 109)

private theorem unpack109_length (n x : ℕ) : (unpack109 n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [unpack109, ih]

private theorem unpack109_append_one (n x : ℕ) (hx : x < 109 ^ n) :
    unpack109 n x ++ [1] = unpack109 (n + 1) (x + 109 ^ n) := by
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := Nat.lt_one_iff.mp hx
    subst hx0; rfl
  | succ n ih =>
    have hdiv : x / 109 < 109 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 109)]
      simpa [pow_succ] using hx
    have hpow : 109 ^ (n + 1) = 109 ^ n * 109 := pow_succ 109 n
    show (x % 109) :: (unpack109 n (x / 109) ++ [1]) =
      ((x + 109 ^ (n + 1)) % 109) :: unpack109 (n + 1) ((x + 109 ^ (n + 1)) / 109)
    rw [hpow, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by decide : 0 < 109),
      ih (x / 109) hdiv]

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (fun i => i.elim0)))

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (fun i => i.elim0))))

private theorem fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i : Fin 5, P i :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4 (fun i => i.elim0)))))

private theorem fin5_lt_cases {P : Fin 5 → Fin 5 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4)
    (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4)
    (h23 : P 2 3) (h24 : P 2 4) (h34 : P 3 4) :
    ∀ i j : Fin 5, i < j → P i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals assumption

private theorem vec5_forall {α : Type*} {P : α → Prop} {a0 a1 a2 a3 a4 : α}
    (h0 : P a0) (h1 : P a1) (h2 : P a2) (h3 : P a3) (h4 : P a4) :
    ∀ i : Fin 5, P (![a0, a1, a2, a3, a4] i) :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4 (fun i => i.elim0)))))

private theorem vec6_forall {α : Type*} {P : α → Prop} {a0 a1 a2 a3 a4 a5 : α}
    (h0 : P a0) (h1 : P a1) (h2 : P a2) (h3 : P a3) (h4 : P a4) (h5 : P a5) :
    ∀ i : Fin 6, P (![a0, a1, a2, a3, a4, a5] i) :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4 (Fin.cases h5 (fun i => i.elim0))))))

private theorem mat5_forall {α : Type*} {P : α → Prop} {r0 r1 r2 r3 r4 : Fin 5 → α}
    (h0 : ∀ j, P (r0 j)) (h1 : ∀ j, P (r1 j)) (h2 : ∀ j, P (r2 j))
    (h3 : ∀ j, P (r3 j)) (h4 : ∀ j, P (r4 j)) :
    ∀ i j : Fin 5, P (![r0, r1, r2, r3, r4] i j) :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4 (fun i => i.elim0)))))

private theorem vec3_forall2 {α β : Type*} {P : α → β → Prop}
    {a0 a1 a2 : α} {b0 b1 b2 : β}
    (h0 : P a0 b0) (h1 : P a1 b1) (h2 : P a2 b2) :
    ∀ i : Fin 3, P (![a0, a1, a2] i) (![b0, b1, b2] i) :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (fun i => i.elim0)))

private theorem vec4_forall2 {α β : Type*} {P : α → β → Prop}
    {a0 a1 a2 a3 : α} {b0 b1 b2 b3 : β}
    (h0 : P a0 b0) (h1 : P a1 b1) (h2 : P a2 b2) (h3 : P a3 b3) :
    ∀ i : Fin 4, P (![a0, a1, a2, a3] i) (![b0, b1, b2, b3] i) :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (fun i => i.elim0))))

private theorem vec5_forall2 {α β : Type*} {P : α → β → Prop}
    {a0 a1 a2 a3 a4 : α} {b0 b1 b2 b3 b4 : β}
    (h0 : P a0 b0) (h1 : P a1 b1) (h2 : P a2 b2) (h3 : P a3 b3) (h4 : P a4 b4) :
    ∀ i : Fin 5, P (![a0, a1, a2, a3, a4] i) (![b0, b1, b2, b3, b4] i) :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4 (fun i => i.elim0)))))

private theorem vec6_forall2 {α β : Type*} {P : α → β → Prop}
    {a0 a1 a2 a3 a4 a5 : α} {b0 b1 b2 b3 b4 b5 : β}
    (h0 : P a0 b0) (h1 : P a1 b1) (h2 : P a2 b2) (h3 : P a3 b3) (h4 : P a4 b4) (h5 : P a5 b5) :
    ∀ i : Fin 6, P (![a0, a1, a2, a3, a4, a5] i) (![b0, b1, b2, b3, b4, b5] i) :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4 (Fin.cases h5 (fun i => i.elim0))))))

private theorem mat6_forall2 {α β : Type*} {P : α → β → Prop}
    {r0 r1 r2 r3 r4 r5 : Fin 6 → α} {s0 s1 s2 s3 s4 s5 : Fin 6 → β}
    (h0 : ∀ j, P (r0 j) (s0 j)) (h1 : ∀ j, P (r1 j) (s1 j))
    (h2 : ∀ j, P (r2 j) (s2 j)) (h3 : ∀ j, P (r3 j) (s3 j))
    (h4 : ∀ j, P (r4 j) (s4 j)) (h5 : ∀ j, P (r5 j) (s5 j)) :
    ∀ i j : Fin 6, P (![r0, r1, r2, r3, r4, r5] i j) (![s0, s1, s2, s3, s4, s5] i j) :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4 (Fin.cases h5 (fun i => i.elim0))))))

private theorem vec5_0n {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 0 = a := rfl
private theorem vec5_1n {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 1 = b := rfl
private theorem vec5_2n {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 2 = c := rfl
private theorem vec5_3n {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 3 = d := rfl
private theorem vec5_4n {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 4 = e := rfl

private def allLt109 (p : Dense) : Prop := ∀ a ∈ p, a < 109

private theorem allLt109_nil : allLt109 [] := fun _ h => nomatch h

private theorem allLt109_cons {a : ℕ} {p : Dense} (ha : a < 109) (hp : allLt109 p) :
    allLt109 (a :: p) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact hp b hb

private theorem allLt109_append {p q : Dense} (hp : allLt109 p) (hq : allLt109 q) :
    allLt109 (p ++ q) := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact hp b h
  · exact hq b h

private theorem allLt109_unpack109 (n x : ℕ) : allLt109 (unpack109 n x) := by
  induction n generalizing x with
  | zero => exact allLt109_nil
  | succ n ih => exact allLt109_cons (Nat.mod_lt x (by decide)) (ih (x / 109))

private theorem allLt109_add {p q : Dense} (hp : allLt109 p) (hq : allLt109 q) :
    allLt109 (denseAdd p q) := by
  induction p generalizing q with
  | nil => exact hq
  | cons a p ih =>
    cases q with
    | nil => exact hp
    | cons b q =>
      exact allLt109_cons (Nat.mod_lt _ (by decide))
        (ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
          (fun x hx => hq x (List.mem_cons_of_mem _ hx)))

private theorem allLt109_neg (p : Dense) : allLt109 (denseNeg p) := by
  intro b hb
  rcases List.mem_map.mp hb with ⟨a, _, rfl⟩
  exact ZMod.val_lt _

private theorem allLt109_scale (a : ℕ) (p : Dense) : allLt109 (denseScale a p) := by
  intro b hb
  rcases List.mem_map.mp hb with ⟨c, _, rfl⟩
  exact Nat.mod_lt _ (by decide)

private theorem allLt109_mul (p q : Dense) : allLt109 (denseMul p q) := by
  induction p with
  | nil => exact allLt109_nil
  | cons a p ih =>
    exact allLt109_add (allLt109_scale a q) (allLt109_cons (by decide) ih)

private theorem allLt109_shift (n : ℕ) {p : Dense} (hp : allLt109 p) :
    allLt109 (denseShift n p) := by
  apply allLt109_append _ hp
  intro b hb
  rw [List.mem_replicate] at hb
  rw [hb.2]; decide

private theorem allLt109_mulFast (fuel : ℕ) {p q : Dense} (hp : allLt109 p) (hq : allLt109 q) :
    allLt109 (denseMulFast fuel p q) := by
  induction fuel generalizing p q with
  | zero => exact allLt109_mul p q
  | succ fuel ih =>
    simp only [denseMulFast]
    split
    · exact allLt109_mul p q
    · set n := min p.length q.length / 2
      have ha : allLt109 (p.take n) := fun x hx => hp x (List.mem_of_mem_take hx)
      have hb : allLt109 (p.drop n) := fun x hx => hp x (List.mem_of_mem_drop hx)
      have hc : allLt109 (q.take n) := fun x hx => hq x (List.mem_of_mem_take hx)
      have hd : allLt109 (q.drop n) := fun x hx => hq x (List.mem_of_mem_drop hx)
      have hac := ih ha hc
      have hbd := ih hb hd
      have hmid := ih (allLt109_add ha hb) (allLt109_add hc hd)
      exact allLt109_add hac (allLt109_add
        (allLt109_shift n (allLt109_add hmid (allLt109_neg _)))
        (allLt109_shift (n + n) hbd))

private theorem allLt109_derivative {p : Dense} (hp : allLt109 p) :
    allLt109 (denseDerivative p) := by
  induction p with
  | nil => exact allLt109_nil
  | cons a p ih =>
    have hp' : allLt109 p := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    exact allLt109_add hp' (allLt109_cons (by decide) (ih hp'))

private theorem denseCheckZero_of_densePoly_eq_zero {p : Dense}
    (hlt : allLt109 p) (h0 : densePoly p = 0) : denseCheckZero p = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha : a < 109 := hlt a List.mem_cons_self
    have hp : allLt109 p := fun b hb => hlt b (List.mem_cons_of_mem a hb)
    have hcoeff : (a : ZMod 109) = 0 := by
      have h := congrArg (fun f : Polynomial (ZMod 109) => f.coeff 0) h0
      simpa [densePoly] using h
    have ha0 : a = 0 := by
      have h := congrArg ZMod.val hcoeff
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha] using h
    subst ha0
    have hp0 : densePoly p = 0 := by
      rw [densePoly, Nat.cast_zero, map_zero, zero_add] at h0
      exact mul_left_cancel₀ Polynomial.X_ne_zero (h0.trans (mul_zero _).symm)
    rw [denseCheckZero, List.all_cons, beq_self_eq_true, Bool.true_and]
    exact ih hp hp0

private noncomputable def densePolyNat : Dense → Polynomial ℕ
  | [] => 0
  | a :: p => Polynomial.C a + Polynomial.X * densePolyNat p

private theorem densePolyNat_map (p : Dense) :
    (densePolyNat p).map (Nat.castRingHom (ZMod 109)) = densePoly p := by
  induction p with
  | nil => simp [densePolyNat, densePoly]
  | cons a p ih =>
    simp [densePolyNat, densePoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, ih]

private theorem densePolyNat_coeff_zero_of_ge (p : Dense) (i : ℕ) (hi : p.length ≤ i) :
    (densePolyNat p).coeff i = 0 := by
  induction p generalizing i with
  | nil => simp [densePolyNat]
  | cons a p ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hi
      simp [densePolyNat, Polynomial.coeff_X_mul, ih i hi]

private theorem densePolyNat_coeff_lt (p : Dense) (M : ℕ) (hM : 0 < M) (h : ∀ a ∈ p, a < M) (i : ℕ) :
    (densePolyNat p).coeff i < M := by
  induction p generalizing i with
  | nil => simpa [densePolyNat] using hM
  | cons a p ih =>
    cases i with
    | zero => simpa [densePolyNat] using h a List.mem_cons_self
    | succ i =>
      simp only [densePolyNat, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul]
      exact ih (fun b hb => h b (List.mem_cons_of_mem a hb)) i

private noncomputable def kronBase : ℕ := 4294967296

private noncomputable def packKron : Dense → ℕ
  | [] => 0
  | a :: p => a + kronBase * packKron p

private noncomputable def packFrom109 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 109 + kronBase * packFrom109 n (x / 109)

private noncomputable def packDerivFrom109 : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 0
  | idx, n + 1, x => idx * (x % 109) + kronBase * packDerivFrom109 (idx + 1) n (x / 109)

private theorem packKron_eq_eval (p : Dense) : packKron p = (densePolyNat p).eval kronBase := by
  induction p with
  | nil => simp [packKron, densePolyNat]
  | cons a p ih =>
    simp [packKron, densePolyNat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, ih]

private theorem packFrom109_eq (n x : ℕ) :
    packFrom109 n x = (densePolyNat (unpack109 n x)).eval kronBase := by
  rw [← packKron_eq_eval]
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [packFrom109, unpack109, packKron, ih]

private theorem packDerivFrom109_aux (idx n x : ℕ) :
    packDerivFrom109 idx n x =
      idx * (densePolyNat (unpack109 n x)).eval kronBase +
        kronBase * (densePolyNat (unpack109 n x)).derivative.eval kronBase := by
  induction n generalizing idx x with
  | zero => simp [packDerivFrom109, unpack109, densePolyNat]
  | succ n ih =>
    rw [packDerivFrom109, ih (idx + 1) (x / 109)]
    simp only [unpack109, densePolyNat, Polynomial.derivative_add, Polynomial.derivative_C,
      Polynomial.derivative_mul, Polynomial.derivative_X, zero_add, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

private theorem packDerivFrom109_eq (n x : ℕ) :
    packDerivFrom109 1 n (x / 109) =
      (densePolyNat (unpack109 (n + 1) x)).derivative.eval kronBase := by
  rw [packDerivFrom109_aux]
  simp only [unpack109, densePolyNat, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_mul, Polynomial.derivative_X, zero_add, one_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]

private noncomputable def checkEqMod109 : ℕ → ℕ → ℕ → Bool
  | 0, a, b => a == 0 && b == 0
  | k + 1, a, b => ((a % kronBase) % 109 == (b % kronBase) % 109) &&
      checkEqMod109 k (a / kronBase) (b / kronBase)

private theorem checkEqMod109_sound :
    ∀ (k : ℕ) (P Q : Polynomial ℕ),
      (∀ i, P.coeff i < kronBase) →
      (∀ i, Q.coeff i < kronBase) →
      checkEqMod109 k (P.eval kronBase) (Q.eval kronBase) = true →
      P.map (Nat.castRingHom (ZMod 109)) = Q.map (Nat.castRingHom (ZMod 109)) := by
  intro k
  induction k with
  | zero =>
    intro P Q _ _ h
    simp only [checkEqMod109, Bool.and_eq_true, beq_iff_eq] at h
    have eval_eq_zero : ∀ (R : Polynomial ℕ), R.eval kronBase = 0 → R = 0 := by
      intro R hR
      ext i
      by_contra hi
      have hpos : 0 < R.coeff i := Nat.pos_of_ne_zero hi
      have hlt : i < R.natDegree + 1 :=
        Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hi)
      have hge : R.coeff i * kronBase ^ i ≤ R.eval kronBase := by
        rw [Polynomial.eval_eq_sum_range]
        exact Finset.single_le_sum (f := fun j => R.coeff j * kronBase ^ j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
      have : 0 < R.coeff i * kronBase ^ i :=
        Nat.mul_pos hpos (pow_pos (by decide : 0 < kronBase) i)
      omega
    rw [eval_eq_zero P h.1, eval_eq_zero Q h.2]
  | succ k ih =>
    intro P Q hP hQ h
    simp only [checkEqMod109, Bool.and_eq_true, beq_iff_eq] at h
    have hPsplit : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX := by
      rw [add_comm, Polynomial.X_mul_divX_add]
    have hQsplit : Q = Polynomial.C (Q.coeff 0) + Polynomial.X * Q.divX := by
      rw [add_comm, Polynomial.X_mul_divX_add]
    have hPeval : P.eval kronBase = P.coeff 0 + kronBase * P.divX.eval kronBase := by
      conv_lhs => rw [hPsplit]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    have hQeval : Q.eval kronBase = Q.coeff 0 + kronBase * Q.divX.eval kronBase := by
      conv_lhs => rw [hQsplit]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    have hPmod : P.eval kronBase % kronBase = P.coeff 0 := by
      rw [hPeval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hP 0)]
    have hQmod : Q.eval kronBase % kronBase = Q.coeff 0 := by
      rw [hQeval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hQ 0)]
    have hPdiv : P.eval kronBase / kronBase = P.divX.eval kronBase := by
      rw [hPeval, Nat.add_mul_div_left _ _ (by decide : 0 < kronBase),
        Nat.div_eq_of_lt (hP 0), zero_add]
    have hQdiv : Q.eval kronBase / kronBase = Q.divX.eval kronBase := by
      rw [hQeval, Nat.add_mul_div_left _ _ (by decide : 0 < kronBase),
        Nat.div_eq_of_lt (hQ 0), zero_add]
    have h0 : Nat.castRingHom (ZMod 109) (P.coeff 0) = Nat.castRingHom (ZMod 109) (Q.coeff 0) := by
      rw [hPmod, hQmod] at h
      change ((P.coeff 0 : ℕ) : ZMod 109) = ((Q.coeff 0 : ℕ) : ZMod 109)
      rw [← ZMod.natCast_mod, h.1, ZMod.natCast_mod]
    have hdiv : P.divX.map (Nat.castRingHom (ZMod 109)) = Q.divX.map (Nat.castRingHom (ZMod 109)) := by
      apply ih
      · intro i; rw [Polynomial.coeff_divX]; exact hP (i + 1)
      · intro i; rw [Polynomial.coeff_divX]; exact hQ (i + 1)
      · rw [← hPdiv, ← hQdiv]; exact h.2
    conv_lhs => rw [hPsplit]
    conv_rhs => rw [hQsplit]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, h0, hdiv]

private def KSpec (p : Polynomial (ZMod 109)) (val len bound : ℕ) : Prop :=
  ∃ P : Polynomial ℕ,
    P.map (Nat.castRingHom (ZMod 109)) = p ∧
    P.eval kronBase = val ∧
    (∀ i, len ≤ i → P.coeff i = 0) ∧
    (∀ i, P.coeff i < bound)

private theorem KSpec.zero : KSpec 0 0 0 1 :=
  ⟨0, by simp, by simp, by simp, by simp⟩

private theorem KSpec.one : KSpec 1 1 1 2 :=
  ⟨1, by simp, by simp, fun i hi => by cases i <;> simp [Polynomial.coeff_one] at hi ⊢,
    fun i => by cases i <;> simp [Polynomial.coeff_one]⟩

private theorem KSpec.ofUnpack109 (n x : ℕ) :
    KSpec (densePoly (unpack109 n x)) (packFrom109 n x) n 109 :=
  ⟨densePolyNat (unpack109 n x), densePolyNat_map _, (packFrom109_eq n x).symm,
    fun i hi => densePolyNat_coeff_zero_of_ge _ i (by rwa [unpack109_length]),
    densePolyNat_coeff_lt _ 109 (by decide) (allLt109_unpack109 n x)⟩

private theorem KSpec.deriv109 (n x : ℕ) :
    KSpec (Polynomial.derivative (densePoly (unpack109 (n + 1) x)))
      (packDerivFrom109 1 n (x / 109)) n (n * 109 + 1) := by
  refine ⟨(densePolyNat (unpack109 (n + 1) x)).derivative, ?_, (packDerivFrom109_eq n x).symm, ?_, ?_⟩
  · rw [← Polynomial.derivative_map, densePolyNat_map]
  · intro i hi
    rw [Polynomial.coeff_derivative]
    have hge : (unpack109 (n + 1) x).length ≤ i + 1 := by
      rw [unpack109_length]; exact Nat.add_le_add_right hi 1
    rw [densePolyNat_coeff_zero_of_ge _ _ hge, zero_mul]
  · intro i
    rw [Polynomial.coeff_derivative]
    by_cases hi : i < n
    · have hlt : (densePolyNat (unpack109 (n + 1) x)).coeff (i + 1) < 109 :=
        densePolyNat_coeff_lt _ 109 (by decide) (allLt109_unpack109 (n + 1) x) (i + 1)
      have hmul : (densePolyNat (unpack109 (n + 1) x)).coeff (i + 1) * (i + 1) ≤ 108 * n :=
        Nat.mul_le_mul (Nat.le_of_lt_succ hlt) hi
      simp only [Nat.cast_id]; omega
    · have hge : (unpack109 (n + 1) x).length ≤ i + 1 := by
        rw [unpack109_length]; omega
      rw [densePolyNat_coeff_zero_of_ge _ _ hge, zero_mul]
      exact Nat.succ_pos _

private theorem KSpec.raw (p : Dense) :
    KSpec (densePoly p) (packKron p) p.length (p.foldr max 0 + 1) := by
  refine ⟨densePolyNat p, densePolyNat_map p, (packKron_eq_eval p).symm,
    densePolyNat_coeff_zero_of_ge p, ?_⟩
  apply densePolyNat_coeff_lt _ _ (Nat.succ_pos _)
  intro a ha
  have hle : ∀ (l : Dense), ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l; induction l with
    | nil => intro x hx; nomatch hx
    | cons b l ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih x hx).trans (le_max_right _ _)
  exact Nat.lt_succ_of_le (hle p a ha)

private theorem KSpec.scale {p v l b} (c : ℕ) (h : KSpec p v l b) :
    KSpec (Polynomial.C (c : ZMod 109) * p) (c * v) l (c * b + 1) := by
  rcases h with ⟨P, hm, he, hl, hb⟩
  refine ⟨Polynomial.C c * P, ?_, ?_, ?_, ?_⟩
  · simp [Polynomial.map_mul, hm]
  · simp [Polynomial.eval_mul, he]
  · intro i hi; simp [hl i hi]
  · intro i
    simp only [Polynomial.coeff_C_mul]
    have hle : c * P.coeff i ≤ c * b := Nat.mul_le_mul_left c (Nat.le_of_lt (hb i))
    omega

private theorem KSpec.neg {p v l b} (h : KSpec p v l b) :
    KSpec (-p) (108 * v) l (108 * b + 1) := by
  have hs := h.scale 108
  rwa [show ((108 : ℕ) : ZMod 109) = -1 by decide, map_neg, map_one, neg_one_mul] at hs

private theorem KSpec.add {p₁ p₂ v₁ v₂ l₁ l₂ b₁ b₂}
    (h₁ : KSpec p₁ v₁ l₁ b₁) (h₂ : KSpec p₂ v₂ l₂ b₂) :
    KSpec (p₁ + p₂) (v₁ + v₂) (max l₁ l₂) (b₁ + b₂) := by
  rcases h₁ with ⟨P₁, hm₁, he₁, hl₁, hb₁⟩
  rcases h₂ with ⟨P₂, hm₂, he₂, hl₂, hb₂⟩
  refine ⟨P₁ + P₂, ?_, ?_, ?_, ?_⟩
  · simp [Polynomial.map_add, hm₁, hm₂]
  · simp [Polynomial.eval_add, he₁, he₂]
  · intro i hi
    rw [max_le_iff] at hi
    simp [hl₁ i hi.1, hl₂ i hi.2]
  · intro i; simp only [Polynomial.coeff_add]; exact Nat.add_lt_add (hb₁ i) (hb₂ i)

private theorem KSpec.mul {p₁ p₂ v₁ v₂ l₁ l₂ b₁ b₂}
    (h₁ : KSpec p₁ v₁ l₁ b₁) (h₂ : KSpec p₂ v₂ l₂ b₂) :
    KSpec (p₁ * p₂) (v₁ * v₂) (l₁ + l₂) (l₁ * b₁ * b₂ + 1) := by
  rcases h₁ with ⟨P₁, hm₁, he₁, hl₁, hb₁⟩
  rcases h₂ with ⟨P₂, hm₂, he₂, hl₂, hb₂⟩
  refine ⟨P₁ * P₂, ?_, ?_, ?_, ?_⟩
  · simp [Polynomial.map_mul, hm₁, hm₂]
  · simp [Polynomial.eval_mul, he₁, he₂]
  · intro i hi
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P₁.coeff a * P₂.coeff b)]
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.mem_range] at ha
    by_cases h : l₁ ≤ a
    · rw [hl₁ a h, zero_mul]
    · rw [hl₂ (i - a) (by omega), mul_zero]
  · intro i
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P₁.coeff a * P₂.coeff b)]
    have hsum_eq :
        ∑ a ∈ Finset.range (i + 1), P₁.coeff a * P₂.coeff (i - a) =
        ∑ a ∈ Finset.range (min (i + 1) l₁), P₁.coeff a * P₂.coeff (i - a) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (min_le_left _ _))
      intro a ha hnot
      rw [Finset.mem_range] at ha hnot
      rw [hl₁ a (by omega), zero_mul]
    rw [hsum_eq]
    have hle :
        ∑ a ∈ Finset.range (min (i + 1) l₁), P₁.coeff a * P₂.coeff (i - a) ≤
        min (i + 1) l₁ * (b₁ * b₂) := by
      calc
        _ ≤ ∑ _a ∈ Finset.range (min (i + 1) l₁), (b₁ * b₂) :=
          Finset.sum_le_sum fun a _ =>
            Nat.mul_le_mul (Nat.le_of_lt (hb₁ a)) (Nat.le_of_lt (hb₂ (i - a)))
        _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hle2 : min (i + 1) l₁ * (b₁ * b₂) ≤ l₁ * (b₁ * b₂) :=
      Nat.mul_le_mul_right _ (min_le_right _ _)
    rw [Nat.mul_assoc]; omega

private theorem KSpec.mono {p v l₁ l₂ b₁ b₂} (h : KSpec p v l₁ b₁)
    (hl : l₁ ≤ l₂) (hb : b₁ ≤ b₂) : KSpec p v l₂ b₂ := by
  rcases h with ⟨P, hm, he, hlen, hbd⟩
  exact ⟨P, hm, he, fun i hi => hlen i (hl.trans hi), fun i => lt_of_lt_of_le (hbd i) hb⟩

private theorem KSpec.eq' {p₁ p₂ v₁ v₂ l₁ l₂ b₁ b₂}
    (h₁ : KSpec p₁ v₁ l₁ b₁) (h₂ : KSpec p₂ v₂ l₂ b₂)
    (hb₁ : b₁ ≤ kronBase) (hb₂ : b₂ ≤ kronBase)
    (hchk : checkEqMod109 (max l₁ l₂) v₁ v₂ = true) : p₁ = p₂ := by
  rcases h₁ with ⟨P₁, hm₁, he₁, _, hb₁'⟩
  rcases h₂ with ⟨P₂, hm₂, he₂, _, hb₂'⟩
  rw [← hm₁, ← hm₂]
  apply checkEqMod109_sound (max l₁ l₂) P₁ P₂
  · intro i; exact lt_of_lt_of_le (hb₁' i) hb₁
  · intro i; exact lt_of_lt_of_le (hb₂' i) hb₂
  · rw [he₁, he₂]; exact hchk

private theorem and_get1 {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true a b).mp h |>.1

private theorem and_get2 {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true a b).mp h |>.2

private noncomputable def kvPoly : ℕ := packFrom109 81 0x3c9f9153f62a52afc358e3f7a60731aa8191ff8b314e0e1bd6ad5f63d926d3c302b0b2537e48a795b8a91ec0b6e08abfa98913a2579dc4226116a95b14b70698f7178245
private noncomputable def kvPolyDeriv : ℕ := packDerivFrom109 1 80 (0x3c9f9153f62a52afc358e3f7a60731aa8191ff8b314e0e1bd6ad5f63d926d3c302b0b2537e48a795b8a91ec0b6e08abfa98913a2579dc4226116a95b14b70698f7178245 / 109)
private noncomputable def kvC0 : ℕ := packFrom109 80 0xa04a7d12639c7ff4d182c0c45a1a2b67df72a24f29827a74c408cbf86ad112975480232fe29ab07b5f36e7e0c77c4ae6d2ddf4184d6390f68e8a1522ca9995bf281bc40
private noncomputable def kvC1 : ℕ := packFrom109 80 0x2814e4687861709fc9dc19cfa27ea3e488ec6c77a3a0de72a485a493ef58d3d1a10d7495fcd5c276ce4c30e6e5ad3fce20d6215260c62650a4db84185564c7357215f94e
private noncomputable def kvC2 : ℕ := packFrom109 80 0x1c2a922d15198c58d3f2e12ff3b0885c83c881c0c834a78fc12d51ae9fe43b55b080263940b91e019278ad013c9f302754f54ee404205ca3e237fb267c4f170268ca9630
private noncomputable def kvC3 : ℕ := packFrom109 80 0x42e8aa71d5b4943e22f8b440a5573bc74216c2139ef2962092aa91519eab118450763bc09b1967b7f69005df5d5e8af0c39d7936222b46f7c1aaccc5b5757eca9a016f6
private noncomputable def kvC4 : ℕ := packFrom109 80 0x6152701b422d52261d36e5e744815662c0a4f15b6cd021ae740aab0db9764fb3ac190bcc3b3b6004ff5233cd26998ad12f163efd559deb310649a88cc325bbb3e4c6fc5
private noncomputable def kvC5 : ℕ := packKron [0, 1]
private noncomputable def kvU : ℕ := packFrom109 79 0x12c3abf00e13834bd81bc36a82a46da0b071e5b3028cb3c52b2854fbe5d5237feed335c3a2a90f3c845146f92132f7675cbec80e879f92695794cc5b456a06a04e06e3
private noncomputable def kvV : ℕ := packFrom109 80 0x10f86255b0cdc378e9ae2a985ff09ee58932732f74cfbb6af14e8285a8dcdc00c3cc7a04374ce8ac5d1185bf09284145eb72682d67e284382e7052e6410b5f1f892812d7
private noncomputable def kvQ0 : ℕ := packFrom109 237 0xccd53b4e37c704479b311fd7dcc87c26cf7c2b656279cb0e0363f02c6db7a56225b9fdf251f79487d37a56403f571deb5852d397518fbb5445c37d615ba3d12113b7718861b6daba0e5c2ce101c0ffc534eed5bd30b33d1d6b1a125ed745fb414d8dcc28e223a386c7bd2a4916cd4fbabe6320adc4ea20334eda196d4f2b573b94b6163d42e80794ce410de810d6ba024718ca5becc841743e4daeb3a2a05697a1c607eebc10cd2d21d045ab9491352a4d53af7d191e874e48749a3d936e11c1dad7cd57f999a8930
private noncomputable def kvQ1 : ℕ := packFrom109 237 0x468783ac4182fd2f21837db777aa1ee1453b060b1f247a4e1a6ac9f09d3fd73276e9412b5f654856bc541b43e264697c00226451be3fbd271fb51b7f7648f0a371ad3db626126b105e716f18fcad07886b4c578cd15fe60720fabe092f03842fc16f1a198554c83312588450e7203e9a467e264d6d141630381f1efd1f1e832d4987a518bd03490aa1db15e21c9463ed76298fa8e48cb352981f162faa42d126b766d07644af350ea414a20f411290197af3701079936dd651c06c403f762e884a997d560a3a12f28
private noncomputable def kvQ2 : ℕ := packFrom109 237 0xd24cad593feba79a3b69d1a6ba789975bee1442555e5f681afb3a18c36422c85b5ac4dd32850986133892d6058b92dba87d28e5d859f4515030952e83e4cf9f5e6997c0ab2477ead7b0b2ba9672c5cb0856dbd97fcea22b8bb87d6c9c1855d1f2f063e71833c7ec1cdc0d5a8c31773f2853ac6f224d2a2506db05e0115e2f78308237101d3c57cf2115812e49c52500352eae46a79bb468011da5f5c3ef669f7ad2cfc60bad763e7171923b5f52a0703d7150b0d21202ad6005038cfb3c5262b1fdfe873bc79ef2d6
private noncomputable def kvQ3 : ℕ := packFrom109 237 0x7cf1406dfe7fbc98bd8e2b676539d7ceffcc626b820141f3098c2a7707f04bed91d37cd1c0e989bf38ae6d34e9c7944fc967159854965a0276ae7657f1ef9705adcf0e5e066e194e67d8a66534d3860f02741cf492b65b1c14c4900563db33be84a1133db9e33f76aa6fef70a6b0bedf1c4aa2f6f09130bbb5c47063d04a4f7f905371086d580e026581495ecc5f5a0050752d84c5bc0e2439ddb27c886f430fc79065e3be6a77ee087ff51ab32341808d9435b967e401d5394d0f454a6831a71ab51c96f4db946ee
private noncomputable def kvQ4 : ℕ := packFrom109 237 0xa59005d181a288903a74580a0dd2f92115d44851a5e24771cbf03a9fed3208a1013ba09f6d9146afae4ed030785ffd67f42b99a9ea2663cfe67238611c1901adba2b1b10ea37b4c053d863cf1c9fec658ee842645a5b1b3e052e9610191047aaeb04791f927ff0879e75db6290913fe434801c4e39b5b40748fb1378ecf9f38bd6f4e4052dc2f66501affef0eaba07e904b513cb4868099f65165642ca3d043e8cdffd20a5db8ae01dd564c250b8d1ec048b97593011fd4a967beab6e977dde9751cc0035f537cdbe
private noncomputable def kvQ5 : ℕ := packFrom109 79 0x852ec88ded3c31509bcc216b7e7d3e7202d9dd8b3538cdeef451d752099ef146336e09722f2247d983c210dfc2351e126705260ce17b9b1a771140a0de0723458f622
private noncomputable def kvZ0 : ℕ := packFrom109 159 0x3a1773e4591eda446c6f721b806c93223fdc83ba49e1affabfce985c2dac41844a079b59b6ce94c3443ad6a71ea23e18923730046a9c99041810c823982759b12f63cdbc837f951892eb52d6008e80deffac76087cf58b917fd5666ea1f2d1a2a95ffec76ec00f18855bb111145d8e21d40fc5e107944a9b8dba992e75b6698a74bb1a0604a2b
private noncomputable def kvZ1 : ℕ := packFrom109 159 0x11531460da55a502a0935d0291e7dc179130f62c4931a59a855d8b8f31def10b8259ab18263937453b6bb621ca1e1cbb549f8cd9a6df78b45e13bf3c62205c32a7b505e60460981f1daf47a99797c75e1496ec93aae296f6a52c4ee3db040d907ae54bc9d773c4a3a518b03984b9cc4b54efd1fec4efe00df5f28c2c925d83b7dcbb82136cf7fc
private noncomputable def kvZ2 : ℕ := packFrom109 159 0x10d6795b42580bd70a94528dd000df451fbd03b83c024a17b4502bc92bbcdaf6d54b8c93cf70240aabaf196a8f7f5a6ca0ea3eca647ff98ee0c35ebd1e84190a17bfb4234ecf56cb96dcf8d7ba639444e1a1502f473362779d7b012874e4c7ba100748b0bdfab741849264f3a33a78b85868ebfa14b0d3d1abad8b5c093761a55c38881859bed5
private noncomputable def kvZ3 : ℕ := packKron [0, 0, 1]
private noncomputable def kvP0 : ℕ := packFrom109 159 0x395f450aae4ff17bf715858670f611f0f0497cb63f6eaeaa7a41fae37ecca4f58c6dca073dc43a6c3641304bcc4618e65693c6c17c24b872fec3ca2c644b7b5c2ef2600c65936c59b09735f6ac6937747d57a8bbeaef9ac491413108cec75b5695f125ebecbb507d0e92946d2536e4846189b75645ba36b134002d0f11b5b867e5c0b3fcb57af
private noncomputable def kvP1 : ℕ := packFrom109 159 0xb0776326a72be6ab3b72ee3e0e8b0b43cc72fafc77f90e05e885dd05e58beb47a93ecdd67769cb4b53e137adc4eb824a16a1806a30108a3bb7769719fe8c0648fc497f076f22f23a47b5ddaf71d111cbcaf8d4a9818aabc77418d97d06b0adad01bcfd1b99fb0ff6140440009b0d58988623d09e0066737f12f0477987596df69467077ea251f
private noncomputable def kvP2 : ℕ := packFrom109 81 0xbfe203d31fbe0c1d23e69e16ac22a0f641c5f3f153e6b5835404bc75a142d437c269046608ed1c6ab5d61a986cfc780bf2c729715c1c771c751d5ef62edaccc069e41f270
private noncomputable def kvB01 : ℕ := packFrom109 159 0xb0cfc36a5503e3468a4f18d81b5f424ca690e4c970e335af990ef78c09c9ddf5323deefe524e331d241951d84d7964938f5de3c8834ac4ce19ff34253bf07951c9db1d876afb90897f5a0820b7beeb6deb76610a3f4e196553645937c2a613c321e688e8489be6a240b00f467bb1781d470e4ad1cce4d7410614a76b8f971a5e800a0251d63be
private noncomputable def kvB02 : ℕ := packFrom109 159 0xaeaa873af7bc961403ed9af35cfe2b7882ba2332b7bef84d8b094f1a879dbf9fb819a32713da9968a35895a0a57ff0e47a42db65ded71d68953080467ffb1f31625080bbe63240dba2bae81e8a1411208dbf71d85613a3bbae67f72323fa11b52c8d52a10dcdd9cdb3eef3f08d96615c4a0b03cf6c4b94585d21467ff3b7c0cb4d8ff2c4eaf83
private noncomputable def kvB03 : ℕ := packFrom109 159 0x7f3f8465c052eb6c6081784e5604e37237f9929d7d805e0286ff683b28daea80dbb61e7895b4992c70ab7a362052d066652a6e42807a27dcbadb72addc53c3a547617f194adc581ba5c09e3919f5230439681a2ff5e9db010d2f83e341b93eb71b16d6c3d1ddf36ddc3898e203b142058c32e158f9c556df2b5d262538fea718ea7aaa92b7d47
private noncomputable def kvB04 : ℕ := packFrom109 159 0x6476047512b70e51cc867f5bb8cb04fb4431f57a19dd432f1acc923d0970f65f2e0dbd021decc6a2c7c4b62aa9c568882f285789f58159051a39680a33480e943bf0ecc65655e78cc42ec17ae7c6379852d5ec0e6b56f658826413ba8999b90ce486b192073ef290c2870dbff0647ce71045fc5ecffea90008d67ec5b746aa0ba2f787ab086aa
private noncomputable def kvB12 : ℕ := packFrom109 159 0xe52787e35d3791625aad48e2f8620e8beccb54ca3d7e174add8aa1229a21edae6307ca060096f42238a89285f886622f8821fc38923c8baa833acb8f2714161aaada0c1db10c8eed666802ac7f4009ed21926b35bd483c8c45c7cdcb424cb56528c5d25db201a13592c6b0addb5eaeaab07e31c252fee3173710ed7c08db299b1318d5fbcdd0e
private noncomputable def kvB13 : ℕ := packFrom109 159 0x165a54b4fba08e579136f927d8883f2b5ed494d83976c187fc79693fccb11ebabf0029931cc146a0bb1751d67497e72aff45630ca446e3a62924cf041818e83449b53382df445fb5799d3a6d1441c7798d9bef96eb3813157fdd4e2da347c8b084b0c2557a47207a2314715fe9d14f7a06264d4129781b8b79011547204223a3c4ba2aceda29a
private noncomputable def kvB14 : ℕ := packFrom109 159 0xb4f87c9f858c7c6f3694e19b2889cf317d9fbd793b5a3ad61d16ecfa9a1ffa3dfed86134fc665adcab7084f59b334e7d8f1c7f6bf1e50427ff5bb15084d60cae40fb5e3bff64874eef6594f1413158b525163346a49b4af663937c7550644766172cf33a515f23e2ed5b4c4d547af44ef67e241e7e96666702c4969b92ba2596de6c6db6dc792
private noncomputable def kvB23 : ℕ := packFrom109 159 0x3e40c5cc616b9cd5eb44d2fdfcad6001742e9da1344472b7293ede855fab859d307a8ce0d7ecf679cc55c39af07d08fd7b0d273df60d17d011f693d8abced18c10bbece9ba90cd1f36fecbc35134050147dafc1260f3e644263b198bb39dd3c70126fdde8e3edf15a8711420446156bfb87a2d7eb8e1211d2bc1525ae8ab8e4d124e151d0f8c5
private noncomputable def kvB24 : ℕ := packFrom109 159 0xf6b2e5ff5267152a7c0ce71b60d03f774b8cf2d95b418eda6e833dcd3cc336d22cea6245c9da6e5737a58b91d95b34b8b447b622bd7c810a97b707c504546cb954fb3f67e45c0eb19d4657c669c02e3a8704927ad2025bb30758c13b1aeca14baae8e4ee84795955f7a5d71f10192b0676a28272b82b6eca2474aee93996a3c244c99939ea246
private noncomputable def kvB34 : ℕ := packFrom109 159 0x1061a69b220187662b237499b35f6f80d4260fe9ed6a7137510347652053d32a039f0e4311ceb6729e6e176028eed551ad3e06f5b9e2f6a11b77061a78089dadcc899c7fa3df466cdd578c2a65a4e488406654b3ed0e2a78d6a0762aee803a988f2066bccac4d56f1c4e24c09869a9bb8cda304a4b3e8436a490e61dbe111bd3dcd8f1613e31f9

private noncomputable def seedNVal : Fin 4 → Fin 3 → Fin 3 → ℕ :=
  ![![![2, 1, 2], ![107, 1, 1], ![1, 2, 0]],
    ![![2, 108, 0], ![107, 108, 1], ![0, 0, 108]],
    ![![107, 2, 0], ![1, 107, 0], ![0, 0, 1]],
    ![![2, 107, 0], ![1, 107, 1], ![1, 0, 1]]]

private noncomputable def seedCVal : Fin 5 → ℕ := ![1, 2, 3, 4, 5]

private noncomputable def kvN (i j : Fin 3) : ℕ :=
  seedNVal 0 i j * kvZ0 + (seedNVal 1 i j * kvZ1 + (seedNVal 2 i j * kvZ2 + seedNVal 3 i j * kvZ3))

private noncomputable def kvM : Matrix (Fin 6) (Fin 6) ℕ :=
  ![![0, kvP2, 108 * kvP1, kvN 0 0, kvN 0 1, kvN 0 2],
    ![108 * kvP2, 0, kvP0, kvN 1 0, kvN 1 1, kvN 1 2],
    ![kvP1, 108 * kvP0, 0, kvN 2 0, kvN 2 1, kvN 2 2],
    ![108 * kvN 0 0, 108 * kvN 1 0, 108 * kvN 2 0, 0, 108 * kvP2, kvP1],
    ![108 * kvN 0 1, 108 * kvN 1 1, 108 * kvN 2 1, kvP2, 0, 108 * kvP0],
    ![108 * kvN 0 2, 108 * kvN 1 2, 108 * kvN 2 2, 108 * kvP1, kvP0, 0]]

private noncomputable def kvB (i j : Fin 5) : ℕ :=
  (kvM (Fin.castSucc i) (Fin.castSucc j) + seedCVal j * kvM (Fin.castSucc i) 5) +
    seedCVal i * kvM 5 (Fin.castSucc j)

private noncomputable def kronBezBool : Bool :=
  checkEqMod109 160 (kvU * kvPoly + kvV * kvPolyDeriv) 1

private noncomputable def kronZPBool : Bool :=
  checkEqMod109 160 kvZ0 (kvC0 * kvC0 + kvC3 * kvC3) &&
  checkEqMod109 160 kvZ1 (kvC1 * kvC1 + kvC4 * kvC4) &&
  checkEqMod109 160 kvZ2 (kvC2 * kvC2) &&
  checkEqMod109 4 kvZ3 (kvC5 * kvC5) &&
  checkEqMod109 160 kvP0 (kvC0 * kvC3) &&
  checkEqMod109 160 kvP1 (kvC1 * kvC4) &&
  checkEqMod109 82 kvP2 (kvC2 * kvC5)

private noncomputable def kronBBool : Bool :=
  checkEqMod109 159 kvB01 (kvB 0 1) &&
  checkEqMod109 159 kvB02 (kvB 0 2) &&
  checkEqMod109 159 kvB03 (kvB 0 3) &&
  checkEqMod109 159 kvB04 (kvB 0 4) &&
  checkEqMod109 159 kvB12 (kvB 1 2) &&
  checkEqMod109 159 kvB13 (kvB 1 3) &&
  checkEqMod109 159 kvB14 (kvB 1 4) &&
  checkEqMod109 159 kvB23 (kvB 2 3) &&
  checkEqMod109 159 kvB24 (kvB 2 4) &&
  checkEqMod109 159 kvB34 (kvB 3 4)

private noncomputable def kronRelBool : Bool :=
  checkEqMod109 318 (kvB12 * kvB34 + kvB14 * kvB23) (kvB13 * kvB24 + kvPoly * kvQ0) &&
  checkEqMod109 318 (kvB03 * kvB24) (kvB02 * kvB34 + kvB04 * kvB23 + kvPoly * kvQ1) &&
  checkEqMod109 318 (kvB01 * kvB34 + kvB04 * kvB13) (kvB03 * kvB14 + kvPoly * kvQ2) &&
  checkEqMod109 318 (kvB02 * kvB14) (kvB01 * kvB24 + kvB04 * kvB12 + kvPoly * kvQ3) &&
  checkEqMod109 318 (kvB01 * kvB23 + kvB03 * kvB12) (kvB02 * kvB13 + kvPoly * kvQ4) &&
  checkEqMod109 160 (kvC0 * kvC0 + 2 * (kvC1 * kvC1))
    (kvC3 * kvC3 + 2 * (kvC4 * kvC4) + kvPoly * kvQ5)

private noncomputable def kronEllBool : Bool :=
  checkEqMod109 80 (kvC0 + kvC2 + kvC4) 0 &&
  checkEqMod109 80 (kvC1 + kvC3 + kvC5) 1

private theorem all_kron_ok :
    (kronBezBool && kronZPBool && kronBBool && kronRelBool && kronEllBool) = true := by
  decide +kernel

private theorem kronBez_ok : kronBezBool = true :=
  and_get1 (and_get1 (and_get1 (and_get1 all_kron_ok)))
private theorem kronZP_ok : kronZPBool = true :=
  and_get2 (and_get1 (and_get1 (and_get1 all_kron_ok)))
private theorem kronB_ok : kronBBool = true :=
  and_get2 (and_get1 (and_get1 all_kron_ok))
private theorem kronRel_ok : kronRelBool = true :=
  and_get2 (and_get1 all_kron_ok)
private theorem kronEll_ok : kronEllBool = true :=
  and_get2 all_kron_ok

/-- The degree-eighty presentation of the fiber at projection coordinate zero. -/
def fiberPolynomialCoeffs : Dense := unpack109 80 0x10c4178afa765fc97b85b82f4f55eda14e78893a30326db07363ad738e3621185263ad0491a65d8bce4ed673181820dea4d0266a23698b18db703bd8c83e643a1b0c3704 ++ [1]

private theorem fiberPolynomialCoeffs_eq_unpack :
    fiberPolynomialCoeffs = unpack109 81 0x3c9f9153f62a52afc358e3f7a60731aa8191ff8b314e0e1bd6ad5f63d926d3c302b0b2537e48a795b8a91ec0b6e08abfa98913a2579dc4226116a95b14b70698f7178245 := by
  have h1 : 0x10c4178afa765fc97b85b82f4f55eda14e78893a30326db07363ad738e3621185263ad0491a65d8bce4ed673181820dea4d0266a23698b18db703bd8c83e643a1b0c3704 < 109 ^ 80 := by decide +kernel
  have h2 : 0x10c4178afa765fc97b85b82f4f55eda14e78893a30326db07363ad738e3621185263ad0491a65d8bce4ed673181820dea4d0266a23698b18db703bd8c83e643a1b0c3704 + 109 ^ 80 = 0x3c9f9153f62a52afc358e3f7a60731aa8191ff8b314e0e1bd6ad5f63d926d3c302b0b2537e48a795b8a91ec0b6e08abfa98913a2579dc4226116a95b14b70698f7178245 := by decide +kernel
  rw [fiberPolynomialCoeffs, unpack109_append_one 80 _ h1, h2]

private theorem allLt109_fiberPolynomialCoeffs : allLt109 fiberPolynomialCoeffs := by
  rw [fiberPolynomialCoeffs_eq_unpack]
  exact allLt109_unpack109 81 _

private theorem kspec_fiberPolynomialCoeffs :
    KSpec (densePoly fiberPolynomialCoeffs) kvPoly 81 109 := by
  rw [fiberPolynomialCoeffs_eq_unpack]
  exact KSpec.ofUnpack109 81 _

def fiberCoordA : Dense := unpack109 80 0x1c2a922d15198c58d3f2e12ff3b0885c83c881c0c834a78fc12d51ae9fe43b55b080263940b91e019278ad013c9f302754f54ee404205ca3e237fb267c4f170268ca9630

def fiberCoordB : Dense := unpack109 80 0x42e8aa71d5b4943e22f8b440a5573bc74216c2139ef2962092aa91519eab118450763bc09b1967b7f69005df5d5e8af0c39d7936222b46f7c1aaccc5b5757eca9a016f6

def fiberCoordC : Dense := unpack109 80 0x6152701b422d52261d36e5e744815662c0a4f15b6cd021ae740aab0db9764fb3ac190bcc3b3b6004ff5233cd26998ad12f163efd559deb310649a88cc325bbb3e4c6fc5

def fiberBezoutU : Dense := unpack109 79 0x12c3abf00e13834bd81bc36a82a46da0b071e5b3028cb3c52b2854fbe5d5237feed335c3a2a90f3c845146f92132f7675cbec80e879f92695794cc5b456a06a04e06e3

def fiberBezoutV : Dense := unpack109 80 0x10f86255b0cdc378e9ae2a985ff09ee58932732f74cfbb6af14e8285a8dcdc00c3cc7a04374ce8ac5d1185bf09284145eb72682d67e284382e7052e6410b5f1f892812d7

def fiberRelationQuotient0 : Dense := unpack109 237 0xccd53b4e37c704479b311fd7dcc87c26cf7c2b656279cb0e0363f02c6db7a56225b9fdf251f79487d37a56403f571deb5852d397518fbb5445c37d615ba3d12113b7718861b6daba0e5c2ce101c0ffc534eed5bd30b33d1d6b1a125ed745fb414d8dcc28e223a386c7bd2a4916cd4fbabe6320adc4ea20334eda196d4f2b573b94b6163d42e80794ce410de810d6ba024718ca5becc841743e4daeb3a2a05697a1c607eebc10cd2d21d045ab9491352a4d53af7d191e874e48749a3d936e11c1dad7cd57f999a8930

def fiberRelationQuotient1 : Dense := unpack109 237 0x468783ac4182fd2f21837db777aa1ee1453b060b1f247a4e1a6ac9f09d3fd73276e9412b5f654856bc541b43e264697c00226451be3fbd271fb51b7f7648f0a371ad3db626126b105e716f18fcad07886b4c578cd15fe60720fabe092f03842fc16f1a198554c83312588450e7203e9a467e264d6d141630381f1efd1f1e832d4987a518bd03490aa1db15e21c9463ed76298fa8e48cb352981f162faa42d126b766d07644af350ea414a20f411290197af3701079936dd651c06c403f762e884a997d560a3a12f28

def fiberRelationQuotient2 : Dense := unpack109 237 0xd24cad593feba79a3b69d1a6ba789975bee1442555e5f681afb3a18c36422c85b5ac4dd32850986133892d6058b92dba87d28e5d859f4515030952e83e4cf9f5e6997c0ab2477ead7b0b2ba9672c5cb0856dbd97fcea22b8bb87d6c9c1855d1f2f063e71833c7ec1cdc0d5a8c31773f2853ac6f224d2a2506db05e0115e2f78308237101d3c57cf2115812e49c52500352eae46a79bb468011da5f5c3ef669f7ad2cfc60bad763e7171923b5f52a0703d7150b0d21202ad6005038cfb3c5262b1fdfe873bc79ef2d6

def fiberRelationQuotient3 : Dense := unpack109 237 0x7cf1406dfe7fbc98bd8e2b676539d7ceffcc626b820141f3098c2a7707f04bed91d37cd1c0e989bf38ae6d34e9c7944fc967159854965a0276ae7657f1ef9705adcf0e5e066e194e67d8a66534d3860f02741cf492b65b1c14c4900563db33be84a1133db9e33f76aa6fef70a6b0bedf1c4aa2f6f09130bbb5c47063d04a4f7f905371086d580e026581495ecc5f5a0050752d84c5bc0e2439ddb27c886f430fc79065e3be6a77ee087ff51ab32341808d9435b967e401d5394d0f454a6831a71ab51c96f4db946ee

def fiberRelationQuotient4 : Dense := unpack109 237 0xa59005d181a288903a74580a0dd2f92115d44851a5e24771cbf03a9fed3208a1013ba09f6d9146afae4ed030785ffd67f42b99a9ea2663cfe67238611c1901adba2b1b10ea37b4c053d863cf1c9fec658ee842645a5b1b3e052e9610191047aaeb04791f927ff0879e75db6290913fe434801c4e39b5b40748fb1378ecf9f38bd6f4e4052dc2f66501affef0eaba07e904b513cb4868099f65165642ca3d043e8cdffd20a5db8ae01dd564c250b8d1ec048b97593011fd4a967beab6e977dde9751cc0035f537cdbe

def fiberRelationQuotient5 : Dense := unpack109 79 0x852ec88ded3c31509bcc216b7e7d3e7202d9dd8b3538cdeef451d752099ef146336e09722f2247d983c210dfc2351e126705260ce17b9b1a771140a0de0723458f622

noncomputable def fiberPolynomial : Polynomial (ZMod 109) := densePoly fiberPolynomialCoeffs

theorem fiberPolynomial_monic : fiberPolynomial.Monic :=
  densePoly_append_one_monic (unpack109 80 0x10c4178afa765fc97b85b82f4f55eda14e78893a30326db07363ad738e3621185263ad0491a65d8bce4ed673181820dea4d0266a23698b18db703bd8c83e643a1b0c3704)

theorem fiberPolynomial_natDegree : fiberPolynomial.natDegree = 80 :=
  (densePoly_append_one_natDegree (unpack109 80 0x10c4178afa765fc97b85b82f4f55eda14e78893a30326db07363ad738e3621185263ad0491a65d8bce4ed673181820dea4d0266a23698b18db703bd8c83e643a1b0c3704)).trans (unpack109_length 80 _)

theorem fiberBezout_check :
    denseCheckZero (denseAdd
      (denseAdd (denseMulFast 6 fiberBezoutU fiberPolynomialCoeffs)
        (denseMulFast 6 fiberBezoutV (denseDerivative fiberPolynomialCoeffs))) [108]) = true := by
  apply denseCheckZero_of_densePoly_eq_zero
  · exact allLt109_add
      (allLt109_add
        (allLt109_mulFast 6 (allLt109_unpack109 _ _) allLt109_fiberPolynomialCoeffs)
        (allLt109_mulFast 6 (allLt109_unpack109 _ _)
          (allLt109_derivative allLt109_fiberPolynomialCoeffs)))
      (allLt109_cons (by decide) allLt109_nil)
  · have hd : KSpec (Polynomial.derivative (densePoly fiberPolynomialCoeffs)) kvPolyDeriv 80 (80 * 109 + 1) := by
      rw [fiberPolynomialCoeffs_eq_unpack]
      exact KSpec.deriv109 80 _
    have hu : KSpec (densePoly fiberBezoutU) kvU 79 109 := KSpec.ofUnpack109 79 _
    have hv : KSpec (densePoly fiberBezoutV) kvV 80 109 := KSpec.ofUnpack109 80 _
    have h := ((hu.mul kspec_fiberPolynomialCoeffs).add (hv.mul hd)).eq' KSpec.one
      (by decide) (by decide) kronBez_ok
    simp only [densePoly_add, densePoly_mulFast, densePoly_derivative, densePoly,
      Nat.cast_ofNat, mul_zero, add_zero]
    rw [show (108 : ZMod 109) = -1 by decide, map_neg, map_one, h, add_neg_cancel]

theorem fiberPolynomial_separable : fiberPolynomial.Separable := by
  have h := denseCheckZero_sound _ fiberBezout_check
  simp only [densePoly_add, densePoly_mulFast, densePoly_derivative, densePoly,
    Nat.cast_ofNat, mul_zero, add_zero] at h
  rw [show (108 : ZMod 109) = -1 by decide, map_neg, map_one] at h
  exact (Polynomial.separable_def' _).mpr
    ⟨densePoly fiberBezoutU, densePoly fiberBezoutV, sub_eq_zero.mp (by simpa only [sub_eq_add_neg, fiberPolynomial] using h)⟩

theorem densePoly_single (a : ℕ) : densePoly [a] = Polynomial.C (a : ZMod 109) := by
  simp [densePoly]

def fiberCoordinates : Fin 6 → Dense :=
  ![unpack109 80 0xa04a7d12639c7ff4d182c0c45a1a2b67df72a24f29827a74c408cbf86ad112975480232fe29ab07b5f36e7e0c77c4ae6d2ddf4184d6390f68e8a1522ca9995bf281bc40, unpack109 80 0x2814e4687861709fc9dc19cfa27ea3e488ec6c77a3a0de72a485a493ef58d3d1a10d7495fcd5c276ce4c30e6e5ad3fce20d6215260c62650a4db84185564c7357215f94e, fiberCoordA, fiberCoordB, fiberCoordC, [0, 1]]

private theorem allLt109_fiberCoordinates : ∀ i : Fin 6, allLt109 (fiberCoordinates i) := by
  rw [fiberCoordinates]
  exact vec6_forall (P := allLt109) (allLt109_unpack109 _ _) (allLt109_unpack109 _ _)
    (allLt109_unpack109 _ _) (allLt109_unpack109 _ _) (allLt109_unpack109 _ _)
    (allLt109_cons (by decide) (allLt109_cons (by decide) allLt109_nil))

noncomputable def fiberPolyEval :
    MvPolynomial (Fin 6) ℤ →+* Polynomial (ZMod 109) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom (ZMod 109)))
    (fun i ↦ densePoly (fiberCoordinates i))

theorem fiberPolyEval_X (i : Fin 6) :
    fiberPolyEval (MvPolynomial.X i) = densePoly (fiberCoordinates i) := by
  simp [fiberPolyEval]

theorem fiberPolyEval_C (a : ℤ) :
    fiberPolyEval (MvPolynomial.C a) = Polynomial.C (a : ZMod 109) := by
  simp [fiberPolyEval]

def fiberZFormula : Fin 4 → Dense :=
  ![denseAdd (denseMulFast 6 (fiberCoordinates 0) (fiberCoordinates 0))
      (denseMulFast 6 (fiberCoordinates 3) (fiberCoordinates 3)),
    denseAdd (denseMulFast 6 (fiberCoordinates 1) (fiberCoordinates 1))
      (denseMulFast 6 (fiberCoordinates 4) (fiberCoordinates 4)),
    denseMulFast 6 (fiberCoordinates 2) (fiberCoordinates 2),
    denseMulFast 6 (fiberCoordinates 5) (fiberCoordinates 5)]

def fiberPFormula : Fin 3 → Dense :=
  ![denseMulFast 6 (fiberCoordinates 0) (fiberCoordinates 3),
    denseMulFast 6 (fiberCoordinates 1) (fiberCoordinates 4),
    denseMulFast 6 (fiberCoordinates 2) (fiberCoordinates 5)]

theorem fiberZFormula_sound : ∀ i : Fin 4, densePoly (fiberZFormula i) = fiberPolyEval (z i) := by
  rw [fiberZFormula, z]
  exact vec4_forall2 (P := fun d m => densePoly d = fiberPolyEval m)
    (by simp only [z0, densePoly_add, densePoly_mulFast, map_add, pow_two, map_mul, fiberPolyEval_X])
    (by simp only [z1, densePoly_add, densePoly_mulFast, map_add, pow_two, map_mul, fiberPolyEval_X])
    (by simp only [z2, densePoly_mulFast, pow_two, map_mul, fiberPolyEval_X])
    (by simp only [z3, densePoly_mulFast, pow_two, map_mul, fiberPolyEval_X])

theorem fiberPFormula_sound : ∀ i : Fin 3, densePoly (fiberPFormula i) = fiberPolyEval (p i) := by
  rw [fiberPFormula, p]
  exact vec3_forall2 (P := fun d m => densePoly d = fiberPolyEval m)
    (by simp only [p0, densePoly_mulFast, map_mul, fiberPolyEval_X])
    (by simp only [p1, densePoly_mulFast, map_mul, fiberPolyEval_X])
    (by simp only [p2, densePoly_mulFast, map_mul, fiberPolyEval_X])

def fiberZData0 : Dense := unpack109 159 0x3a1773e4591eda446c6f721b806c93223fdc83ba49e1affabfce985c2dac41844a079b59b6ce94c3443ad6a71ea23e18923730046a9c99041810c823982759b12f63cdbc837f951892eb52d6008e80deffac76087cf58b917fd5666ea1f2d1a2a95ffec76ec00f18855bb111145d8e21d40fc5e107944a9b8dba992e75b6698a74bb1a0604a2b

def fiberZData1 : Dense := unpack109 159 0x11531460da55a502a0935d0291e7dc179130f62c4931a59a855d8b8f31def10b8259ab18263937453b6bb621ca1e1cbb549f8cd9a6df78b45e13bf3c62205c32a7b505e60460981f1daf47a99797c75e1496ec93aae296f6a52c4ee3db040d907ae54bc9d773c4a3a518b03984b9cc4b54efd1fec4efe00df5f28c2c925d83b7dcbb82136cf7fc

def fiberZData2 : Dense := unpack109 159 0x10d6795b42580bd70a94528dd000df451fbd03b83c024a17b4502bc92bbcdaf6d54b8c93cf70240aabaf196a8f7f5a6ca0ea3eca647ff98ee0c35ebd1e84190a17bfb4234ecf56cb96dcf8d7ba639444e1a1502f473362779d7b012874e4c7ba100748b0bdfab741849264f3a33a78b85868ebfa14b0d3d1abad8b5c093761a55c38881859bed5

def fiberZData3 : Dense :=
  [0, 0, 1]

def fiberPData0 : Dense := unpack109 159 0x395f450aae4ff17bf715858670f611f0f0497cb63f6eaeaa7a41fae37ecca4f58c6dca073dc43a6c3641304bcc4618e65693c6c17c24b872fec3ca2c644b7b5c2ef2600c65936c59b09735f6ac6937747d57a8bbeaef9ac491413108cec75b5695f125ebecbb507d0e92946d2536e4846189b75645ba36b134002d0f11b5b867e5c0b3fcb57af

def fiberPData1 : Dense := unpack109 159 0xb0776326a72be6ab3b72ee3e0e8b0b43cc72fafc77f90e05e885dd05e58beb47a93ecdd67769cb4b53e137adc4eb824a16a1806a30108a3bb7769719fe8c0648fc497f076f22f23a47b5ddaf71d111cbcaf8d4a9818aabc77418d97d06b0adad01bcfd1b99fb0ff6140440009b0d58988623d09e0066737f12f0477987596df69467077ea251f

def fiberPData2 : Dense := unpack109 81 0xbfe203d31fbe0c1d23e69e16ac22a0f641c5f3f153e6b5835404bc75a142d437c269046608ed1c6ab5d61a986cfc780bf2c729715c1c771c751d5ef62edaccc069e41f270

def fiberZ : Fin 4 → Dense := ![fiberZData0, fiberZData1, fiberZData2, fiberZData3]
def fiberP : Fin 3 → Dense := ![fiberPData0, fiberPData1, fiberPData2]

private theorem kspec_c0 : KSpec (densePoly (fiberCoordinates 0)) kvC0 80 109 := KSpec.ofUnpack109 _ _
private theorem kspec_c1 : KSpec (densePoly (fiberCoordinates 1)) kvC1 80 109 := KSpec.ofUnpack109 _ _
private theorem kspec_c2 : KSpec (densePoly (fiberCoordinates 2)) kvC2 80 109 := KSpec.ofUnpack109 _ _
private theorem kspec_c3 : KSpec (densePoly (fiberCoordinates 3)) kvC3 80 109 := KSpec.ofUnpack109 _ _
private theorem kspec_c4 : KSpec (densePoly (fiberCoordinates 4)) kvC4 80 109 := KSpec.ofUnpack109 _ _
private theorem kspec_c5 : KSpec (densePoly (fiberCoordinates 5)) kvC5 2 2 := KSpec.raw [0, 1]

private theorem kspec_z0 : KSpec (densePoly (fiberZ 0)) kvZ0 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_z1 : KSpec (densePoly (fiberZ 1)) kvZ1 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_z2 : KSpec (densePoly (fiberZ 2)) kvZ2 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_z3 : KSpec (densePoly (fiberZ 3)) kvZ3 3 2 := KSpec.raw [0, 0, 1]

private theorem kspec_p0 : KSpec (densePoly (fiberP 0)) kvP0 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_p1 : KSpec (densePoly (fiberP 1)) kvP1 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_p2 : KSpec (densePoly (fiberP 2)) kvP2 81 109 := KSpec.ofUnpack109 _ _

private theorem check_sub_eq {a b : Dense} (ha : allLt109 a) (h : densePoly a = densePoly b) :
    denseCheckZero (denseAdd a (denseNeg b)) = true := by
  apply denseCheckZero_of_densePoly_eq_zero (allLt109_add ha (allLt109_neg _))
  rw [densePoly_add, densePoly_neg, h, add_neg_cancel]

theorem fiberZ_check : ∀ i : Fin 4,
    denseCheckZero (denseAdd (fiberZ i) (denseNeg (fiberZFormula i))) = true := by
  have hk := kronZP_ok
  rw [kronZPBool] at hk
  simp only [Bool.and_eq_true] at hk
  rw [fiberZ, fiberZFormula]
  exact vec4_forall2 (P := fun a b => denseCheckZero (denseAdd a (denseNeg b)) = true)
    (check_sub_eq (allLt109_unpack109 _ _) (by
      rw [densePoly_add, densePoly_mulFast, densePoly_mulFast]
      exact (KSpec.ofUnpack109 159 0x3a1773e4591eda446c6f721b806c93223fdc83ba49e1affabfce985c2dac41844a079b59b6ce94c3443ad6a71ea23e18923730046a9c99041810c823982759b12f63cdbc837f951892eb52d6008e80deffac76087cf58b917fd5666ea1f2d1a2a95ffec76ec00f18855bb111145d8e21d40fc5e107944a9b8dba992e75b6698a74bb1a0604a2b).eq'
        ((kspec_c0.mul kspec_c0).add (kspec_c3.mul kspec_c3))
        (by decide) (by decide) hk.1.1.1.1.1.1))
    (check_sub_eq (allLt109_unpack109 _ _) (by
      rw [densePoly_add, densePoly_mulFast, densePoly_mulFast]
      exact (KSpec.ofUnpack109 159 0x11531460da55a502a0935d0291e7dc179130f62c4931a59a855d8b8f31def10b8259ab18263937453b6bb621ca1e1cbb549f8cd9a6df78b45e13bf3c62205c32a7b505e60460981f1daf47a99797c75e1496ec93aae296f6a52c4ee3db040d907ae54bc9d773c4a3a518b03984b9cc4b54efd1fec4efe00df5f28c2c925d83b7dcbb82136cf7fc).eq'
        ((kspec_c1.mul kspec_c1).add (kspec_c4.mul kspec_c4))
        (by decide) (by decide) hk.1.1.1.1.1.2))
    (check_sub_eq (allLt109_unpack109 _ _) (by
      rw [densePoly_mulFast]
      exact (KSpec.ofUnpack109 159 0x10d6795b42580bd70a94528dd000df451fbd03b83c024a17b4502bc92bbcdaf6d54b8c93cf70240aabaf196a8f7f5a6ca0ea3eca647ff98ee0c35ebd1e84190a17bfb4234ecf56cb96dcf8d7ba639444e1a1502f473362779d7b012874e4c7ba100748b0bdfab741849264f3a33a78b85868ebfa14b0d3d1abad8b5c093761a55c38881859bed5).eq'
        (kspec_c2.mul kspec_c2)
        (by decide) (by decide) hk.1.1.1.1.2))
    (check_sub_eq (allLt109_cons (by decide) (allLt109_cons (by decide) (allLt109_cons (by decide) allLt109_nil))) (by
      rw [densePoly_mulFast]
      exact (KSpec.raw [0, 0, 1]).eq' (kspec_c5.mul kspec_c5)
        (by decide) (by decide) hk.1.1.1.2))

theorem fiberP_check : ∀ i : Fin 3,
    denseCheckZero (denseAdd (fiberP i) (denseNeg (fiberPFormula i))) = true := by
  have hk := kronZP_ok
  rw [kronZPBool] at hk
  simp only [Bool.and_eq_true] at hk
  rw [fiberP, fiberPFormula]
  exact vec3_forall2 (P := fun a b => denseCheckZero (denseAdd a (denseNeg b)) = true)
    (check_sub_eq (allLt109_unpack109 _ _) (by
      rw [densePoly_mulFast]
      exact (KSpec.ofUnpack109 159 0x395f450aae4ff17bf715858670f611f0f0497cb63f6eaeaa7a41fae37ecca4f58c6dca073dc43a6c3641304bcc4618e65693c6c17c24b872fec3ca2c644b7b5c2ef2600c65936c59b09735f6ac6937747d57a8bbeaef9ac491413108cec75b5695f125ebecbb507d0e92946d2536e4846189b75645ba36b134002d0f11b5b867e5c0b3fcb57af).eq'
        (kspec_c0.mul kspec_c3) (by decide) (by decide) hk.1.1.2))
    (check_sub_eq (allLt109_unpack109 _ _) (by
      rw [densePoly_mulFast]
      exact (KSpec.ofUnpack109 159 0xb0776326a72be6ab3b72ee3e0e8b0b43cc72fafc77f90e05e885dd05e58beb47a93ecdd67769cb4b53e137adc4eb824a16a1806a30108a3bb7769719fe8c0648fc497f076f22f23a47b5ddaf71d111cbcaf8d4a9818aabc77418d97d06b0adad01bcfd1b99fb0ff6140440009b0d58988623d09e0066737f12f0477987596df69467077ea251f).eq'
        (kspec_c1.mul kspec_c4) (by decide) (by decide) hk.1.2))
    (check_sub_eq (allLt109_unpack109 _ _) (by
      rw [densePoly_mulFast]
      exact (KSpec.ofUnpack109 81 0xbfe203d31fbe0c1d23e69e16ac22a0f641c5f3f153e6b5835404bc75a142d437c269046608ed1c6ab5d61a986cfc780bf2c729715c1c771c751d5ef62edaccc069e41f270).eq'
        (kspec_c2.mul kspec_c5) (by decide) (by decide) hk.2))

theorem fiberZ_sound (i : Fin 4) : densePoly (fiberZ i) = fiberPolyEval (z i) := by
  have h := denseCheckZero_sound _ (fiberZ_check i)
  rw [densePoly_add, densePoly_neg, fiberZFormula_sound] at h
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h)

theorem fiberP_sound (i : Fin 3) : densePoly (fiberP i) = fiberPolyEval (p i) := by
  have h := denseCheckZero_sound _ (fiberP_check i)
  rw [densePoly_add, densePoly_neg, fiberPFormula_sound] at h
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h)

def fiberN (i j : Fin 3) : Dense :=
  denseAdd (denseScale ((seedN 0 i j : ZMod 109).val) (fiberZ 0))
    (denseAdd (denseScale ((seedN 1 i j : ZMod 109).val) (fiberZ 1))
      (denseAdd (denseScale ((seedN 2 i j : ZMod 109).val) (fiberZ 2))
        (denseScale ((seedN 3 i j : ZMod 109).val) (fiberZ 3))))

theorem fiberN_sound (i j : Fin 3) :
    densePoly (fiberN i j) = fiberPolyEval (polyN seedN i j) := by
  simp [fiberN, densePoly_add, densePoly_scale, fiberZ_sound, polyN,
    Fin.sum_univ_succ]

def fiberM : Matrix (Fin 6) (Fin 6) Dense :=
  ![![[], fiberP 2, denseNeg (fiberP 1), fiberN 0 0, fiberN 0 1, fiberN 0 2],
    ![denseNeg (fiberP 2), [], fiberP 0, fiberN 1 0, fiberN 1 1, fiberN 1 2],
    ![fiberP 1, denseNeg (fiberP 0), [], fiberN 2 0, fiberN 2 1, fiberN 2 2],
    ![denseNeg (fiberN 0 0), denseNeg (fiberN 1 0), denseNeg (fiberN 2 0),
      [], denseNeg (fiberP 2), fiberP 1],
    ![denseNeg (fiberN 0 1), denseNeg (fiberN 1 1), denseNeg (fiberN 2 1),
      fiberP 2, [], denseNeg (fiberP 0)],
    ![denseNeg (fiberN 0 2), denseNeg (fiberN 1 2), denseNeg (fiberN 2 2),
      denseNeg (fiberP 1), fiberP 0, []]]

private theorem fm_z : densePoly [] = fiberPolyEval 0 := by simp [densePoly]
private theorem fm_p (k : Fin 3) : densePoly (fiberP k) = fiberPolyEval (p k) := fiberP_sound k
private theorem fm_np (k : Fin 3) : densePoly (denseNeg (fiberP k)) = fiberPolyEval (-p k) := by
  rw [densePoly_neg, map_neg, fiberP_sound]
private theorem fm_1p (k : Fin 3) : densePoly (fiberP k) = fiberPolyEval (1 * p k) := by
  rw [one_mul, fiberP_sound]
private theorem fm_n1p (k : Fin 3) : densePoly (denseNeg (fiberP k)) = fiberPolyEval (-1 * p k) := by
  rw [densePoly_neg, neg_one_mul, map_neg, fiberP_sound]
private theorem fm_n (i j : Fin 3) : densePoly (fiberN i j) = fiberPolyEval (1 * polyN seedN i j) := by
  rw [one_mul, fiberN_sound]
private theorem fm_nn (i j : Fin 3) : densePoly (denseNeg (fiberN i j)) = fiberPolyEval (-1 * polyN seedN i j) := by
  rw [densePoly_neg, neg_one_mul, map_neg, fiberN_sound]

theorem fiberM_sound : ∀ i j : Fin 6, densePoly (fiberM i j) = fiberPolyEval (seedM i j) := by
  rw [fiberM, seedM, calM]
  exact mat6_forall2 (P := fun d m => densePoly d = fiberPolyEval m)
    (vec6_forall2 (P := fun d m => densePoly d = fiberPolyEval m) fm_z (fm_1p 2) (fm_n1p 1) (fm_n 0 0) (fm_n 0 1) (fm_n 0 2))
    (vec6_forall2 (P := fun d m => densePoly d = fiberPolyEval m) (fm_n1p 2) fm_z (fm_1p 0) (fm_n 1 0) (fm_n 1 1) (fm_n 1 2))
    (vec6_forall2 (P := fun d m => densePoly d = fiberPolyEval m) (fm_1p 1) (fm_n1p 0) fm_z (fm_n 2 0) (fm_n 2 1) (fm_n 2 2))
    (vec6_forall2 (P := fun d m => densePoly d = fiberPolyEval m) (fm_nn 0 0) (fm_nn 1 0) (fm_nn 2 0) fm_z (fm_np 2) (fm_p 1))
    (vec6_forall2 (P := fun d m => densePoly d = fiberPolyEval m) (fm_nn 0 1) (fm_nn 1 1) (fm_nn 2 1) (fm_p 2) fm_z (fm_np 0))
    (vec6_forall2 (P := fun d m => densePoly d = fiberPolyEval m) (fm_nn 0 2) (fm_nn 1 2) (fm_nn 2 2) (fm_np 1) (fm_p 0) fm_z)

def fiberB (i j : Fin 5) : Dense :=
  denseAdd
    (denseAdd (fiberM (Fin.castSucc i) (Fin.castSucc j))
      (denseScale ((seedC_row j : ZMod 109).val) (fiberM (Fin.castSucc i) 5)))
    (denseScale ((seedC_row i : ZMod 109).val) (fiberM 5 (Fin.castSucc j)))

theorem fiberB_sound (i j : Fin 5) : densePoly (fiberB i j) = fiberPolyEval (seedB i j) := by
  simp only [fiberB, densePoly_add, densePoly_scale, fiberM_sound, seedB,
    map_add, map_mul, fiberPolyEval_C, ZMod.natCast_zmod_val]

def fiberB01 : Dense := unpack109 159 0xb0cfc36a5503e3468a4f18d81b5f424ca690e4c970e335af990ef78c09c9ddf5323deefe524e331d241951d84d7964938f5de3c8834ac4ce19ff34253bf07951c9db1d876afb90897f5a0820b7beeb6deb76610a3f4e196553645937c2a613c321e688e8489be6a240b00f467bb1781d470e4ad1cce4d7410614a76b8f971a5e800a0251d63be

def fiberB02 : Dense := unpack109 159 0xaeaa873af7bc961403ed9af35cfe2b7882ba2332b7bef84d8b094f1a879dbf9fb819a32713da9968a35895a0a57ff0e47a42db65ded71d68953080467ffb1f31625080bbe63240dba2bae81e8a1411208dbf71d85613a3bbae67f72323fa11b52c8d52a10dcdd9cdb3eef3f08d96615c4a0b03cf6c4b94585d21467ff3b7c0cb4d8ff2c4eaf83

def fiberB03 : Dense := unpack109 159 0x7f3f8465c052eb6c6081784e5604e37237f9929d7d805e0286ff683b28daea80dbb61e7895b4992c70ab7a362052d066652a6e42807a27dcbadb72addc53c3a547617f194adc581ba5c09e3919f5230439681a2ff5e9db010d2f83e341b93eb71b16d6c3d1ddf36ddc3898e203b142058c32e158f9c556df2b5d262538fea718ea7aaa92b7d47

def fiberB04 : Dense := unpack109 159 0x6476047512b70e51cc867f5bb8cb04fb4431f57a19dd432f1acc923d0970f65f2e0dbd021decc6a2c7c4b62aa9c568882f285789f58159051a39680a33480e943bf0ecc65655e78cc42ec17ae7c6379852d5ec0e6b56f658826413ba8999b90ce486b192073ef290c2870dbff0647ce71045fc5ecffea90008d67ec5b746aa0ba2f787ab086aa

def fiberB12 : Dense := unpack109 159 0xe52787e35d3791625aad48e2f8620e8beccb54ca3d7e174add8aa1229a21edae6307ca060096f42238a89285f886622f8821fc38923c8baa833acb8f2714161aaada0c1db10c8eed666802ac7f4009ed21926b35bd483c8c45c7cdcb424cb56528c5d25db201a13592c6b0addb5eaeaab07e31c252fee3173710ed7c08db299b1318d5fbcdd0e

def fiberB13 : Dense := unpack109 159 0x165a54b4fba08e579136f927d8883f2b5ed494d83976c187fc79693fccb11ebabf0029931cc146a0bb1751d67497e72aff45630ca446e3a62924cf041818e83449b53382df445fb5799d3a6d1441c7798d9bef96eb3813157fdd4e2da347c8b084b0c2557a47207a2314715fe9d14f7a06264d4129781b8b79011547204223a3c4ba2aceda29a

def fiberB14 : Dense := unpack109 159 0xb4f87c9f858c7c6f3694e19b2889cf317d9fbd793b5a3ad61d16ecfa9a1ffa3dfed86134fc665adcab7084f59b334e7d8f1c7f6bf1e50427ff5bb15084d60cae40fb5e3bff64874eef6594f1413158b525163346a49b4af663937c7550644766172cf33a515f23e2ed5b4c4d547af44ef67e241e7e96666702c4969b92ba2596de6c6db6dc792

def fiberB23 : Dense := unpack109 159 0x3e40c5cc616b9cd5eb44d2fdfcad6001742e9da1344472b7293ede855fab859d307a8ce0d7ecf679cc55c39af07d08fd7b0d273df60d17d011f693d8abced18c10bbece9ba90cd1f36fecbc35134050147dafc1260f3e644263b198bb39dd3c70126fdde8e3edf15a8711420446156bfb87a2d7eb8e1211d2bc1525ae8ab8e4d124e151d0f8c5

def fiberB24 : Dense := unpack109 159 0xf6b2e5ff5267152a7c0ce71b60d03f774b8cf2d95b418eda6e833dcd3cc336d22cea6245c9da6e5737a58b91d95b34b8b447b622bd7c810a97b707c504546cb954fb3f67e45c0eb19d4657c669c02e3a8704927ad2025bb30758c13b1aeca14baae8e4ee84795955f7a5d71f10192b0676a28272b82b6eca2474aee93996a3c244c99939ea246

def fiberB34 : Dense := unpack109 159 0x1061a69b220187662b237499b35f6f80d4260fe9ed6a7137510347652053d32a039f0e4311ceb6729e6e176028eed551ad3e06f5b9e2f6a11b77061a78089dadcc899c7fa3df466cdd578c2a65a4e488406654b3ed0e2a78d6a0762aee803a988f2066bccac4d56f1c4e24c09869a9bb8cda304a4b3e8436a490e61dbe111bd3dcd8f1613e31f9

def fiberBComputed : Matrix (Fin 5) (Fin 5) Dense :=
  ![![[], fiberB01, fiberB02, fiberB03, fiberB04],
    ![denseNeg fiberB01, [], fiberB12, fiberB13, fiberB14],
    ![denseNeg fiberB02, denseNeg fiberB12, [], fiberB23, fiberB24],
    ![denseNeg fiberB03, denseNeg fiberB13, denseNeg fiberB23, [], fiberB34],
    ![denseNeg fiberB04, denseNeg fiberB14, denseNeg fiberB24, denseNeg fiberB34, []]]

private theorem zval_0 : (0 : ℕ) = ((0 : ℤ) : ZMod 109).val := by decide
private theorem zval_1 : (1 : ℕ) = ((1 : ℤ) : ZMod 109).val := by decide
private theorem zval_2 : (2 : ℕ) = ((2 : ℤ) : ZMod 109).val := by decide
private theorem zval_m1 : (108 : ℕ) = ((-1 : ℤ) : ZMod 109).val := by decide
private theorem zval_m2 : (107 : ℕ) = ((-2 : ℤ) : ZMod 109).val := by decide

private theorem seedNVal_eq : ∀ (k : Fin 4) (i j : Fin 3),
    seedNVal k i j = (seedN k i j : ZMod 109).val :=
  fin4_cases
    (fin3_cases
      (fin3_cases zval_2 zval_1 zval_2)
      (fin3_cases zval_m2 zval_1 zval_1)
      (fin3_cases zval_1 zval_2 zval_0))
    (fin3_cases
      (fin3_cases zval_2 zval_m1 zval_0)
      (fin3_cases zval_m2 zval_m1 zval_1)
      (fin3_cases zval_0 zval_0 zval_m1))
    (fin3_cases
      (fin3_cases zval_m2 zval_2 zval_0)
      (fin3_cases zval_1 zval_m2 zval_0)
      (fin3_cases zval_0 zval_0 zval_1))
    (fin3_cases
      (fin3_cases zval_2 zval_m2 zval_0)
      (fin3_cases zval_1 zval_m2 zval_1)
      (fin3_cases zval_1 zval_0 zval_1))

private theorem seedCVal_eq : ∀ i : Fin 5, seedCVal i = (seedC_row i : ZMod 109).val :=
  fin5_cases (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem kspec_fiberN (i j : Fin 3) :
    KSpec (densePoly (fiberN i j)) (kvN i j) 159
      (seedNVal 0 i j * 109 + 1 + (seedNVal 1 i j * 109 + 1 +
        (seedNVal 2 i j * 109 + 1 + (seedNVal 3 i j * 2 + 1)))) := by
  rw [fiberN, densePoly_add, densePoly_add, densePoly_add,
    densePoly_scale, densePoly_scale, densePoly_scale, densePoly_scale,
    ← seedNVal_eq 0 i j, ← seedNVal_eq 1 i j, ← seedNVal_eq 2 i j, ← seedNVal_eq 3 i j]
  exact (kspec_z0.scale _).add ((kspec_z1.scale _).add ((kspec_z2.scale _).add (kspec_z3.scale _)))

private theorem kspec_fiberN_u (i j : Fin 3) :
    KSpec (densePoly (fiberN i j)) (kvN i j) 159 47500 := by
  apply (kspec_fiberN i j).mono le_rfl
  have hle : ∀ k : Fin 4, seedNVal k i j ≤ 108 := by
    intro k; rw [seedNVal_eq]; exact Nat.le_of_lt_succ (ZMod.val_lt _)
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  omega

private theorem kspec_zero_m : KSpec (densePoly []) 0 159 5130100 :=
  KSpec.zero.mono (by decide) (by decide)
private theorem kspec_p0_m : KSpec (densePoly (fiberP 0)) kvP0 159 5130100 :=
  kspec_p0.mono (by decide) (by decide)
private theorem kspec_p1_m : KSpec (densePoly (fiberP 1)) kvP1 159 5130100 :=
  kspec_p1.mono (by decide) (by decide)
private theorem kspec_p2_m : KSpec (densePoly (fiberP 2)) kvP2 159 5130100 :=
  kspec_p2.mono (by decide) (by decide)
private theorem kspec_p0_neg_m : KSpec (densePoly (denseNeg (fiberP 0))) (108 * kvP0) 159 5130100 := by
  rw [densePoly_neg]; exact kspec_p0.neg.mono (by decide) (by decide)
private theorem kspec_p1_neg_m : KSpec (densePoly (denseNeg (fiberP 1))) (108 * kvP1) 159 5130100 := by
  rw [densePoly_neg]; exact kspec_p1.neg.mono (by decide) (by decide)
private theorem kspec_p2_neg_m : KSpec (densePoly (denseNeg (fiberP 2))) (108 * kvP2) 159 5130100 := by
  rw [densePoly_neg]; exact kspec_p2.neg.mono (by decide) (by decide)
private theorem kspec_n_m (i j : Fin 3) : KSpec (densePoly (fiberN i j)) (kvN i j) 159 5130100 :=
  (kspec_fiberN_u i j).mono (by decide) (by decide)
private theorem kspec_n_neg_m (i j : Fin 3) : KSpec (densePoly (denseNeg (fiberN i j))) (108 * kvN i j) 159 5130100 := by
  rw [densePoly_neg]; exact (kspec_fiberN_u i j).neg.mono (by decide) (by decide)

private theorem kspec_fiberM : ∀ i j : Fin 6,
    KSpec (densePoly (fiberM i j)) (kvM i j) 159 5130100 := by
  rw [fiberM, kvM]
  exact mat6_forall2 (P := fun d n => KSpec (densePoly d) n 159 5130100)
    (vec6_forall2 (P := fun d n => KSpec (densePoly d) n 159 5130100) kspec_zero_m kspec_p2_m kspec_p1_neg_m (kspec_n_m 0 0) (kspec_n_m 0 1) (kspec_n_m 0 2))
    (vec6_forall2 (P := fun d n => KSpec (densePoly d) n 159 5130100) kspec_p2_neg_m kspec_zero_m kspec_p0_m (kspec_n_m 1 0) (kspec_n_m 1 1) (kspec_n_m 1 2))
    (vec6_forall2 (P := fun d n => KSpec (densePoly d) n 159 5130100) kspec_p1_m kspec_p0_neg_m kspec_zero_m (kspec_n_m 2 0) (kspec_n_m 2 1) (kspec_n_m 2 2))
    (vec6_forall2 (P := fun d n => KSpec (densePoly d) n 159 5130100) (kspec_n_neg_m 0 0) (kspec_n_neg_m 1 0) (kspec_n_neg_m 2 0) kspec_zero_m kspec_p2_neg_m kspec_p1_m)
    (vec6_forall2 (P := fun d n => KSpec (densePoly d) n 159 5130100) (kspec_n_neg_m 0 1) (kspec_n_neg_m 1 1) (kspec_n_neg_m 2 1) kspec_p2_m kspec_zero_m kspec_p0_neg_m)
    (vec6_forall2 (P := fun d n => KSpec (densePoly d) n 159 5130100) (kspec_n_neg_m 0 2) (kspec_n_neg_m 1 2) (kspec_n_neg_m 2 2) kspec_p1_neg_m kspec_p0_m kspec_zero_m)

private theorem kspec_fiberB (i j : Fin 5) :
    KSpec (densePoly (fiberB i j)) (kvB i j) 159 60000000 := by
  rw [fiberB, densePoly_add, densePoly_add, densePoly_scale, densePoly_scale,
    ← seedCVal_eq j, ← seedCVal_eq i]
  have h := ((kspec_fiberM (Fin.castSucc i) (Fin.castSucc j)).add
    ((kspec_fiberM (Fin.castSucc i) 5).scale (seedCVal j))).add
    ((kspec_fiberM 5 (Fin.castSucc j)).scale (seedCVal i))
  apply h.mono (by simp)
  have hle : ∀ k : Fin 5, seedCVal k ≤ 5 :=
    fin5_cases (by decide) (by decide) (by decide) (by decide) (by decide)
  have hci := hle i; have hcj := hle j
  omega

private theorem allLt109_fiberBComputed : ∀ i j : Fin 5, allLt109 (fiberBComputed i j) := by
  rw [fiberBComputed]
  exact mat5_forall (P := allLt109)
    (vec5_forall (P := allLt109) allLt109_nil (allLt109_unpack109 _ _) (allLt109_unpack109 _ _) (allLt109_unpack109 _ _) (allLt109_unpack109 _ _))
    (vec5_forall (P := allLt109) (allLt109_neg _) allLt109_nil (allLt109_unpack109 _ _) (allLt109_unpack109 _ _) (allLt109_unpack109 _ _))
    (vec5_forall (P := allLt109) (allLt109_neg _) (allLt109_neg _) allLt109_nil (allLt109_unpack109 _ _) (allLt109_unpack109 _ _))
    (vec5_forall (P := allLt109) (allLt109_neg _) (allLt109_neg _) (allLt109_neg _) allLt109_nil (allLt109_unpack109 _ _))
    (vec5_forall (P := allLt109) (allLt109_neg _) (allLt109_neg _) (allLt109_neg _) (allLt109_neg _) allLt109_nil)

private theorem kspec_b01 : KSpec (densePoly (fiberBComputed 0 1)) kvB01 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_b02 : KSpec (densePoly (fiberBComputed 0 2)) kvB02 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_b03 : KSpec (densePoly (fiberBComputed 0 3)) kvB03 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_b04 : KSpec (densePoly (fiberBComputed 0 4)) kvB04 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_b12 : KSpec (densePoly (fiberBComputed 1 2)) kvB12 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_b13 : KSpec (densePoly (fiberBComputed 1 3)) kvB13 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_b14 : KSpec (densePoly (fiberBComputed 1 4)) kvB14 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_b23 : KSpec (densePoly (fiberBComputed 2 3)) kvB23 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_b24 : KSpec (densePoly (fiberBComputed 2 4)) kvB24 159 109 := KSpec.ofUnpack109 _ _
private theorem kspec_b34 : KSpec (densePoly (fiberBComputed 3 4)) kvB34 159 109 := KSpec.ofUnpack109 _ _

theorem fiberBComputed_check : ∀ i j : Fin 5, i < j →
    denseCheckZero (denseAdd (fiberBComputed i j) (denseNeg (fiberB i j))) = true := by
  have hk := kronB_ok
  rw [kronBBool] at hk
  simp only [Bool.and_eq_true] at hk
  exact fin5_lt_cases
    (check_sub_eq (allLt109_fiberBComputed 0 1) (kspec_b01.eq' (kspec_fiberB 0 1) (by decide) (by decide) hk.1.1.1.1.1.1.1.1.1))
    (check_sub_eq (allLt109_fiberBComputed 0 2) (kspec_b02.eq' (kspec_fiberB 0 2) (by decide) (by decide) hk.1.1.1.1.1.1.1.1.2))
    (check_sub_eq (allLt109_fiberBComputed 0 3) (kspec_b03.eq' (kspec_fiberB 0 3) (by decide) (by decide) hk.1.1.1.1.1.1.1.2))
    (check_sub_eq (allLt109_fiberBComputed 0 4) (kspec_b04.eq' (kspec_fiberB 0 4) (by decide) (by decide) hk.1.1.1.1.1.1.2))
    (check_sub_eq (allLt109_fiberBComputed 1 2) (kspec_b12.eq' (kspec_fiberB 1 2) (by decide) (by decide) hk.1.1.1.1.1.2))
    (check_sub_eq (allLt109_fiberBComputed 1 3) (kspec_b13.eq' (kspec_fiberB 1 3) (by decide) (by decide) hk.1.1.1.1.2))
    (check_sub_eq (allLt109_fiberBComputed 1 4) (kspec_b14.eq' (kspec_fiberB 1 4) (by decide) (by decide) hk.1.1.1.2))
    (check_sub_eq (allLt109_fiberBComputed 2 3) (kspec_b23.eq' (kspec_fiberB 2 3) (by decide) (by decide) hk.1.1.2))
    (check_sub_eq (allLt109_fiberBComputed 2 4) (kspec_b24.eq' (kspec_fiberB 2 4) (by decide) (by decide) hk.1.2))
    (check_sub_eq (allLt109_fiberBComputed 3 4) (kspec_b34.eq' (kspec_fiberB 3 4) (by decide) (by decide) hk.2))

theorem fiberBComputed_sound (i j : Fin 5) (hij : i < j) :
    densePoly (fiberBComputed i j) = fiberPolyEval (seedB i j) := by
  have h := denseCheckZero_sound _ (fiberBComputed_check i j hij)
  rw [densePoly_add, densePoly_neg, fiberB_sound] at h
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h)

def fiberPfTerm (a b c d : Fin 5) : Dense :=
  denseAdd (denseAdd (denseMulFast 6 (fiberBComputed a b) (fiberBComputed c d))
    (denseNeg (denseMulFast 6 (fiberBComputed a c) (fiberBComputed b d))))
      (denseMulFast 6 (fiberBComputed a d) (fiberBComputed b c))

private theorem allLt109_fiberPfTerm (a b c d : Fin 5) : allLt109 (fiberPfTerm a b c d) :=
  allLt109_add
    (allLt109_add
      (allLt109_mulFast 6 (allLt109_fiberBComputed a b) (allLt109_fiberBComputed c d))
      (allLt109_neg _))
    (allLt109_mulFast 6 (allLt109_fiberBComputed a d) (allLt109_fiberBComputed b c))

theorem fiberPfTerm_sound (a b c d : Fin 5) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    densePoly (fiberPfTerm a b c d) =
      fiberPolyEval (seedB a b * seedB c d - seedB a c * seedB b d +
        seedB a d * seedB b c) := by
  simp only [fiberPfTerm, densePoly_add, densePoly_mulFast, densePoly_neg]
  rw [fiberBComputed_sound a b hab, fiberBComputed_sound c d hcd,
    fiberBComputed_sound a c (hab.trans hbc), fiberBComputed_sound b d (hbc.trans hcd),
    fiberBComputed_sound a d (hab.trans (hbc.trans hcd)), fiberBComputed_sound b c hbc]
  simp only [map_add, map_neg, map_mul, sub_eq_add_neg]

def fiberPfaffians : Fin 5 → Dense :=
  ![fiberPfTerm 1 2 3 4, denseNeg (fiberPfTerm 0 2 3 4), fiberPfTerm 0 1 3 4,
    denseNeg (fiberPfTerm 0 1 2 4), fiberPfTerm 0 1 2 3]

theorem fiberPfaffians_sound : ∀ i : Fin 5,
    densePoly (fiberPfaffians i) = fiberPolyEval (seedPf5 i) := by
  rw [fiberPfaffians, seedPf5, pf5]
  exact vec5_forall2 (P := fun d m => densePoly d = fiberPolyEval m)
    (fiberPfTerm_sound 1 2 3 4 (by decide) (by decide) (by decide))
    (by rw [densePoly_neg, map_neg]; exact congrArg Neg.neg (fiberPfTerm_sound 0 2 3 4 (by decide) (by decide) (by decide)))
    (fiberPfTerm_sound 0 1 3 4 (by decide) (by decide) (by decide))
    (by rw [densePoly_neg, map_neg]; exact congrArg Neg.neg (fiberPfTerm_sound 0 1 2 4 (by decide) (by decide) (by decide)))
    (fiberPfTerm_sound 0 1 2 3 (by decide) (by decide) (by decide))

def fiberQuadric : Dense :=
  denseAdd
    (denseAdd (denseMulFast 6 (fiberCoordinates 0) (fiberCoordinates 0))
      (denseNeg (denseMulFast 6 (fiberCoordinates 3) (fiberCoordinates 3))))
    (denseScale 2 (denseAdd (denseMulFast 6 (fiberCoordinates 1) (fiberCoordinates 1))
      (denseNeg (denseMulFast 6 (fiberCoordinates 4) (fiberCoordinates 4)))))

theorem fiberQuadric_sound : densePoly fiberQuadric = fiberPolyEval seedQ := by
  simp [fiberQuadric, densePoly_add, densePoly_mulFast, densePoly_neg, densePoly_scale,
    seedQ, qMap, d0, d1, fiberPolyEval_X, map_ofNat, pow_two, sub_eq_add_neg]

def fiberRelationQuotients : Fin 6 → Dense :=
  ![fiberRelationQuotient0, fiberRelationQuotient1, fiberRelationQuotient2,
    fiberRelationQuotient3, fiberRelationQuotient4, fiberRelationQuotient5]

def fiberRelations : Fin 6 → Dense :=
  ![fiberPfaffians 0, fiberPfaffians 1, fiberPfaffians 2,
    fiberPfaffians 3, fiberPfaffians 4, fiberQuadric]

theorem fiberRelations_sound : ∀ i : Fin 6,
    densePoly (fiberRelations i) = fiberPolyEval (QcrSeedTrace.seedGeneratorsZ i) := by
  rw [fiberRelations, QcrSeedTrace.seedGeneratorsZ]
  exact vec6_forall2 (P := fun d m => densePoly d = fiberPolyEval m)
    (fiberPfaffians_sound 0) (fiberPfaffians_sound 1) (fiberPfaffians_sound 2)
    (fiberPfaffians_sound 3) (fiberPfaffians_sound 4) fiberQuadric_sound

private theorem allLt109_fiberQuadric : allLt109 fiberQuadric :=
  allLt109_add
    (allLt109_add (allLt109_mulFast 6 (allLt109_fiberCoordinates 0) (allLt109_fiberCoordinates 0))
      (allLt109_neg _))
    (allLt109_scale _ _)

private theorem rel_pf_pos {a b c d : Fin 5} {q : Dense}
    {vab vcd vac vbd vad vbc vq : ℕ}
    (hab : KSpec (densePoly (fiberBComputed a b)) vab 159 109)
    (hcd : KSpec (densePoly (fiberBComputed c d)) vcd 159 109)
    (hac : KSpec (densePoly (fiberBComputed a c)) vac 159 109)
    (hbd : KSpec (densePoly (fiberBComputed b d)) vbd 159 109)
    (had : KSpec (densePoly (fiberBComputed a d)) vad 159 109)
    (hbc : KSpec (densePoly (fiberBComputed b c)) vbc 159 109)
    (hq : KSpec (densePoly q) vq 237 109)
    (hchk : checkEqMod109 318 (vab * vcd + vad * vbc) (vac * vbd + kvPoly * vq) = true) :
    denseCheckZero (denseAdd (fiberPfTerm a b c d)
      (denseNeg (denseMulFast 6 fiberPolynomialCoeffs q))) = true := by
  apply check_sub_eq (allLt109_fiberPfTerm a b c d)
  rw [fiberPfTerm, densePoly_add, densePoly_add, densePoly_neg,
    densePoly_mulFast, densePoly_mulFast, densePoly_mulFast, densePoly_mulFast]
  have h := ((hab.mul hcd).add (had.mul hbc)).eq'
    ((hac.mul hbd).add (kspec_fiberPolynomialCoeffs.mul hq))
    (by decide) (by decide) hchk
  linear_combination h

private theorem rel_pf_neg {a b c d : Fin 5} {q : Dense}
    {vab vcd vac vbd vad vbc vq : ℕ}
    (hab : KSpec (densePoly (fiberBComputed a b)) vab 159 109)
    (hcd : KSpec (densePoly (fiberBComputed c d)) vcd 159 109)
    (hac : KSpec (densePoly (fiberBComputed a c)) vac 159 109)
    (hbd : KSpec (densePoly (fiberBComputed b d)) vbd 159 109)
    (had : KSpec (densePoly (fiberBComputed a d)) vad 159 109)
    (hbc : KSpec (densePoly (fiberBComputed b c)) vbc 159 109)
    (hq : KSpec (densePoly q) vq 237 109)
    (hchk : checkEqMod109 318 (vac * vbd) (vab * vcd + vad * vbc + kvPoly * vq) = true) :
    denseCheckZero (denseAdd (denseNeg (fiberPfTerm a b c d))
      (denseNeg (denseMulFast 6 fiberPolynomialCoeffs q))) = true := by
  apply check_sub_eq (allLt109_neg _)
  rw [densePoly_neg, fiberPfTerm, densePoly_add, densePoly_add, densePoly_neg,
    densePoly_mulFast, densePoly_mulFast, densePoly_mulFast, densePoly_mulFast]
  have h := (hac.mul hbd).eq'
    (((hab.mul hcd).add (had.mul hbc)).add (kspec_fiberPolynomialCoeffs.mul hq))
    (by decide) (by decide) hchk
  linear_combination h

theorem fiberRelations_check : ∀ i : Fin 6,
    denseCheckZero (denseAdd (fiberRelations i)
      (denseNeg (denseMulFast 6 fiberPolynomialCoeffs (fiberRelationQuotients i)))) = true := by
  have hk := kronRel_ok
  rw [kronRelBool] at hk
  simp only [Bool.and_eq_true] at hk
  rw [fiberRelations, fiberRelationQuotients]
  exact vec6_forall2 (P := fun r q => denseCheckZero (denseAdd r (denseNeg (denseMulFast 6 fiberPolynomialCoeffs q))) = true)
    (by
      rw [fiberPfaffians, vec5_0n]
      exact rel_pf_pos kspec_b12 kspec_b34 kspec_b13 kspec_b24 kspec_b14 kspec_b23
        (KSpec.ofUnpack109 237 0xccd53b4e37c704479b311fd7dcc87c26cf7c2b656279cb0e0363f02c6db7a56225b9fdf251f79487d37a56403f571deb5852d397518fbb5445c37d615ba3d12113b7718861b6daba0e5c2ce101c0ffc534eed5bd30b33d1d6b1a125ed745fb414d8dcc28e223a386c7bd2a4916cd4fbabe6320adc4ea20334eda196d4f2b573b94b6163d42e80794ce410de810d6ba024718ca5becc841743e4daeb3a2a05697a1c607eebc10cd2d21d045ab9491352a4d53af7d191e874e48749a3d936e11c1dad7cd57f999a8930) hk.1.1.1.1.1)
    (by
      rw [fiberPfaffians, vec5_1n]
      exact rel_pf_neg kspec_b02 kspec_b34 kspec_b03 kspec_b24 kspec_b04 kspec_b23
        (KSpec.ofUnpack109 237 0x468783ac4182fd2f21837db777aa1ee1453b060b1f247a4e1a6ac9f09d3fd73276e9412b5f654856bc541b43e264697c00226451be3fbd271fb51b7f7648f0a371ad3db626126b105e716f18fcad07886b4c578cd15fe60720fabe092f03842fc16f1a198554c83312588450e7203e9a467e264d6d141630381f1efd1f1e832d4987a518bd03490aa1db15e21c9463ed76298fa8e48cb352981f162faa42d126b766d07644af350ea414a20f411290197af3701079936dd651c06c403f762e884a997d560a3a12f28) hk.1.1.1.1.2)
    (by
      rw [fiberPfaffians, vec5_2n]
      exact rel_pf_pos kspec_b01 kspec_b34 kspec_b03 kspec_b14 kspec_b04 kspec_b13
        (KSpec.ofUnpack109 237 0xd24cad593feba79a3b69d1a6ba789975bee1442555e5f681afb3a18c36422c85b5ac4dd32850986133892d6058b92dba87d28e5d859f4515030952e83e4cf9f5e6997c0ab2477ead7b0b2ba9672c5cb0856dbd97fcea22b8bb87d6c9c1855d1f2f063e71833c7ec1cdc0d5a8c31773f2853ac6f224d2a2506db05e0115e2f78308237101d3c57cf2115812e49c52500352eae46a79bb468011da5f5c3ef669f7ad2cfc60bad763e7171923b5f52a0703d7150b0d21202ad6005038cfb3c5262b1fdfe873bc79ef2d6) hk.1.1.1.2)
    (by
      rw [fiberPfaffians, vec5_3n]
      exact rel_pf_neg kspec_b01 kspec_b24 kspec_b02 kspec_b14 kspec_b04 kspec_b12
        (KSpec.ofUnpack109 237 0x7cf1406dfe7fbc98bd8e2b676539d7ceffcc626b820141f3098c2a7707f04bed91d37cd1c0e989bf38ae6d34e9c7944fc967159854965a0276ae7657f1ef9705adcf0e5e066e194e67d8a66534d3860f02741cf492b65b1c14c4900563db33be84a1133db9e33f76aa6fef70a6b0bedf1c4aa2f6f09130bbb5c47063d04a4f7f905371086d580e026581495ecc5f5a0050752d84c5bc0e2439ddb27c886f430fc79065e3be6a77ee087ff51ab32341808d9435b967e401d5394d0f454a6831a71ab51c96f4db946ee) hk.1.1.2)
    (by
      rw [fiberPfaffians, vec5_4n]
      exact rel_pf_pos kspec_b01 kspec_b23 kspec_b02 kspec_b13 kspec_b03 kspec_b12
        (KSpec.ofUnpack109 237 0xa59005d181a288903a74580a0dd2f92115d44851a5e24771cbf03a9fed3208a1013ba09f6d9146afae4ed030785ffd67f42b99a9ea2663cfe67238611c1901adba2b1b10ea37b4c053d863cf1c9fec658ee842645a5b1b3e052e9610191047aaeb04791f927ff0879e75db6290913fe434801c4e39b5b40748fb1378ecf9f38bd6f4e4052dc2f66501affef0eaba07e904b513cb4868099f65165642ca3d043e8cdffd20a5db8ae01dd564c250b8d1ec048b97593011fd4a967beab6e977dde9751cc0035f537cdbe) hk.1.2)
    (by
      apply check_sub_eq allLt109_fiberQuadric
      rw [fiberQuadric, fiberRelationQuotient5, densePoly_add, densePoly_add, densePoly_neg, densePoly_scale,
        densePoly_add, densePoly_neg, densePoly_mulFast, densePoly_mulFast,
        densePoly_mulFast, densePoly_mulFast, densePoly_mulFast]
      have h := ((kspec_c0.mul kspec_c0).add ((kspec_c1.mul kspec_c1).scale 2)).eq'
        (((kspec_c3.mul kspec_c3).add ((kspec_c4.mul kspec_c4).scale 2)).add
          (kspec_fiberPolynomialCoeffs.mul (KSpec.ofUnpack109 79 0x852ec88ded3c31509bcc216b7e7d3e7202d9dd8b3538cdeef451d752099ef146336e09722f2247d983c210dfc2351e126705260ce17b9b1a771140a0de0723458f622)))
        (by decide) (by decide) hk.2
      linear_combination h)

theorem fiberRelations_eq (i : Fin 6) :
    fiberPolyEval (QcrSeedTrace.seedGeneratorsZ i) =
      fiberPolynomial * densePoly (fiberRelationQuotients i) := by
  have h := denseCheckZero_sound _ (fiberRelations_check i)
  rw [densePoly_add, densePoly_neg, densePoly_mulFast, fiberRelations_sound] at h
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, fiberPolynomial] using h)

noncomputable section

/-- A separable degree-eighty algebra certified by the explicit fiber equations. -/
def FiberRoot := AdjoinRoot fiberPolynomial

instance : CommRing FiberRoot := inferInstanceAs (CommRing (AdjoinRoot fiberPolynomial))

instance : Algebra SeedField FiberRoot :=
  inferInstanceAs (Algebra SeedField (AdjoinRoot fiberPolynomial))

instance fiberRoot_free : Module.Free SeedField FiberRoot :=
  fiberPolynomial_monic.free_adjoinRoot

instance fiberRoot_finite : Module.Finite SeedField FiberRoot :=
  fiberPolynomial_monic.finite_adjoinRoot

theorem fiberRoot_finrank : Module.finrank SeedField FiberRoot = 80 :=
  (finrank_quotient_span_eq_natDegree (f := fiberPolynomial)).trans fiberPolynomial_natDegree

instance fiberRoot_reduced : IsReduced FiberRoot := by
  change IsReduced (Polynomial SeedField ⧸ Ideal.span {fiberPolynomial})
  exact (Ideal.isRadical_iff_quotient_reduced _).mp
    (isRadical_iff_span_singleton.mp fiberPolynomial_separable.squarefree.isRadical)

def fiberPolyEval109 : MvPolynomial (Fin 6) SeedField →ₐ[SeedField] Polynomial SeedField :=
  MvPolynomial.aeval (fun i ↦ densePoly (fiberCoordinates i))

theorem fiberPolyEval109_map (f : MvPolynomial (Fin 6) ℤ) :
    fiberPolyEval109 (MvPolynomial.map (Int.castRingHom SeedField) f) = fiberPolyEval f := by
  change MvPolynomial.eval₂ Polynomial.C _ (MvPolynomial.map _ f) = _
  rw [MvPolynomial.eval₂_map]
  rfl

def fiberRootMap : MvPolynomial (Fin 6) SeedField →ₐ[SeedField] FiberRoot :=
  (AdjoinRoot.mkₐ fiberPolynomial).comp fiberPolyEval109

theorem fiberRelations_root_zero (i : Fin 6) :
    fiberRootMap (MvPolynomial.map (Int.castRingHom SeedField)
      (QcrSeedTrace.seedGeneratorsZ i)) = 0 := by
  change AdjoinRoot.mk fiberPolynomial (fiberPolyEval109
    (MvPolynomial.map (Int.castRingHom SeedField) (QcrSeedTrace.seedGeneratorsZ i))) = 0
  rw [fiberPolyEval109_map, fiberRelations_eq, map_mul, AdjoinRoot.mk_self, zero_mul]

theorem fiberRootMap_generators (i : Fin 6) :
    fiberRootMap (QcrSeedTraceST.curveGenerators i) = 0 := by
  have h := fiberRelations_root_zero i
  fin_cases i <;>
    simpa [QcrSeedTraceST.curveGenerators, QcrSeedTrace.seedGeneratorsZ,
      QcrSeedTrace.seedQ109] using h

def seedCurveToRoot : QcrSeedTraceST.SeedCurve →ₐ[SeedField] FiberRoot :=
  Ideal.Quotient.liftₐ QcrSeedTraceST.curveIdeal fiberRootMap (by
    intro f hf
    have h : QcrSeedTraceST.curveIdeal ≤ RingHom.ker fiberRootMap.toRingHom := by
      rw [QcrSeedTraceST.curveIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact fiberRootMap_generators i
    exact h hf)

theorem seedCurveToRoot_mk (f : MvPolynomial (Fin 6) SeedField) :
    seedCurveToRoot (QcrSeedTraceST.curveMap f) = fiberRootMap f := rfl

def fiberRootMk : Polynomial SeedField →+* FiberRoot := AdjoinRoot.mk fiberPolynomial

theorem fiberRootMap_X (i : Fin 6) :
    fiberRootMap (MvPolynomial.X i) =
      fiberRootMk (densePoly (fiberCoordinates i)) := by
  change fiberRootMk (fiberPolyEval109 (MvPolynomial.X i)) = _
  exact congrArg fiberRootMk (MvPolynomial.aeval_X _ i)

theorem fiberEll0_check : denseCheckZero
    (denseAdd (denseAdd (fiberCoordinates 0) (fiberCoordinates 2)) (fiberCoordinates 4)) =
      true := by
  apply denseCheckZero_of_densePoly_eq_zero
  · exact allLt109_add (allLt109_add (allLt109_fiberCoordinates 0) (allLt109_fiberCoordinates 2))
      (allLt109_fiberCoordinates 4)
  · simp only [densePoly_add]
    exact ((kspec_c0.add kspec_c2).add kspec_c4).eq' KSpec.zero
      (by decide) (by decide) (and_get1 kronEll_ok)

theorem fiberEll1_check : denseCheckZero
    (denseAdd
      (denseAdd (denseAdd (fiberCoordinates 1) (fiberCoordinates 3)) (fiberCoordinates 5))
      [108]) = true := by
  apply denseCheckZero_of_densePoly_eq_zero
  · exact allLt109_add
      (allLt109_add (allLt109_add (allLt109_fiberCoordinates 1) (allLt109_fiberCoordinates 3))
        (allLt109_fiberCoordinates 5))
      (allLt109_cons (by decide) allLt109_nil)
  · simp only [densePoly_add, densePoly, Nat.cast_ofNat, mul_zero, add_zero]
    rw [show (108 : ZMod 109) = -1 by decide, map_neg, map_one]
    have heq := ((kspec_c1.add kspec_c3).add kspec_c5).eq' KSpec.one
      (by decide) (by decide) (and_get2 kronEll_ok)
    rw [heq, add_neg_cancel]

theorem seedCurveToRoot_ell0 : seedCurveToRoot seedEll0 = 0 := by
  have h := denseCheckZero_sound _ fiberEll0_check
  rw [densePoly_add, densePoly_add] at h
  change fiberRootMap (MvPolynomial.X 0 + MvPolynomial.X 2 + MvPolynomial.X 4) = 0
  rw [map_add, map_add, fiberRootMap_X, fiberRootMap_X, fiberRootMap_X,
    ← map_add, ← map_add, h, map_zero]

theorem seedCurveToRoot_ell1 : seedCurveToRoot seedEll1 = 1 := by
  have h := denseCheckZero_sound _ fiberEll1_check
  simp only [densePoly_add, densePoly_single, Nat.cast_ofNat] at h
  rw [show (108 : ZMod 109) = -1 by decide, map_neg, map_one] at h
  have h' := sub_eq_zero.mp (show densePoly (fiberCoordinates 1) +
      densePoly (fiberCoordinates 3) + densePoly (fiberCoordinates 5) - 1 = 0 by
    simpa only [sub_eq_add_neg] using h)
  change fiberRootMap (MvPolynomial.X 1 + MvPolynomial.X 3 + MvPolynomial.X 5) = 1
  rw [map_add, map_add, fiberRootMap_X, fiberRootMap_X, fiberRootMap_X,
    ← map_add, ← map_add, h', map_one]

theorem seedAffineIdeal_eq : seedAffineIdeal = Ideal.span {seedEll1 - 1} := by
  rw [seedAffineIdeal, affineParameterIdeal, Ideal.map_span, Set.image_singleton,
    map_sub, map_one, seedParameterMap_X1]

def seedAffineToRoot : SeedCurveAffine0 →+* FiberRoot :=
  Ideal.Quotient.lift seedAffineIdeal seedCurveToRoot.toRingHom (by
    intro f hf
    have h : seedAffineIdeal ≤ RingHom.ker seedCurveToRoot.toRingHom := by
      rw [seedAffineIdeal_eq, Ideal.span_le]
      rintro _ ⟨⟩
      change seedCurveToRoot (seedEll1 - 1) = 0
      rw [map_sub, map_one, seedCurveToRoot_ell1, sub_self]
    exact h hf)

theorem seedAffineToRoot_mk (q : QcrSeedTraceST.SeedCurve) :
    seedAffineToRoot (seedAffineMap q) = seedCurveToRoot q := rfl

def fiberPrimitive : FiberRoot := AdjoinRoot.root fiberPolynomial

theorem seedAffineToRoot_C (c : SeedField) :
    seedAffineToRoot (algebraMap (Polynomial SeedField) SeedCurveAffine0 (Polynomial.C c)) =
      algebraMap SeedField FiberRoot c := by
  rw [seedAffine_algebraMap_C, seedAffineToRoot_mk]
  exact seedCurveToRoot.commutes c

theorem seedAffineToRoot_X5 :
    seedAffineToRoot (seedAffineMap (QcrSeedTraceST.curveMap (MvPolynomial.X 5))) =
      fiberPrimitive := by
  rw [seedAffineToRoot_mk, seedCurveToRoot_mk, fiberRootMap_X]
  change fiberRootMk (densePoly [0, 1]) = fiberPrimitive
  simp only [densePoly, Nat.cast_one, Nat.cast_zero, map_zero, map_one,
    mul_zero, add_zero, mul_one, zero_add]
  rfl

theorem seedAffineToRoot_surjective : Function.Surjective seedAffineToRoot := by
  intro z
  obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective (show AdjoinRoot fiberPolynomial from z)
  let c : SeedField →+* SeedCurveAffine0 :=
    (seedAffineMap.comp QcrSeedTraceST.curveMap.toRingHom).comp MvPolynomial.C
  let a := seedAffineMap (QcrSeedTraceST.curveMap (MvPolynomial.X 5))
  refine ⟨P.eval₂ c a, ?_⟩
  rw [Polynomial.hom_eval₂]
  have hc : seedAffineToRoot.comp c = algebraMap SeedField FiberRoot := by
    ext k
    change seedAffineToRoot (seedAffineMap (QcrSeedTraceST.curveMap (MvPolynomial.C k))) = _
    rw [← seedAffine_algebraMap_C]
    exact seedAffineToRoot_C k
  rw [hc]
  have ha : seedAffineToRoot a = fiberPrimitive := seedAffineToRoot_X5
  rw [ha]
  change Polynomial.aeval (AdjoinRoot.root fiberPolynomial) P = z
  rw [AdjoinRoot.aeval_eq]
  exact hP

/-- The seed field with the projection parameter specialized to zero. -/
def SeedPointField := SeedField

instance : Field SeedPointField := inferInstanceAs (Field SeedField)
instance : Finite SeedPointField := inferInstanceAs (Finite SeedField)

def seedPointEval : Polynomial SeedField →+* SeedPointField := Polynomial.constantCoeff

instance seedPointAlgebra : Algebra (Polynomial SeedField) SeedPointField :=
  seedPointEval.toAlgebra

instance fiberRoot_pointAlgebra : Algebra SeedPointField FiberRoot :=
  inferInstanceAs (Algebra SeedField FiberRoot)

instance fiberRoot_pointPolyAlgebra : Algebra (Polynomial SeedField) FiberRoot :=
  ((algebraMap SeedField FiberRoot).comp Polynomial.constantCoeff).toAlgebra

instance fiberRoot_pointTower :
    IsScalarTower (Polynomial SeedField) SeedPointField FiberRoot :=
  IsScalarTower.of_algebraMap_eq (R := Polynomial SeedField)
    (S := SeedPointField) (A := FiberRoot) fun _ ↦ rfl

theorem seedAffineToRoot_polynomial (P : Polynomial SeedField) :
    seedAffineToRoot (algebraMap (Polynomial SeedField) SeedCurveAffine0 P) =
      algebraMap (Polynomial SeedField) FiberRoot P := by
  have h : seedAffineToRoot.comp (algebraMap (Polynomial SeedField) SeedCurveAffine0) =
      algebraMap (Polynomial SeedField) FiberRoot := by
    apply Polynomial.ringHom_ext
    · intro c
      change seedAffineToRoot (algebraMap (Polynomial SeedField) SeedCurveAffine0
        (Polynomial.C c)) = algebraMap SeedField FiberRoot (Polynomial.constantCoeff (Polynomial.C c))
      rw [seedAffineToRoot_C, Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]
    · change seedAffineToRoot (algebraMap (Polynomial SeedField) SeedCurveAffine0 Polynomial.X) =
        algebraMap SeedField FiberRoot (Polynomial.constantCoeff Polynomial.X)
      rw [seedAffine_algebraMap_X, seedAffineToRoot_mk, seedCurveToRoot_ell0,
        Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero, map_zero]
  exact RingHom.congr_fun h P

def seedAffinePointMap : SeedCurveAffine0 →ₐ[Polynomial SeedField] FiberRoot where
  toRingHom := seedAffineToRoot
  commutes' := seedAffineToRoot_polynomial

/-- The actual affine seed fiber at projection coordinate zero. -/
def SeedPointCurve := SeedPointField ⊗[Polynomial SeedField] SeedCurveAffine0

instance : CommRing SeedPointCurve :=
  inferInstanceAs (CommRing (SeedPointField ⊗[Polynomial SeedField] SeedCurveAffine0))

instance : Algebra (Polynomial SeedField) SeedPointCurve :=
  inferInstanceAs (Algebra (Polynomial SeedField)
    (SeedPointField ⊗[Polynomial SeedField] SeedCurveAffine0))

instance : Algebra SeedPointField SeedPointCurve :=
  inferInstanceAs (Algebra SeedPointField
    (SeedPointField ⊗[Polynomial SeedField] SeedCurveAffine0))

instance : IsScalarTower (Polynomial SeedField) SeedPointField SeedPointCurve :=
  inferInstanceAs (IsScalarTower (Polynomial SeedField) SeedPointField
    (SeedPointField ⊗[Polynomial SeedField] SeedCurveAffine0))

def seedPointBasis : Module.Basis ArtinianBasisIndex SeedPointField SeedPointCurve :=
  seedAffineBasis.baseChange SeedPointField

instance seedPointCurve_free : Module.Free SeedPointField SeedPointCurve :=
  Module.Free.of_basis seedPointBasis

instance seedPointCurve_finite : Module.Finite SeedPointField SeedPointCurve :=
  Module.Finite.of_basis seedPointBasis

theorem seedPointCurve_finrank : Module.finrank SeedPointField SeedPointCurve = 80 := by
  rw [Module.finrank_eq_card_basis seedPointBasis, artinianBasisIndex_card]

def seedPointMap : SeedCurveAffine0 →ₐ[Polynomial SeedField] SeedPointCurve :=
  Algebra.TensorProduct.includeRight

def seedPointToRoot : SeedPointCurve →ₐ[SeedPointField] FiberRoot :=
  AlgHom.liftEquiv (Polynomial SeedField) SeedPointField SeedCurveAffine0 FiberRoot seedAffinePointMap

theorem seedPointToRoot_map (a : SeedCurveAffine0) :
    seedPointToRoot (seedPointMap a) = seedAffineToRoot a := by
  change (1 : SeedPointField) • seedAffineToRoot a = _
  exact one_smul _ _

theorem seedPointToRoot_surjective : Function.Surjective seedPointToRoot := by
  intro z
  obtain ⟨a, ha⟩ := seedAffineToRoot_surjective z
  exact ⟨seedPointMap a, (seedPointToRoot_map a).trans ha⟩

instance fiberRoot_pointFinite : Module.Finite SeedPointField FiberRoot :=
  inferInstanceAs (Module.Finite SeedField FiberRoot)

theorem seedPointToRoot_bijective : Function.Bijective seedPointToRoot := by
  refine ⟨?_, seedPointToRoot_surjective⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank SeedPointField SeedPointCurve =
      Module.finrank SeedPointField FiberRoot from seedPointCurve_finrank.trans fiberRoot_finrank.symm)
    (f := seedPointToRoot.toLinearMap)).mpr
  exact seedPointToRoot_surjective

/-- The certified monogenic presentation is isomorphic to the actual rank-eighty fiber. -/
def seedPointEquiv : SeedPointCurve ≃ₐ[SeedPointField] FiberRoot :=
  AlgEquiv.ofBijective seedPointToRoot seedPointToRoot_bijective

instance seedPointCurve_reduced : IsReduced SeedPointCurve :=
  isReduced_of_injective seedPointToRoot seedPointToRoot_bijective.1

/-- The multiplication trace of a finite reduced algebra over a perfect field is nondegenerate. -/
theorem traceForm_nondegenerate_of_reduced (k A : Type*) [Field k] [PerfectField k]
    [CommRing A] [Algebra k A] [Module.Finite k A] [IsReduced A] :
    (Algebra.traceForm k A).Nondegenerate := by
  classical
  let : IsArtinianRing A := IsArtinianRing.of_finite k A
  let := Fintype.ofFinite (MaximalSpectrum A)
  let (m : MaximalSpectrum A) : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have (m : MaximalSpectrum A) : Module.Finite k (A ⧸ m.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k m.asIdeal).toLinearMap
      (Ideal.Quotient.mkₐ_surjective k m.asIdeal)
  let e : A ≃ₐ[k] ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal :=
    { toRingEquiv := (IsArtinianRing.equivPi A).toRingEquiv
      commutes' r := by ext m; rfl }
  have ht (a : A) : Algebra.trace k A a =
      ∑ m : MaximalSpectrum A, Algebra.trace k (A ⧸ m.asIdeal) (e a m) :=
    algebra_trace_eq_sum_of_equiv_pi (fun m : MaximalSpectrum A ↦ A ⧸ m.asIdeal) e a
  have hsep (x : A) (hx : ∀ y, Algebra.trace k A (x * y) = 0) : x = 0 := by
    apply e.injective
    rw [map_zero]
    funext m
    apply (traceForm_nondegenerate k (A ⧸ m.asIdeal)).1
    intro y
    change Algebra.trace k (A ⧸ m.asIdeal) (e x m * y) = 0
    have h := hx (e.symm (Pi.single m y))
    rw [ht] at h
    simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply] at h
    have hs : (∑ n : MaximalSpectrum A,
        Algebra.trace k (A ⧸ n.asIdeal) (e x n * (Pi.single m y : ∀ n : MaximalSpectrum A, A ⧸ n.asIdeal) n)) =
        Algebra.trace k (A ⧸ m.asIdeal) (e x m * y) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hn
        simp [Pi.single_eq_of_ne hn]
      · simp
    exact hs.symm.trans h
  constructor
  · exact hsep
  · intro x hx
    apply hsep x
    intro y
    simpa only [Algebra.traceForm_apply, mul_comm] using hx y

theorem traceMatrix_det_ne_zero_of_reduced {k A ι : Type*} [Field k] [PerfectField k]
    [CommRing A] [Algebra k A] [Module.Finite k A] [IsReduced A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k A) :
    (Algebra.traceMatrix k b).det ≠ 0 := by
  rw [Algebra.traceMatrix_of_basis, ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
  exact traceForm_nondegenerate_of_reduced k A

theorem seedPointBasis_apply (i : ArtinianBasisIndex) :
    seedPointBasis i = seedPointMap (seedAffineBasis i) := by
  change (seedAffineBasis.baseChange SeedPointField) i =
    (1 : SeedPointField) ⊗ₜ[Polynomial SeedField] seedAffineBasis i
  exact Module.Basis.baseChange_apply _ _ _

theorem seedPointMap_isBaseChange : IsBaseChange SeedPointField seedPointMap.toLinearMap :=
  TensorProduct.isBaseChange (Polynomial SeedField) SeedCurveAffine0 SeedPointField

theorem seedPointTraceMatrix_eq :
    Algebra.traceMatrix SeedPointField seedPointBasis =
      (Algebra.traceMatrix (Polynomial SeedField) seedAffineBasis).map seedPointEval :=
  @traceMatrix_eq_of_baseChange (Polynomial SeedField) SeedPointField
    SeedCurveAffine0 SeedPointCurve ArtinianBasisIndex
    inferInstance inferInstance inferInstance inferInstance
    seedPointAlgebra seedAffinePolynomialAlgebra inferInstance inferInstance inferInstance
    seedAffine_free seedAffine_finite seedPointMap seedPointMap_isBaseChange
    seedAffineBasis seedPointBasis seedPointBasis_apply

theorem seedPointTraceMatrix_det_ne_zero :
    (Algebra.traceMatrix SeedPointField seedPointBasis).det ≠ 0 :=
  traceMatrix_det_ne_zero_of_reduced seedPointBasis

theorem seedProjectionDiscriminant_at_zero :
    seedPointEval seedProjectionDiscriminant =
      (Algebra.traceMatrix SeedPointField seedPointBasis).det := by
  classical
  unfold seedProjectionDiscriminant
  rw [seedPointTraceMatrix_eq]
  exact RingHom.map_det seedPointEval _

/-- The projection trace discriminant is nonzero, certified at the fiber `t = 0`. -/
theorem seedProjectionDiscriminant_ne_zero : seedProjectionDiscriminant ≠ 0 := by
  intro h
  apply seedPointTraceMatrix_det_ne_zero
  rw [← seedProjectionDiscriminant_at_zero, h, map_zero]

/-- The projection discriminant can be inverted without losing specialization to the seed. -/
theorem localProjectionDiscriminant_mem :
    localProjectionDiscriminant ∈ seedRationalDenominators :=
  localProjectionDiscriminant_mem_iff.mpr seedProjectionDiscriminant_ne_zero

theorem seedProjectionDiscriminant_constantCoeff_ne_zero :
    seedProjectionDiscriminant.coeff 0 ≠ 0 := by
  intro h
  apply seedPointTraceMatrix_det_ne_zero
  rw [← seedProjectionDiscriminant_at_zero]
  exact h

/-- The discriminant is already invertible at the origin of the seed projection. -/
theorem localProjectionDiscriminant_constantCoeff_isUnit :
    IsUnit (localProjectionDiscriminant.coeff 0) := by
  apply (seedLocalEval_ne_zero_iff_isUnit _).mp
  rw [← Polynomial.coeff_map, localProjectionDiscriminant_specialize]
  exact seedProjectionDiscriminant_constantCoeff_ne_zero

theorem seedRationalCurveTraceMatrix_eq :
    Algebra.traceMatrix SeedRationalRing seedRationalCurveBasis =
      (Algebra.traceMatrix (Polynomial SeedLocalRing) localAffineBasis).map
        (algebraMap (Polynomial SeedLocalRing) SeedRationalRing) := by
  exact @traceMatrix_eq_of_baseChange (Polynomial SeedLocalRing) SeedRationalRing
    LocalCurveAffine0 SeedRationalCurve ArtinianBasisIndex
    inferInstance inferInstance inferInstance inferInstance
    inferInstance localAffinePolynomialAlgebra inferInstance inferInstance inferInstance
    localAffine_free localAffine_finite Algebra.TensorProduct.includeRight
    (TensorProduct.isBaseChange (Polynomial SeedLocalRing) LocalCurveAffine0 SeedRationalRing)
    localAffineBasis seedRationalCurveBasis (fun i ↦ Module.Basis.baseChange_apply _ _ i)

/-- The integral rational trace pairing has unit discriminant before either field specialization. -/
theorem seedRationalCurveTraceMatrix_det_isUnit :
    IsUnit (Algebra.traceMatrix SeedRationalRing seedRationalCurveBasis).det := by
  classical
  have h := IsLocalization.map_units SeedRationalRing
    (⟨localProjectionDiscriminant, localProjectionDiscriminant_mem⟩ : seedRationalDenominators)
  have hd : (Algebra.traceMatrix SeedRationalRing seedRationalCurveBasis).det =
      algebraMap (Polynomial SeedLocalRing) SeedRationalRing localProjectionDiscriminant := by
    rw [seedRationalCurveTraceMatrix_eq]
    exact (RingHom.map_det (algebraMap (Polynomial SeedLocalRing) SeedRationalRing) _).symm
  rw [hd]
  exact h

/-- The frozen generic fiber with the reciprocal projection coordinate as scalar action. -/
def ReciprocalCurveFiber := curveFiberAlgebra

instance : CommRing ReciprocalCurveFiber := inferInstanceAs (CommRing curveFiberAlgebra)

instance reciprocalFiberAlgebra : Algebra GenericFunctionField ReciprocalCurveFiber :=
  ((algebraMap (RatFunc PfaffianField) curveFiberAlgebra).comp ratFuncInv.toRingHom).toAlgebra

instance reciprocalFiberPolynomialAlgebra :
    Algebra (Polynomial PfaffianField) ReciprocalCurveFiber :=
  ((algebraMap GenericFunctionField ReciprocalCurveFiber).comp
    (algebraMap (Polynomial PfaffianField) GenericFunctionField)).toAlgebra

instance reciprocalFiberTower :
    IsScalarTower (Polynomial PfaffianField) GenericFunctionField ReciprocalCurveFiber :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

def genericAffineToReciprocal :
    GenericAffineCurve →ₐ[Polynomial PfaffianField] ReciprocalCurveFiber where
  toRingHom := curveAffine1ToFiber
  commutes' := curveAffine1ToFiber_polynomial

/-- The forward reciprocal map is linear for the explicitly twisted scalar structure. -/
def genericFiberToReciprocal : GenericProjectionFiber →ₐ[GenericFunctionField] ReciprocalCurveFiber :=
  AlgHom.liftEquiv (Polynomial PfaffianField) GenericFunctionField GenericAffineCurve
    ReciprocalCurveFiber genericAffineToReciprocal

theorem genericFiberToReciprocal_affine (a : GenericAffineCurve) :
    genericFiberToReciprocal (genericAffineToFiber a) = curveAffine1ToFiber a := by
  change (1 : GenericFunctionField) • (show ReciprocalCurveFiber from curveAffine1ToFiber a) = _
  exact one_smul _ _

def genericChart1Map : curveAffineRing1 →+* GenericProjectionFiber :=
  genericAffineToFiber.toRingHom.comp genericAffineCurveEquiv.toRingHom

theorem genericChart1Map_polynomial (P : Polynomial PfaffianField) :
    genericChart1Map (algebraMap (Polynomial PfaffianField) curveAffineRing1 P) =
      algebraMap GenericFunctionField GenericProjectionFiber
        (algebraMap (Polynomial PfaffianField) GenericFunctionField P) := by
  change genericAffineToFiber (genericAffineCurveEquiv
    (algebraMap (Polynomial PfaffianField) curveAffineRing1 P)) = _
  rw [genericAffineCurveEquiv.commutes, genericAffineToFiber.commutes,
    IsScalarTower.algebraMap_apply (Polynomial PfaffianField) GenericFunctionField
      GenericProjectionFiber]

theorem genericParameter_ne_zero :
    algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero ((IsFractionRing.injective
    (Polynomial PfaffianField) GenericFunctionField) (h.trans (map_zero _).symm))

theorem genericChart1Map_coordinate :
    genericChart1Map curveAffineCoordinate1 =
      algebraMap GenericFunctionField GenericProjectionFiber
        (algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X) := by
  exact (congrArg genericChart1Map (Polynomial.aeval_X curveAffineCoordinate1).symm).trans
    (genericChart1Map_polynomial Polynomial.X)

theorem genericChart1Map_coordinate_isUnit : IsUnit (genericChart1Map curveAffineCoordinate1) := by
  rw [genericChart1Map_coordinate]
  exact (isUnit_iff_ne_zero.mpr genericParameter_ne_zero).map
    (algebraMap GenericFunctionField GenericProjectionFiber)

def genericOverlap1Map : curveOverlapRing1 →+* GenericProjectionFiber :=
  IsLocalization.Away.lift curveAffineCoordinate1 genericChart1Map_coordinate_isUnit

theorem genericOverlap1Map_base (a : curveAffineRing1) :
    genericOverlap1Map (curveOverlapMap1 a) = genericChart1Map a :=
  IsLocalization.Away.lift_eq curveAffineCoordinate1 genericChart1Map_coordinate_isUnit a

def genericOverlap0Map : curveOverlapRing →+* GenericProjectionFiber :=
  genericOverlap1Map.comp curveOverlapEquiv.toRingHom

def genericChart0Map : curveAffineRing0 →+* GenericProjectionFiber :=
  genericOverlap0Map.comp curveOverlapMap0

theorem genericOverlap1Map_inverse :
    genericOverlap1Map (IsLocalization.Away.invSelf (S := curveOverlapRing1) curveAffineCoordinate1) =
      algebraMap GenericFunctionField GenericProjectionFiber
        (algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X)⁻¹ := by
  let t : GenericFunctionField := algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X
  have hm := congrArg genericOverlap1Map
    (IsLocalization.Away.mul_invSelf (S := curveOverlapRing1) curveAffineCoordinate1)
  change genericOverlap1Map (curveOverlapMap1 curveAffineCoordinate1 *
    IsLocalization.Away.invSelf (S := curveOverlapRing1) curveAffineCoordinate1) =
    genericOverlap1Map 1 at hm
  rw [map_mul, map_one, genericOverlap1Map_base, genericChart1Map_coordinate] at hm
  have hi : algebraMap GenericFunctionField GenericProjectionFiber t⁻¹ *
      algebraMap GenericFunctionField GenericProjectionFiber t = 1 := by
    rw [← map_mul, inv_mul_cancel₀ genericParameter_ne_zero, map_one]
  calc
    _ = 1 * genericOverlap1Map (IsLocalization.Away.invSelf (S := curveOverlapRing1) curveAffineCoordinate1) := (one_mul _).symm
    _ = _ := by rw [← hi, mul_assoc, hm, mul_one]

theorem genericChart0Map_coordinate :
    genericChart0Map curveAffineCoordinate0 =
      algebraMap GenericFunctionField GenericProjectionFiber
        (algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X)⁻¹ := by
  have h : curveOverlapEquiv (curveOverlapMap0 curveAffineCoordinate0) =
      IsLocalization.Away.invSelf (S := curveOverlapRing1) curveAffineCoordinate1 :=
    (curveOverlapTransition_base 1 curveAffineCoordinate0).trans
      (curveOverlapChartMap_coordinate 1)
  change genericOverlap1Map (curveOverlapEquiv (curveOverlapMap0 curveAffineCoordinate0)) = _
  rw [h]
  exact genericOverlap1Map_inverse

theorem genericChart0Map_constant (c : PfaffianField) :
    genericChart0Map (algebraMap PfaffianField curveAffineRing0 c) =
      algebraMap GenericFunctionField GenericProjectionFiber
        (algebraMap PfaffianField (RatFunc PfaffianField) c) := by
  change genericOverlap1Map
    (curveOverlapEquiv (algebraMap PfaffianField curveOverlapRing c)) = _
  rw [curveOverlapEquiv.commutes]
  change genericOverlap1Map
    (curveOverlapMap1 (algebraMap PfaffianField curveAffineRing1 c)) = _
  rw [genericOverlap1Map_base]
  exact (congrArg genericChart1Map (Polynomial.aeval_C curveAffineCoordinate1 c).symm).trans
    (genericChart1Map_polynomial (Polynomial.C c))

theorem genericChart0Map_polynomial (P : Polynomial PfaffianField) :
    genericChart0Map (algebraMap (Polynomial PfaffianField) curveAffineRing0 P) =
      algebraMap GenericFunctionField GenericProjectionFiber
        (ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P)) := by
  have h : genericChart0Map.comp (algebraMap (Polynomial PfaffianField) curveAffineRing0) =
      (algebraMap GenericFunctionField GenericProjectionFiber).comp
        (ratFuncInv.toRingHom.comp
          (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField))) := by
    apply Polynomial.ringHom_ext
    · intro c
      change genericChart0Map (Polynomial.aeval curveAffineCoordinate0 (Polynomial.C c)) =
        algebraMap GenericFunctionField GenericProjectionFiber
          (ratFuncInv (algebraMap PfaffianField (RatFunc PfaffianField) c))
      rw [Polynomial.aeval_C, ratFuncInv.commutes]
      exact genericChart0Map_constant c
    · change genericChart0Map (Polynomial.aeval curveAffineCoordinate0 Polynomial.X) =
        algebraMap GenericFunctionField GenericProjectionFiber
          (ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X))
      rw [Polynomial.aeval_X, ratFuncInv_X]
      exact genericChart0Map_coordinate
  exact DFunLike.congr_fun h P

theorem genericChart0Map_units (s : curveFiberSubmonoid) : IsUnit (genericChart0Map s.1) := by
  obtain ⟨p, hp, hs⟩ := s.2
  rw [← hs, genericChart0Map_polynomial]
  apply IsUnit.map _ (isUnit_iff_ne_zero.mpr ?_)
  intro h
  apply nonZeroDivisors.ne_zero hp
  have h' := ratFuncInv.injective (h.trans (map_zero ratFuncInv).symm)
  exact (IsFractionRing.injective (Polynomial PfaffianField) (RatFunc PfaffianField))
    (h'.trans (map_zero _).symm)

/-- The inverse ring map uses the reciprocal chart before localizing its projection parameter. -/
def reciprocalFiberToGeneric : ReciprocalCurveFiber →+* GenericProjectionFiber :=
  IsLocalization.lift (R := curveAffineRing0) (S := curveFiberAlgebra) (M := curveFiberSubmonoid)
    (g := genericChart0Map) genericChart0Map_units

theorem reciprocalFiberToGeneric_affine (a : curveAffineRing0) :
    reciprocalFiberToGeneric (curveAffine0ToFiber a) = genericChart0Map a :=
  IsLocalization.lift_eq (R := curveAffineRing0) (S := curveFiberAlgebra) genericChart0Map_units a

theorem reciprocalFiberToGeneric_scalar (r : RatFunc PfaffianField) :
    reciprocalFiberToGeneric (algebraMap (RatFunc PfaffianField) curveFiberAlgebra r) =
      algebraMap GenericFunctionField GenericProjectionFiber (ratFuncInv r) := by
  have h : reciprocalFiberToGeneric.comp
      (algebraMap (RatFunc PfaffianField) curveFiberAlgebra) =
      (algebraMap GenericFunctionField GenericProjectionFiber).comp ratFuncInv.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial PfaffianField))
    apply RingHom.ext
    intro P
    change reciprocalFiberToGeneric
      (algebraMap (RatFunc PfaffianField) curveFiberAlgebra
        (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P)) = _
    rw [← IsScalarTower.algebraMap_apply (Polynomial PfaffianField)
      (RatFunc PfaffianField) curveFiberAlgebra,
      IsScalarTower.algebraMap_apply (Polynomial PfaffianField) curveAffineRing0 curveFiberAlgebra]
    change reciprocalFiberToGeneric (curveAffine0ToFiber
      (algebraMap (Polynomial PfaffianField) curveAffineRing0 P)) = _
    rw [reciprocalFiberToGeneric_affine, genericChart0Map_polynomial]
    rfl
  exact DFunLike.congr_fun h r

def reciprocalFiberToGenericAlg : ReciprocalCurveFiber →ₐ[GenericFunctionField] GenericProjectionFiber where
  toRingHom := reciprocalFiberToGeneric
  commutes' r := by
    change reciprocalFiberToGeneric
      (algebraMap (RatFunc PfaffianField) curveFiberAlgebra (ratFuncInv r)) = _
    exact (reciprocalFiberToGeneric_scalar (ratFuncInv r)).trans
      (congrArg (algebraMap GenericFunctionField GenericProjectionFiber) (ratFuncInv_involutive r))

theorem reciprocalFiberToGeneric_overlap :
    reciprocalFiberToGeneric.comp curveOverlapToFiberRing = genericOverlap0Map := by
  apply IsLocalization.ringHom_ext (Submonoid.powers curveAffineCoordinate0)
  apply RingHom.ext
  intro a
  change reciprocalFiberToGeneric (curveOverlapToFiberRing (curveOverlapMap0 a)) = _
  rw [curveOverlapToFiberRing_map0, reciprocalFiberToGeneric_affine]
  rfl

theorem reciprocalFiberToGeneric_chart1 (a : curveAffineRing1) :
    reciprocalFiberToGeneric (curveAffine1ToFiber a) = genericChart1Map a := by
  change (reciprocalFiberToGeneric.comp curveOverlapToFiberRing) (curveOverlapChart1Map a) = _
  rw [reciprocalFiberToGeneric_overlap]
  change genericOverlap1Map (curveOverlapEquiv (curveOverlapEquiv.symm (curveOverlapMap1 a))) = _
  rw [AlgEquiv.apply_symm_apply, genericOverlap1Map_base]

theorem genericFiberToReciprocal_overlap :
    genericFiberToReciprocal.toRingHom.comp genericOverlap1Map =
      curveOverlapToFiberRing.comp curveOverlapEquiv.symm.toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers curveAffineCoordinate1)
  apply RingHom.ext
  intro a
  change genericFiberToReciprocal (genericOverlap1Map (curveOverlapMap1 a)) = _
  rw [genericOverlap1Map_base]
  exact genericFiberToReciprocal_affine a

theorem genericFiberToReciprocal_chart0 (a : curveAffineRing0) :
    genericFiberToReciprocal (genericChart0Map a) = curveAffine0ToFiber a := by
  change (genericFiberToReciprocal.toRingHom.comp genericOverlap1Map)
    (curveOverlapEquiv (curveOverlapMap0 a)) = _
  rw [genericFiberToReciprocal_overlap]
  change curveOverlapToFiberRing (curveOverlapEquiv.symm (curveOverlapEquiv (curveOverlapMap0 a))) = _
  rw [AlgEquiv.symm_apply_apply, curveOverlapToFiberRing_map0]

instance reciprocalFiberAffineAlgebra : Algebra curveAffineRing0 ReciprocalCurveFiber :=
  inferInstanceAs (Algebra curveAffineRing0 curveFiberAlgebra)

instance reciprocalFiberLocalization : IsLocalization (R := curveAffineRing0) curveFiberSubmonoid ReciprocalCurveFiber :=
  inferInstanceAs (IsLocalization (R := curveAffineRing0) curveFiberSubmonoid curveFiberAlgebra)

theorem genericFiberToReciprocal_comp_inverse :
    genericFiberToReciprocal.comp reciprocalFiberToGenericAlg =
      AlgHom.id GenericFunctionField ReciprocalCurveFiber := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (R := curveAffineRing0) curveFiberSubmonoid
  apply RingHom.ext
  intro a
  change genericFiberToReciprocal (reciprocalFiberToGeneric (curveAffine0ToFiber a)) = curveAffine0ToFiber a
  rw [reciprocalFiberToGeneric_affine, genericFiberToReciprocal_chart0]

theorem reciprocalFiberToGeneric_comp_forward :
    reciprocalFiberToGenericAlg.comp genericFiberToReciprocal =
      AlgHom.id GenericFunctionField GenericProjectionFiber := by
  apply (AlgHom.liftEquiv (Polynomial PfaffianField) GenericFunctionField GenericAffineCurve
    GenericProjectionFiber).symm.injective
  ext a
  change reciprocalFiberToGeneric (genericFiberToReciprocal (genericAffineToFiber a)) =
    genericAffineToFiber a
  rw [genericFiberToReciprocal_affine]
  exact reciprocalFiberToGeneric_chart1 a

/-- The full reciprocal generic-fiber equivalence, including its scalar twist. -/
def genericProjectionFiberEquiv : GenericProjectionFiber ≃ₐ[GenericFunctionField] ReciprocalCurveFiber :=
  AlgEquiv.ofAlgHom genericFiberToReciprocal reciprocalFiberToGenericAlg
    genericFiberToReciprocal_comp_inverse reciprocalFiberToGeneric_comp_forward

/-- Reciprocal chart change transports multiplication trace by parameter inversion. -/
theorem genericProjectionFiber_trace (a : GenericProjectionFiber) :
    Algebra.trace (RatFunc PfaffianField) curveFiberAlgebra (genericProjectionFiberEquiv a) =
      ratFuncInv (Algebra.trace GenericFunctionField GenericProjectionFiber a) := by
  let : Algebra GenericFunctionField curveFiberAlgebra := reciprocalFiberAlgebra
  have h := Algebra.trace_eq_of_ringEquiv
    (A := GenericFunctionField) (B := RatFunc PfaffianField) (C := curveFiberAlgebra)
    ratFuncInv.toRingEquiv (by rfl) (genericProjectionFiberEquiv a)
  have he := Algebra.trace_eq_of_algEquiv genericProjectionFiberEquiv a
  exact h.symm.trans (congrArg ratFuncInv he)

/-- Trace on the frozen fiber agrees with the integral rational trace in reciprocal coordinates. -/
theorem seedRationalCurve_trace_reciprocal (a : SeedRationalCurve) :
    Algebra.trace (RatFunc PfaffianField) curveFiberAlgebra
        (genericProjectionFiberEquiv (seedRationalCurveToGenericFiber a)) =
      ratFuncInv (seedRationalToGeneric (Algebra.trace SeedRationalRing SeedRationalCurve a)) := by
  rw [genericProjectionFiber_trace, seedRationalCurve_trace_generic]

theorem genericProjectionFiber_trace_eq_sum_of_isReduced (hred : IsReduced curveFiberAlgebra)
    (a : GenericProjectionFiber) :
    letI := Fintype.ofFinite (MaximalSpectrum curveFiberAlgebra)
    ratFuncInv (Algebra.trace GenericFunctionField GenericProjectionFiber a) =
      ∑ m : MaximalSpectrum curveFiberAlgebra,
        Algebra.trace (RatFunc PfaffianField) (curveFiberAlgebra ⧸ m.asIdeal)
          (Ideal.Quotient.mk m.asIdeal (genericProjectionFiberEquiv a)) := by
  rw [← genericProjectionFiber_trace]
  exact curveFiberAlgebra_trace_eq_sum_of_isReduced hred _

/-- Polynomial trace descent now applies directly to the frozen fiber, with its actual coordinate. -/
theorem reciprocal_trace_polynomial_specialization (a : SeedRationalCurve)
    (H : Polynomial PfaffianField)
    (h : Algebra.trace (RatFunc PfaffianField) curveFiberAlgebra
        (genericProjectionFiberEquiv (seedRationalCurveToGenericFiber a)) =
      ratFuncInv (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) H)) :
    ∃ H₀ : Polynomial SeedLocalRing,
      Polynomial.map seedLocalToField H₀ = H ∧
      Algebra.trace SeedFunctionField SeedGenericCurve (seedRationalCurveToSeedGeneric a) =
        algebraMap (Polynomial SeedField) SeedFunctionField (Polynomial.map seedLocalEval H₀) := by
  apply rationalCurve_trace_polynomial_specialization a H
  exact ratFuncInv.injective ((genericProjectionFiber_trace
    (seedRationalCurveToGenericFiber a)).symm.trans h)

/-- The differential factor accompanies the multiplication-trace coordinate change. -/
theorem genericProjectionFiber_trace_topForm (a : GenericProjectionFiber) :
    deRhamMap (ratFuncInv.restrictScalars QcrSymbols.GenericField).toAlgHom 3
        ((show RatFunc PfaffianField from
          Algebra.trace GenericFunctionField GenericProjectionFiber a) • ratFuncTopForm) =
      (Algebra.trace (RatFunc PfaffianField) curveFiberAlgebra (genericProjectionFiberEquiv a) *
        -((algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) Polynomial.X)⁻¹ ^ 2)) •
        ratFuncTopForm := by
  rw [genericProjectionFiber_trace]
  exact reciprocal_deRham_smul_topForm _

theorem isReduced_of_traceForm_nondegenerate (k A : Type*) [Field k] [CommRing A]
    [Algebra k A] (h : (Algebra.traceForm k A).Nondegenerate) : IsReduced A where
  eq_zero x hx := h.1 x fun y ↦
    (Algebra.isNilpotent_trace_of_isNilpotent ((Commute.all x y).isNilpotent_mul_right hx)).eq_zero

/-- A finite algebra with nondegenerate multiplication trace is étale, also over imperfect fields. -/
theorem etale_of_traceForm_nondegenerate (k A : Type*) [Field k] [CommRing A]
    [Algebra k A] [Module.Finite k A] (h : (Algebra.traceForm k A).Nondegenerate) :
    Algebra.Etale k A := by
  classical
  have : IsReduced A := isReduced_of_traceForm_nondegenerate k A h
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  let := Fintype.ofFinite (MaximalSpectrum A)
  let (m : MaximalSpectrum A) : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have (m : MaximalSpectrum A) : Module.Finite k (A ⧸ m.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k m.asIdeal).toLinearMap
      (Ideal.Quotient.mkₐ_surjective k m.asIdeal)
  let e : A ≃ₐ[k] ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal :=
    { toRingEquiv := (IsArtinianRing.equivPi A).toRingEquiv
      commutes' r := by ext m; rfl }
  have ht (a : A) : Algebra.trace k A a =
      ∑ m : MaximalSpectrum A, Algebra.trace k (A ⧸ m.asIdeal) (e a m) :=
    algebra_trace_eq_sum_of_equiv_pi (fun m : MaximalSpectrum A ↦ A ⧸ m.asIdeal) e a
  have hsep (m : MaximalSpectrum A) : Algebra.IsSeparable k (A ⧸ m.asIdeal) := by
    apply ((traceForm_nondegenerate_tfae k (A ⧸ m.asIdeal)).out 2 1).mp
    intro hz
    have hx : e.symm (Pi.single m 1) = 0 := by
      apply h.1
      intro y
      change Algebra.trace k A (e.symm (Pi.single m 1) * y) = 0
      rw [ht]
      apply Finset.sum_eq_zero
      intro n _
      simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply]
      by_cases hn : n = m
      · subst n
        rw [hz]
        rfl
      · simp [Pi.single_eq_of_ne hn]
    have hm := congrArg (fun z : A ↦ e z m) hx
    simp at hm
  have (m : MaximalSpectrum A) : Algebra.FormallyEtale k (A ⧸ m.asIdeal) :=
    Algebra.FormallyEtale.of_isSeparable k (A ⧸ m.asIdeal)
  have : Algebra.FormallyEtale k A := Algebra.FormallyEtale.of_equiv e.symm
  exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

theorem seedAffineToGeneric_isBaseChange :
    IsBaseChange SeedFunctionField seedAffineToGeneric.toLinearMap :=
  TensorProduct.isBaseChange (Polynomial SeedField) SeedCurveAffine0 SeedFunctionField

theorem seedGenericTraceMatrix_eq :
    Algebra.traceMatrix SeedFunctionField seedGenericCurveBasis =
      (Algebra.traceMatrix (Polynomial SeedField) seedAffineBasis).map
        (algebraMap (Polynomial SeedField) SeedFunctionField) :=
  @traceMatrix_eq_of_baseChange (Polynomial SeedField) SeedFunctionField
    SeedCurveAffine0 SeedGenericCurve ArtinianBasisIndex
    inferInstance inferInstance inferInstance inferInstance
    inferInstance seedAffinePolynomialAlgebra inferInstance inferInstance inferInstance
    seedAffine_free seedAffine_finite seedAffineToGeneric seedAffineToGeneric_isBaseChange
    seedAffineBasis seedGenericCurveBasis seedGenericCurveBasis_apply

theorem seedGenericTraceMatrix_det_ne_zero :
    (Algebra.traceMatrix SeedFunctionField seedGenericCurveBasis).det ≠ 0 := by
  classical
  have hd : (Algebra.traceMatrix SeedFunctionField seedGenericCurveBasis).det =
      algebraMap (Polynomial SeedField) SeedFunctionField seedProjectionDiscriminant := by
    rw [seedGenericTraceMatrix_eq]
    exact (RingHom.map_det (algebraMap (Polynomial SeedField) SeedFunctionField) _).symm
  rw [hd]
  exact fun h ↦ seedProjectionDiscriminant_ne_zero
    ((IsFractionRing.injective (Polynomial SeedField) SeedFunctionField)
      (h.trans (map_zero _).symm))

theorem seedGenericTraceForm_nondegenerate :
    (Algebra.traceForm SeedFunctionField SeedGenericCurve).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero seedGenericCurveBasis,
    ← Algebra.traceMatrix_of_basis]
  exact seedGenericTraceMatrix_det_ne_zero

instance seedGenericCurve_reduced : IsReduced SeedGenericCurve :=
  isReduced_of_traceForm_nondegenerate SeedFunctionField SeedGenericCurve
    seedGenericTraceForm_nondegenerate

instance seedGenericCurve_etale : Algebra.Etale SeedFunctionField SeedGenericCurve :=
  etale_of_traceForm_nondegenerate SeedFunctionField SeedGenericCurve
    seedGenericTraceForm_nondegenerate

theorem genericProjectionTraceMatrix_eq :
    Algebra.traceMatrix GenericFunctionField genericProjectionFiberBasis =
      (Algebra.traceMatrix (Polynomial SeedLocalRing) localAffineBasis).map localPolynomialToRat := by
  exact @traceMatrix_eq_of_baseChange (Polynomial SeedLocalRing) GenericFunctionField
    LocalCurveAffine0 GenericProjectionFiber ArtinianBasisIndex
    inferInstance inferInstance inferInstance inferInstance
    localPolynomialGenericRationalAlgebra localAffinePolynomialAlgebra
    localPolynomialGenericFiberAlgebra inferInstance localPolynomialGenericFiberRatTower
    localAffine_free localAffine_finite localAffineToGenericFiber
    localAffineToGenericFiber_isBaseChange localAffineBasis genericProjectionFiberBasis
    (fun i ↦ (genericProjectionFiberBasis_apply i).trans
      (congrArg genericAffineToFiber (localAffineToGenericCurve_basis i)).symm)

theorem genericProjectionTraceMatrix_det_ne_zero :
    (Algebra.traceMatrix GenericFunctionField genericProjectionFiberBasis).det ≠ 0 := by
  classical
  have hu : IsUnit (localPolynomialToRat localProjectionDiscriminant) := by
    rw [← seedRationalToGeneric_algebraMap]
    exact (IsLocalization.map_units SeedRationalRing
      (⟨localProjectionDiscriminant, localProjectionDiscriminant_mem⟩ : seedRationalDenominators)).map
      seedRationalToGeneric
  have hd : (Algebra.traceMatrix GenericFunctionField genericProjectionFiberBasis).det =
      localPolynomialToRat localProjectionDiscriminant := by
    rw [genericProjectionTraceMatrix_eq]
    exact (RingHom.map_det localPolynomialToRat _).symm
  rw [hd]
  exact hu.ne_zero

theorem genericProjectionTraceForm_nondegenerate :
    (Algebra.traceForm GenericFunctionField GenericProjectionFiber).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero genericProjectionFiberBasis,
    ← Algebra.traceMatrix_of_basis]
  exact genericProjectionTraceMatrix_det_ne_zero

instance genericProjectionFiber_reduced : IsReduced GenericProjectionFiber :=
  isReduced_of_traceForm_nondegenerate GenericFunctionField GenericProjectionFiber
    genericProjectionTraceForm_nondegenerate

/-- The certified seed fiber and free family imply reducedness of the frozen generic fiber. -/
theorem curveFiberAlgebra_isReduced : IsReduced curveFiberAlgebra :=
  isReduced_of_injective genericProjectionFiberEquiv.symm.toRingHom
    genericProjectionFiberEquiv.symm.injective

end

end QcrSeedTraceFinal
