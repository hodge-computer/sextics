import HodgeComputer.Constructions.PolynomialEncoding.KroneckerCheck
import Mathlib.RingTheory.Derivation.Basic

/-!
# Polynomial checks over the real cubic field

Reduce the coefficient of each arithmetic expression to the basis
1, h, h². We keep the three entries as expressions, so the shared
Kronecker theorem can check them without expanding a polynomial.
The only relation used is h³ + h² - 2h - 1 = 0.
The three checks in this file are from fqlx’s conjugate Klein solution.
Prepared with OpenAI Codex.
-/

namespace KleinRadix

open Lean.Grind.CommRing PolynomialEncoding.SignedExpressions
open PolynomialEncoding.KroneckerCheck

abbrev E := Expr

scoped instance : Add E := ⟨.add⟩
scoped instance : Neg E := ⟨.neg⟩
scoped instance : Sub E := ⟨.sub⟩
scoped instance : Mul E := ⟨.mul⟩
scoped instance : Pow E ℕ := ⟨.pow⟩
scoped instance (n : ℕ) : OfNat E n := ⟨.natCast n⟩

structure Triple where
  a : E
  b : E
  c : E

def scalar (x : E) : Triple := ⟨x, 0, 0⟩

def plus (x y : Triple) : Triple :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩

def minus (x y : Triple) : Triple :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩

def opp (x : Triple) : Triple := ⟨-x.a, -x.b, -x.c⟩

def times (x y : Triple) : Triple :=
  let d := x.b * y.c + x.c * y.b
  let e := x.c * y.c
  ⟨x.a * y.a + d - e,
   x.a * y.b + x.b * y.a + 2 * d - e,
   x.a * y.c + x.b * y.b + x.c * y.a - d + 3 * e⟩

def power (x : Triple) : ℕ → Triple
  | 0 => scalar 1
  | n+1 => times (power x n) x

/-- Variable 0 is h. Variable 1 is set to one on the affine chart.
The remaining variables retain their order. -/
def reduce : E → Triple
  | .var 0 => ⟨0, 1, 0⟩
  | .var 1 => scalar 1
  | .var (i+2) => scalar (.var i)
  | .num n => scalar (.num n)
  | .natCast n => scalar (.natCast n)
  | .intCast n => scalar (.intCast n)
  | .add x y => plus (reduce x) (reduce y)
  | .sub x y => minus (reduce x) (reduce y)
  | .neg x => opp (reduce x)
  | .mul x y => times (reduce x) (reduce y)
  | .pow x n => power (reduce x) n

variable {K : Type*} [CommRing K] (v : ℕ → K) (h : K)

theorem enum (n : ℕ) : (OfNat.ofNat n : E) = Expr.natCast n := rfl

theorem eval_add (x y : E) : ringEval v (x + y) = ringEval v x + ringEval v y := rfl

theorem eval_sub (x y : E) : ringEval v (x - y) = ringEval v x - ringEval v y := rfl

theorem eval_mul (x y : E) : ringEval v (x * y) = ringEval v x * ringEval v y := rfl

theorem eval_pow (x : E) (n : ℕ) : ringEval v (x ^ n) = ringEval v x ^ n := rfl

theorem eval_neg (x : E) : ringEval v (-x) = -ringEval v x := rfl

def eval (x : Triple) : K :=
  ringEval v x.a + ringEval v x.b * h + ringEval v x.c * h ^ 2

def point : ℕ → K
  | 0 => h
  | 1 => 1
  | i+2 => v i

theorem scalar_eval (x : E) : eval v h (scalar x) = ringEval v x := by
  simp [eval, scalar, enum, ringEval]

theorem times_eval (hh : h ^ 3 + h ^ 2 - 2 * h - 1 = 0) (x y : Triple) :
    eval v h (times x y) = eval v h x * eval v h y := by
  simp only [eval, times, eval_add, eval_sub, enum, ringEval, Nat.cast_ofNat]
  linear_combination
    (-(ringEval v x.b * ringEval v y.c + ringEval v x.c * ringEval v y.b) +
       (1 - h) * ringEval v x.c * ringEval v y.c) * hh

theorem power_eval (hh : h ^ 3 + h ^ 2 - 2 * h - 1 = 0) (x : Triple) (n : ℕ) :
    eval v h (power x n) = eval v h x ^ n := by
  induction n with
  | zero => rw [power, scalar_eval, pow_zero]; simp [ringEval]
  | succ n ih => rw [power, times_eval v h hh, ih, pow_succ]

theorem reduce_eval (hh : h ^ 3 + h ^ 2 - 2 * h - 1 = 0) (e : E) :
    eval v h (reduce e) = ringEval (point v h) e := by
  induction e with
  | var i =>
    match i with
    | 0 => simp [reduce, eval, ringEval, point]
    | 1 => simp [reduce, scalar_eval, ringEval, point]
    | i+2 => rw [reduce, scalar_eval]; rfl
  | num | natCast | intCast => rw [reduce, scalar_eval]; rfl
  | mul x y a b => rw [reduce, times_eval v h hh, a, b]; rfl
  | pow x n a => rw [reduce, power_eval v h hh, a]; rfl
  | add x y a b | sub x y a b =>
    rw [reduce, ringEval, ← a, ← b]
    simp only [eval, plus, minus, eval_add, eval_sub]
    ring
  | neg x a =>
    rw [reduce, ringEval, ← a]
    simp only [eval, opp, eval_neg]
    ring

def bound (d : ℕ) (_ : Fin 5) := d + 1

def digits (d b : ℕ) (e : E) : Bool :=
  varsInRange 5 e && (List.range 5).all (fun i => decide (exprDeg i e < d + 1)) &&
  decide (positiveMass 5 e (.natCast 0) < b) &&
  decide (negativeMass 5 e (.natCast 0) < b) &&
  decide (ringEval (fun i => (value (bound d) b i : ℤ)) e = 0)

theorem digits_zero {d b : ℕ} {e : E} (hb : 0 < b) (he : digits d b e = true) :
    ringEval v e = 0 := by
  simp only [digits, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hi, hd⟩, hp⟩, hn⟩, hx⟩ := he
  have heq := identity_of_kronecker v (bound d) b e (.natCast 0) hb hi rfl
    (fun i => hd i.val i.isLt) (fun _ => Nat.succ_pos d) hp hn (by
      simpa only [ringEval, Nat.cast_zero] using hx)
  simpa only [ringEval, Nat.cast_zero] using heq

def test (d b : ℕ) (t : Triple) : Bool :=
  digits d b t.a && digits d b t.b && digits d b t.c

theorem test_zero (hh : h ^ 3 + h ^ 2 - 2 * h - 1 = 0) {d b : ℕ}
    (hb : 0 < b) {e : E} (he : test d b (reduce e) = true) :
    ringEval (point v h) e = 0 := by
  simp only [test, Bool.and_eq_true] at he
  rw [← reduce_eval v h hh, eval, digits_zero v hb he.1.1, digits_zero v hb he.1.2,
    digits_zero v hb he.2]
  ring

end KleinRadix

/-!
## Homogeneity and directional derivatives for the chart checks

Track ordinary degree separately from h. For a homogeneous expression,
the five-variable check on the open set z₅ = 1 applies after rescaling.
-/

namespace KleinTangent

open KleinRadix PolynomialEncoding.SignedExpressions

/-- Restrict to expressions in which every addition is homogeneous. -/
def grade : E → Option ℕ
  | .var 0 | .num _ | .intCast _ | .natCast _ => some 0
  | .var (_+1) => some 1
  | .neg a => grade a
  | .add a b | .sub a b => if grade a = grade b then grade a else none
  | .mul a b => return (← grade a) + (← grade b)
  | .pow a n => return (← grade a) * n

variable {K : Type*} [CommRing K]

def scaled (t : K) (v : ℕ → K) : ℕ → K
  | 0 => v 0
  | i+1 => t * v (i+1)

theorem scale (t : K) (v : ℕ → K) {e : E} {d : ℕ} (he : grade e = some d) :
    ringEval (scaled t v) e = t^d * ringEval v e := by
  induction e generalizing d with
  | var i => cases i <;> simp [grade] at he <;> simp [ringEval, scaled, ← he]
  | num | natCast | intCast => simp [grade] at he; simp [ringEval, ← he]
  | neg a ih => rw [ringEval, ringEval, ih he, mul_neg]
  | add a b ha hb | sub a b ha hb =>
    rw [grade] at he
    split at he
    · next h => rw [ringEval, ringEval, ha he, hb (h ▸ he)]; ring
    · cases he
  | mul a b ha hb =>
    rw [grade] at he
    cases h₁ : grade a with
    | none => simp [h₁] at he
    | some i =>
      cases h₂ : grade b with
      | none => simp [h₁,h₂] at he
      | some j =>
        simp [h₁,h₂] at he
        rw [ringEval, ringEval, ha h₁, hb h₂, ← he, pow_add]
        ring
  | pow a n ha =>
    rw [grade] at he
    cases h₁ : grade a with
    | none => simp [h₁] at he
    | some i =>
      simp [h₁] at he
      rw [ringEval, ringEval, ha h₁, ← he, pow_mul, mul_pow]

theorem zero {K : Type*} [Field K] (v : ℕ → K)
    (hh : v 0 ^ 3 + v 0 ^ 2 - 2 * v 0 - 1 = 0) (hu : v 1 ≠ 0)
    (d b : ℕ) (hb : 0 < b) {e : E} (hd : grade e = some d)
    (he : test d b (reduce e) = true) : ringEval v e = 0 := by
  let w := point (fun i => v (i+2) / v 1) (v 0)
  have hw : scaled (v 1) w = v := by
    funext i
    match i with
    | 0 => rfl
    | 1 => simp [w, point, scaled]
    | i+2 => simp [w, point, scaled, mul_div_cancel₀ _ hu]
  calc
    ringEval v e = ringEval (scaled (v 1) w) e := by rw [hw]
    _ = 0 := by rw [scale _ _ hd, test_zero _ _ hh hb he, mul_zero]

def vanishes : E → Bool
  | .natCast 0 => true
  | _ => false

def sumE (a b : E) : E :=
  if vanishes a then b else if vanishes b then a else a + b

def negE (a : E) : E := if vanishes a then 0 else -a

def product (a b : E) : E :=
  if vanishes a || vanishes b then 0 else a * b

/-- Discard terms with a literal zero derivative so that the simpler
homogeneity test continues to apply after differentiating. -/
def diff (u : ℕ → E) : E → E
  | .num _ | .intCast _ | .natCast _ => 0
  | .var i => u i
  | .neg a => negE (diff u a)
  | .add a b => sumE (diff u a) (diff u b)
  | .sub a b => sumE (diff u a) (negE (diff u b))
  | .mul a b => sumE (product (diff u a) b) (product a (diff u b))
  | .pow a n => product (product (.natCast n) (a ^ (n-1))) (diff u a)

variable (v : ℕ → K)

theorem vanishes_zero {a : E} (h : vanishes a = true) : ringEval v a = 0 := by
  unfold vanishes at h
  split at h
  · simp [ringEval]
  · cases h

theorem sum_eval (a b : E) :
    ringEval v (sumE a b) = ringEval v a + ringEval v b := by
  unfold sumE
  split
  · next h => rw [vanishes_zero v h, zero_add]
  split
  · next h => rw [vanishes_zero v h, add_zero]
  · rfl

theorem neg_eval (a : E) : ringEval v (negE a) = -ringEval v a := by
  unfold negE
  split
  · next h => rw [vanishes_zero v h]; simp [ringEval]
  · rfl

theorem product_eval (a b : E) :
    ringEval v (product a b) = ringEval v a * ringEval v b := by
  unfold product
  split
  · next h =>
      rcases Bool.or_eq_true_iff.mp h with h | h <;> rw [vanishes_zero v h] <;> simp [ringEval]
  · rfl

theorem diff_eval (D : Derivation ℤ K K) (u : ℕ → E)
    (hu : ∀ i, ringEval v (u i) = D (v i)) (e : E) :
    ringEval v (diff u e) = D (ringEval v e) := by
  induction e with
  | var i => exact hu i
  | num | natCast | intCast => simp [diff, ringEval]
  | neg a ha => rw [diff, neg_eval, ha, ringEval, map_neg]
  | add a b ha hb => rw [diff, sum_eval, ha, hb, ringEval, map_add]
  | sub a b ha hb => rw [diff, sum_eval, neg_eval, ha, hb, ringEval, map_sub, sub_eq_add_neg]
  | mul a b ha hb =>
    rw [diff, sum_eval, product_eval, product_eval, ha, hb, ringEval, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  | pow a n ha =>
    rw [diff, product_eval, product_eval, ha, eval_pow, ringEval, ringEval,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    ring

end KleinTangent

/-!
## A smaller positional encoding for the angular check

Interpolate in the fifth affine variable. The other four variables are
checked by positional encoding at each grid point. A separate bound on
the positive and negative coefficient sums rules out carries.
-/

namespace KleinGrid

open KleinRadix KleinTangent PolynomialEncoding.SignedExpressions
open PolynomialEncoding.KroneckerCheck

def box (d : ℕ) (_ : Fin 4) := d + 1
def level (d : ℕ) (_ : Fin 1) := d

def limits (d b : ℕ) (e : E) : Bool :=
  varsInRange 5 e && (List.range 5).all (fun i => decide (exprDeg i e < d + 1)) &&
  decide (positiveMassGrid (m := 4) (level d) e (.natCast 0) < b) &&
  decide (negativeMassGrid (m := 4) (level d) e (.natCast 0) < b)

def vector (d b n i : ℕ) : ℤ := gridVal (box d) b (fun _ : Fin 1 => n) i

def bounded (d b : ℕ) (t : Triple) : Bool :=
  limits d b t.a && limits d b t.b && limits d b t.c

def checkAt (d b n : ℕ) (c : Triple) : Bool :=
  decide (ringEval (vector d b n) c.a = 0) && decide (ringEval (vector d b n) c.b = 0) &&
    decide (ringEval (vector d b n) c.c = 0)

theorem grid_check {d b : ℕ} (e : E)
    (h : ∀ n : Fin (d+1), ringEval (vector d b n.val) e = 0) :
    checkGrid (box d) (level d) b e (.natCast 0) = true := by
  rw [checkGrid, allGrid, List.all_eq_true]
  intro n hn
  rw [List.mem_range] at hn
  rw [allGrid, decide_eq_true_eq, ringEval, Nat.cast_zero]
  have hc : (Fin.cons n Fin.elim0 : Fin 1 → ℕ) = fun _ => n := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact i.elim0
  rw [hc]
  exact h ⟨n, hn⟩

variable {K : Type*} [Field K] (v : ℕ → K) {d b : ℕ}

theorem check_zero {e : E} (hb : 0 < b) (he : limits d b e = true)
    (h : ∀ n : Fin (d+1), ringEval (vector d b n.val) e = 0) :
    ringEval v e = 0 := by
  simp only [limits, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hi, hd⟩, hp⟩, hn⟩ := he
  have heq := identity_of_grid_kronecker v (box d) (level d) b e (.natCast 0) hb hi rfl
    (fun i => hd i.val (by omega)) (fun _ => Nat.succ_pos d)
    (fun j => Nat.le_of_lt_succ (hd (4 + j.val) (by omega))) (fun _ => Nat.zero_le _)
    hp hn (grid_check e h)
  simpa only [ringEval, Nat.cast_zero] using heq

theorem on_grid (hh : v 0 ^ 3 + v 0 ^ 2 - 2 * v 0 - 1 = 0) (hu : v 1 ≠ 0)
    {e : E} (hb : 0 < b) (hd : grade e = some d) (hl : bounded d b (reduce e) = true)
    (he : ∀ n : Fin (d+1), checkAt d b n.val (reduce e) = true) : ringEval v e = 0 := by
  let w := fun i => v (i+2) / v 1
  have hw : scaled (v 1) (point w (v 0)) = v := by
    funext i
    match i with
    | 0 => rfl
    | 1 => simp [point, scaled]
    | i+2 => simp [w, point, scaled, mul_div_cancel₀ _ hu]
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq] at he
  simp only [bounded, Bool.and_eq_true] at hl
  calc
    ringEval v e = ringEval (scaled (v 1) (point w (v 0))) e := by rw [hw]
    _ = 0 := by
      rw [scale _ _ hd, ← reduce_eval _ _ hh, eval,
        check_zero w hb hl.1.1 (fun n => (he n).1.1),
        check_zero w hb hl.1.2 (fun n => (he n).1.2),
        check_zero w hb hl.2 (fun n => (he n).2)]
      ring

end KleinGrid
