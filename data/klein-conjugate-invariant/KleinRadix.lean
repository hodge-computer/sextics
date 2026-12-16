import HodgeComputer.Constructions.PolynomialEncoding.KroneckerCheck

/-!
# Polynomial checks over the real cubic field

Reduce the coefficient of each arithmetic expression to the basis
1, h, h². We keep the three entries as expressions, so the shared
Kronecker theorem can check them without expanding a polynomial.
The only relation used is h³ + h² - 2h - 1 = 0.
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
