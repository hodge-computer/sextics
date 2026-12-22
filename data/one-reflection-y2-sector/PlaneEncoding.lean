import HodgeComputer.Constructions.PolynomialEncoding.Packing
import Mathlib.RingTheory.Derivation.Basic

/-!
Sparse Horner forms for the double plane. A branch of the tree factors
out a common power of a variable. Weighting the coefficient at each leaf
computes Euler derivatives while keeping every one of these factors.

The positional encoding and its soundness theorem are those of the shared
PolynomialEncoding library. Prepared with OpenAI ChatGPT assistance.
-/

noncomputable section
namespace Plane408

open Lean.Grind.CommRing (Expr)
open PolynomialEncoding.SignedExpressions

inductive Form where
  | coeff : ℤ → Form
  | plus : Form → Form → Form
  | shift : ℕ → ℕ → Form → Form

def Form.code : Form → Expr
  | .coeff c => .intCast c
  | .plus f g => .add f.code g.code
  | .shift i n f => .mul (.pow (.var i) n) f.code

def Form.mark (w : ℕ → ℤ) (m : ℤ) : Form → Expr
  | .coeff c => .intCast (m * c)
  | .plus f g => .add (f.mark w m) (g.mark w m)
  | .shift i n f => .mul (.pow (.var i) n) (f.mark w (m + n * w i))

def zWeight : ℕ → ℤ
  | 0 => 1
  | _ => 0

def yWeight : ℕ → ℤ
  | 1 => 3
  | 2 => -1
  | _ => 0

variable {R : Type*} [CommRing R]

def point (z p u k : R) : ℕ → R
  | 0 => z
  | 1 => p
  | 2 => u
  | 3 => k
  | _ => 0

def Form.eval (f : Form) (z p u k : R) : R :=
  ringEval (point z p u k) f.code

def Form.dz (f : Form) (z p u k : R) : R :=
  ringEval (point z p u k) (f.mark zWeight 0)

def Form.dy (f : Form) (z p u k : R) : R :=
  ringEval (point z p u k) (f.mark yWeight 0)

variable {K : Type*} [CommRing K] [Algebra K R]

private theorem power_rule (D : Derivation K R R) (x a : R)
    (h : D x = a * x) (n : ℕ) : D (x ^ n) = (n : R) * a * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, h, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
    ring

private theorem mark_rule (D : Derivation K R R) (v : ℕ → R) (a b : R)
    (hv : ∀ i, D (v i) = (a * (zWeight i : R) + b * (yWeight i : R)) * v i)
    (f : Form) (m n : ℤ) :
    a * ringEval v (f.mark zWeight m) + b * ringEval v (f.mark yWeight n) =
      (a * m + b * n) * ringEval v f.code + D (ringEval v f.code) := by
  induction f generalizing m n with
  | coeff c =>
    simp only [Form.code, Form.mark, ringEval, Int.cast_mul, Derivation.map_intCast]
    ring
  | plus f g ih₁ ih₂ =>
    simp only [Form.code, Form.mark, ringEval, map_add]
    linear_combination ih₁ m n + ih₂ m n
  | shift i e f ih =>
    simp only [Form.code, Form.mark, ringEval, Derivation.leibniz, smul_eq_mul,
      power_rule D (v i) _ (hv i) e]
    have h := ih (m + e * zWeight i) (n + e * yWeight i)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h
    linear_combination (v i)^e * h

/-- The evaluator uses p = y³ and u = d/y. For d constant the logarithmic
derivative in y therefore has weights 3 and -1 in these two variables. -/
theorem Form.chain (f : Form) (D : Derivation K R R) (z p u k a b : R)
    (hz : D z = a * z) (hp : D p = 3 * b * p)
    (hu : D u = -b * u) (hk : D k = 0) :
    D (f.eval z p u k) = a * f.dz z p u k + b * f.dy z p u k := by
  have hv : ∀ i, D (point z p u k i) =
      (a * (zWeight i : R) + b * (yWeight i : R)) * point z p u k i := by
    intro i
    match i with
    | 0 => simp [point, zWeight, yWeight, hz]
    | 1 => simp [point, zWeight, yWeight, hp, _root_.mul_comm b (3 : R)]
    | 2 => simp [point, zWeight, yWeight, hu]
    | 3 => simp [point, zWeight, yWeight, hk]
    | j + 4 => simp [point, zWeight, yWeight]
  simpa [Form.eval, Form.dz, Form.dy] using (mark_rule D _ a b hv f 0 0).symm

end Plane408
