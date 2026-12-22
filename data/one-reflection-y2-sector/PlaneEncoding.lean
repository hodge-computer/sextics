import HodgeComputer.Constructions.PolynomialEncoding.KroneckerCheck
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FinCases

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
open PolynomialEncoding.KroneckerCheck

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

/-- A summary of the four degrees and the positive and negative coefficient masses.
Combining summaries lets the kernel check each large table just once. -/
structure Size where
  ok : Bool
  z : ℕ
  p : ℕ
  u : ℕ
  k : ℕ
  mass : ℕ × ℕ
  deriving DecidableEq

def size (e : Expr) : Size :=
  ⟨varsInRange 4 e, exprDeg 0 e, exprDeg 1 e, exprDeg 2 e, exprDeg 3 e,
    fastSplitNat (fun i => if i < 4 then 1 else 0) e⟩

def Size.plus (a b : Size) : Size :=
  ⟨a.ok && b.ok, max a.z b.z, max a.p b.p, max a.u b.u, max a.k b.k,
    (a.mass.1 + b.mass.1, a.mass.2 + b.mass.2)⟩

def Size.minus (a b : Size) : Size :=
  ⟨a.ok && b.ok, max a.z b.z, max a.p b.p, max a.u b.u, max a.k b.k,
    (a.mass.1 + b.mass.2, a.mass.2 + b.mass.1)⟩

def Size.times (a b : Size) : Size :=
  ⟨a.ok && b.ok, a.z + b.z, a.p + b.p, a.u + b.u, a.k + b.k, fastPairMul a.mass b.mass⟩

theorem size_add (e f : Expr) : size (.add e f) = (size e).plus (size f) := rfl
theorem size_sub (e f : Expr) : size (.sub e f) = (size e).minus (size f) := rfl
theorem size_mul (e f : Expr) : size (.mul e f) = (size e).times (size f) := rfl

def fits (d₀ d₁ d₂ d₃ b : ℕ) (x y : Size) : Bool :=
  x.ok && y.ok &&
  decide (x.z < d₀) && decide (x.p < d₁) && decide (x.u < d₂) && decide (x.k < d₃) &&
  decide (y.z < d₀) && decide (y.p < d₁) && decide (y.u < d₂) && decide (y.k < d₃) &&
  decide (x.mass.1 + y.mass.2 < b) && decide (y.mass.1 + x.mass.2 < b)

def bigVal (d₀ d₁ d₂ b : ℕ) : ℕ → ℤ
    | 0 => Int.ofNat b
    | 1 => Int.ofNat (Nat.pow b d₀)
    | 2 => Int.ofNat (Nat.pow b (d₀ * d₁))
    | 3 => Int.ofNat (Nat.pow b (d₀ * (d₁ * d₂)))
    | _ => 0

def num (d₀ d₁ d₂ b : ℕ) (e f : Expr) : Prop :=
  let v := bigVal d₀ d₁ d₂ b
  fastEvalZ v e = fastEvalZ v f

/-- A four-variable instance of the mixed-radix identity theorem. -/
theorem check_sound (v : ℕ → R) (d₀ d₁ d₂ d₃ b : ℕ) (hb : 0 < b) (e f : Expr)
    (h : fits d₀ d₁ d₂ d₃ b (size e) (size f) = true) (hnum : num d₀ d₁ d₂ b e f) :
    ringEval v e = ringEval v f := by
  dsimp only [fits, size] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨he, hf⟩, e₀⟩, e₁⟩, e₂⟩, e₃⟩, f₀⟩, f₁⟩, f₂⟩, f₃⟩, hp⟩, hn⟩
  let d : Fin 4 → ℕ := ![d₀, d₁, d₂, d₃]
  let w := bigVal d₀ d₁ d₂ b
  have hw : w = (fun i => (value d b i : ℤ)) := by
    funext i
    match i with
    | 0 => simp [w, bigVal, value, stride, d]
    | 1 => simp [w, bigVal, value, stride, d]
    | 2 => simp [w, bigVal, value, stride, d, Fin.prod_univ_succ]
    | 3 => simp [w, bigVal, value, stride, d, Fin.prod_univ_succ]
    | j + 4 => simp [w, bigVal, value]
  apply identity_of_kronecker (n := 4) v d b e f hb he hf
  · intro i
    fin_cases i <;> simpa [d]
  · intro i
    fin_cases i <;> simpa [d]
  · simpa [positiveMass, fastSplitNat_eq] using hp
  · simpa [negativeMass, fastSplitNat_eq] using hn
  · change fastEvalZ w e = fastEvalZ w f at hnum
    simpa only [fastEvalZ_eq, hw] using hnum

end Plane408
