import HodgeComputer.Constructions.PolynomialEncoding.KroneckerCheck

/-!
# Checking a polynomial identity by a single integer equality

Give a strict degree bound for each variable and a bit width for each
coefficient. The checker derives the mixed-radix strides. Its obligations
are separate so large computations can be reduced independently by the
kernel. Applications may prove the integer equality by a faster evaluator.
-/

namespace PolynomialEncoding.KroneckerCheck
open Lean.Grind.CommRing (Expr)
open PolynomialEncoding.SignedExpressions

/-- Variable i ranges over exponents strictly below bound i. The coefficient
base is two to the power bits. -/
structure Packing (n : ℕ) where
  bound : Fin n → ℕ
  bits : ℕ

namespace Packing
variable {n : ℕ}

/-- A recursive prefix product for kernel reduction. -/
private def step : {k : ℕ} → (Fin k → ℕ) → ℕ → ℕ
  | 0, _, _ => 1
  | _+1, _, 0 => 1
  | _+1, b, j+1 => b 0 * step (fun i => b i.succ) j

private theorem step_eq (b : Fin n → ℕ) (i : Fin n) :
    step b i.val = stride b i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [stride_zero]; rfl
    · rw [stride_succ, ← ih]; rfl

variable (d : Packing n)

/-- The shift for multiplication by a variable. -/
def offset (i : ℕ) := d.bits * step d.bound i

/-- Integer evaluation point. Only coordinates with index below n are used. -/
def point (i : ℕ) : ℤ := Int.ofNat (Nat.pow 2 (d.offset i))

theorem point_eq (i : ℕ) : d.point i = (2 : ℤ) ^ d.offset i := by
  change ((2 ^ d.offset i : ℕ) : ℤ) = _
  rw [Nat.cast_pow, Nat.cast_ofNat]

private theorem point_spec (i : ℕ) (hi : i < n) :
    d.point i = (value d.bound (2^d.bits) i : ℤ) := by
  unfold value
  rw [dite_eq_left hi, ← step_eq, ← pow_mul]
  rfl

/-- Split each expression into a difference of two nonnegative polynomials.
Bounding the mass on each side after rearrangement rules out carries. -/
def noCarry (e f : Expr) : Bool :=
  let t := fun i => if i < n then 1 else 0
  let a := fastSplitNat t e
  let b := fastSplitNat t f
  let base := Nat.pow 2 d.bits
  decide (Nat.add a.1 b.2 < base) && decide (Nat.add b.1 a.2 < base)

structure Certifies (e f : Expr) : Prop where
  leftVars : varsInRange n e = true
  rightVars : varsInRange n f = true
  leftDeg : ∀ i : Fin n, exprDeg i.val e < d.bound i
  rightDeg : ∀ i : Fin n, exprDeg i.val f < d.bound i
  mass : d.noCarry e f = true
  eval : fastEvalZ d.point e = fastEvalZ d.point f

variable {d} {e f : Expr}

/-- The certificate gives an identity over every commutative ring. -/
theorem Certifies.sound {R : Type*} [CommRing R] (h : d.Certifies e f) (v : ℕ → R) :
    ringEval v e = ringEval v f := by
  have hm := h.mass
  simp only [noCarry, Bool.and_eq_true, decide_eq_true_eq, fastSplitNat_eq] at hm
  apply identity_of_kronecker v d.bound (2^d.bits) e f (by positivity)
    h.leftVars h.rightVars h.leftDeg h.rightDeg hm.1 hm.2
  rw [← ringEval_congr_varsInRange n _ _ d.point_spec e h.leftVars,
    ← ringEval_congr_varsInRange n _ _ d.point_spec f h.rightVars,
    ← fastEvalZ_eq, ← fastEvalZ_eq]
  exact h.eval

end Packing
end PolynomialEncoding.KroneckerCheck
