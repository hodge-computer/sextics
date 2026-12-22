import Proposal.Lift
import Proposal.Check
import Proposal.Packed

/-! Assemble the four sparse tables after the kernel checks. -/

noncomputable section
set_option exponentiation.threshold 100000
namespace Contact
open PolynomialEncoding.KroneckerCheck PolynomialEncoding.SignedExpressions

private theorem eval_at_v (a b : Lean.Grind.CommRing.Expr) (h : ringEval v a = ringEval v b) :
    evalOnly a b = true := by
  let w : ℕ → ℤ := fun
    | 0 => Int.ofNat (2^168)
    | 1 => Int.ofNat (Nat.pow (2^168) 31)
    | 2 => Int.ofNat (Nat.pow (2^168) 806)
    | 3 => Int.ofNat (Nat.pow (2^168) 24180)
    | _ => 0
  have cv (n : ℕ) : Int.ofNat (Nat.pow (2^168) n) = (2:ℤ)^(168*n) := by
    change ((((2^168)^n : ℕ) : ℤ)) = _
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  have hv : w = v := by
    funext i
    match i with
    | 0 | _+4 => rfl
    | 1 => exact cv 31
    | 2 => exact cv 806
    | 3 => exact cv 24180
  change decide (fastEvalZ w a = fastEvalZ w b) = true
  apply decide_eq_true
  simpa only [hv,fastEvalZ_eq] using h

-- Use the same packed evaluation for both identities. Expanding the
-- direction check term by term would retain thousands of large powers.
theorem direction_value : evalOnly (along First Second Third) (rhs Den) = true := by
  apply eval_at_v
  simp only [along, rhs, ringEval, ← packed_eq]
  decide +kernel

theorem contraction_value : contraction Den First Second Third = 0 := by
  decide +kernel

def witness : Data where
  D := Den
  X := First
  Y := Second
  Z := Third
  hD := by decide +kernel
  hX := by decide +kernel
  hY := by decide +kernel
  hZ := by decide +kernel
  hp := by decide +kernel
  dir := directionCheck direction_value
  div := by
    apply cancellationCheck
    apply eval_at_v
    rw [← contraction_eq, contraction_value]
    rfl

end Contact
