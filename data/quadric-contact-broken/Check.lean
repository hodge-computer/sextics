import Proposal.Den
import Proposal.First
import Proposal.Second
import Proposal.Third
namespace Contact
open PolynomialEncoding.KroneckerCheck Lean.Grind.CommRing
set_option exponentiation.threshold 100000
private def base : ℕ := 2^168

def evalOnly (e f : Expr) : Bool :=
  let v : ℕ → ℤ := fun
    | 0 => Int.ofNat base
    | 1 => Int.ofNat (Nat.pow base 31)
    | 2 => Int.ofNat (Nat.pow base 806)
    | 3 => Int.ofNat (Nat.pow base 24180)
    | _ => 0
  decide (fastEvalZ v e = fastEvalZ v f)

private def sizes (e f : Expr) : Bool :=
  let t : ℕ → ℕ := fun i => if i < 4 then 1 else 0
  let p := fastSplitNat t e
  let q := fastSplitNat t f
  decide (Nat.add p.1 q.2 < base) && decide (Nat.add q.1 p.2 < base)

private theorem complete (e f : Expr)
    (he : varsInRange 4 e = true) (hf : varsInRange 4 f = true)
    (h0 : decide (exprDeg 0 e < 31) = true) (g0 : decide (exprDeg 0 f < 31) = true)
    (h1 : decide (exprDeg 1 e < 26) = true) (g1 : decide (exprDeg 1 f < 26) = true)
    (h2 : decide (exprDeg 2 e < 30) = true) (g2 : decide (exprDeg 2 f < 30) = true)
    (h3 : decide (exprDeg 3 e < 40) = true) (g3 : decide (exprDeg 3 f < 40) = true)
    (hs : sizes e f = true) (hv : evalOnly e f = true) : test e f = true := by
  simp only [Bool.and_eq_true,sizes] at hs
  simp only [Bool.and_eq_true,test]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨he,hf⟩,h0⟩,h1⟩,h2⟩,h3⟩,g0⟩,g1⟩,g2⟩,g3⟩,hs.1⟩,hs.2⟩,hv⟩

theorem directionCheck (h : evalOnly (along First Second Third) (rhs Den) = true) : test (along First Second Third) (rhs Den) = true := by
  apply complete
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact h

theorem cancellationCheck (h : evalOnly (defect Den First Second Third) (.num 0) = true) : test (defect Den First Second Third) (.num 0) = true := by
  apply complete
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact h

end Contact
