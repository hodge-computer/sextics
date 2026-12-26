import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Even part of elliptic reduction

For the curve y² = x³ + 1, D(x) = 2y and D(y) = 3x². The even part of
D(A(x) + y B(x)) is exactly `op dx B`. Here dx is differentiation in x.
-/

noncomputable section
namespace EllipticPoints
open RatFunc
variable {K : Type} [Field K] [CharZero K]

def op (dx : Derivation ℚ (RatFunc K) (RatFunc K)) (h : RatFunc K) : RatFunc K :=
  3 * X^2 * h + 2 * (X^3 + 1) * dx h

end EllipticPoints
