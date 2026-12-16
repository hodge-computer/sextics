import Proposal.KleinAngular
import Proposal.KleinGrid
import Mathlib.Tactic.FinCases

/-!
# The angular derivative and the sextic factor of the discriminant

With m² = 28 d, the angular derivative supplies the other factor.
This avoids squaring the full cleared determinant in six variables.
Prepared with OpenAI Codex.
-/

namespace KleinEnergy

open KleinRadix KleinAngular KleinTangent KleinGrid PolynomialEncoding.SignedExpressions

def velocity : ℕ → E
  | 0 => 0
  | 1 => direction 5
  | n+2 => if hn : n < 5 then direction ⟨n, by omega⟩ else 0

def omegaF := diff velocity F

def energy := 7*((256*14^3*F - polyP)^2 + polyE) - 1024*14^6*omegaF^2

theorem energy_grade : grade energy = some 12 := by decide +kernel

theorem energy_bound : bounded 12 (2^160) (reduce energy) = true := by
  decide +kernel

theorem energy_check (n : Fin 13) : checkAt 12 (2^160) n.val (reduce energy) = true := by
  fin_cases n <;> decide +kernel

theorem identity {K : Type*} [Field K] (p : ℕ → K)
    (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hu : p 1 ≠ 0) :
    ringEval p energy = 0 :=
  on_grid p hh hu (by decide) energy_grade energy_bound energy_check

end KleinEnergy
