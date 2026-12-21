import Proposal.KleinAngular
import Mathlib.Tactic.FinCases

/-!
# The mixed angular identity for the exchange mark

K is the difference of the two Klein quartics. The cross term
uses one derivative of the sextic and two of K. Only xy and y²
occur in its expression in the quadratic coordinates.
Prepared with OpenAI Codex.
-/

namespace KleinCross

open KleinEnergy KleinRadix KleinAngular KleinTangent KleinGrid PolynomialEncoding.SignedExpressions

def quartic (a b c : E) := a^3*b + b^3*c + c^3*a

def mark := quartic (z 0) (z 1) (z 2) - quartic (z 3) (z 4) (z 5)

def quintic (i j u v l w : E) : E :=
  let i₃ := 304*l^3 + 88*l^2*w + 1920*l*w^2 - 740*w^3 + v^2*(5120*l-1440*w)
    + u*v*(960*w-800*l) + u^2*(64*l+3*w)
  let j₃ := 1320*l^3 - 7080*l^2*w + 1980*l*w^2 - 596*w^3 + v^2*(2480*l-1968*w)
    + u*v*(960*l+1200*w) - u^2*(210*l+840*w)
  let z₅ := 360*l^3*w^2 + 5400*l^2*w^3 - 64*l^5 - 672*l^4*w - 490*l*w^4 - 294*w^5
    + v^2*(3200*l^3+9600*l^2*w-2800*l*w^2-1232*w^3) - v^4*(3360*l+224*w)
    - u*v*(640*l^3+1920*l^2*w+2240*v^2*w+560*w^3)
    + u^2*(20*l^3-60*l^2*w+90*l*w^2+1350*w^3) + u^2*(l+3*w)*(800*v^2-160*u*v+9*u^2)
  i*(i₃ + j*(100*w-1880*l)) + j*(j₃ + j*(1018*w-1490*l)) + z₅

def polyB := quintic (x*y) (y^2) u v L W

def omegaK := diff velocity mark

def twice := diff velocity omegaK

def residue := polyB - 112*(7*polyP*mark + 4*14^3*(omegaF*omegaK-F*twice))

theorem cross_grade : grade residue = some 10 := by decide +kernel

theorem cross_bound : bounded 10 (2^144) (reduce residue) = true := by
  decide +kernel

theorem cross_check (n : Fin 11) : checkAt 10 (2^144) n.val (reduce residue) = true := by
  fin_cases n <;> decide +kernel

theorem identity {K : Type*} [Field K] (p : ℕ → K)
    (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hu : p 1 ≠ 0) :
    ringEval p residue = 0 :=
  on_grid p hh hu (by decide) cross_grade cross_bound cross_check

end KleinCross
