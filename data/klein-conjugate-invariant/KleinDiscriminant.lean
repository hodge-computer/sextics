import Proposal.KleinRadial
import Proposal.KleinPencilJac

/-!
# The squared Jacobian in the protected sextic coordinates

Input p consists of h, the final coordinate z₅, and then z₀ through z₄.
The matrices for a,b,c,U,V are scaled by 14, so the branch expressions
of degrees two, three and six are rescaled at the end.
Prepared with OpenAI Codex.
-/

namespace KleinDiscriminant

open KleinRadix KleinAngular KleinMinor KleinEnergy KleinRadial KleinPencilJac
open PolynomialEncoding.SignedExpressions

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def chart (p : ℕ → K) := pencil (first p) (ringEval p c)

theorem factors (s P B D m w : K) (hd : D = 14 * m ^ 2)
    (he : 7 * ((256 * 14 ^ 3 * s - P)^2 + B) = 1024 * 14 ^ 6 * w ^ 2) :
    (16/7 * m * w)^2 = D / (2 * 14^2) * ((256*s - P/14^3)^2 + B/14^6) := by
  rw [hd]
  linear_combination -(m^2 / (196 * 14^6)) * he

variable (p : ℕ → K) (d : Fin 6 → Derivation ℤ K K)
  (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hu : p 1 ≠ 0)
  (hd : ∀ j i, ringEval p (inc j i) = d j (p i))
  (hc : ringEval p c ≠ 0) (hl : ringEval p L ≠ 0)

include hh hu hd hc hl

theorem angular_det : (jac d (chart p)).det =
    16/7 * ringEval p m * ringEval p omegaF := by
  have hr : first p 1 * first p 2 = ringEval p c ^ 2 := rank p hh hu
  have hL : first p 2 - first p 1 ≠ 0 := hl
  change (Matrix.of fun i j => d j (pencil (first p) (ringEval p c) i)).det = _
  rw [transform d hr hc hL]
  change -8 / (14^4 * ringEval p c) * (jac d (first p)).det = _
  rw [determinant p hh hu d hd]
  field_simp
  ring

/-- The unreduced formulas on the original six variables. The two
rational denominators required by the calculation are c and b-a. -/
theorem square : (jac d (chart p)).det ^ 2 =
    ringEval p D / (2 * 14^2) *
      ((256 * ringEval p F - ringEval p polyP / 14^3)^2 + ringEval p polyE / 14^6) := by
  rw [angular_det p d hh hu hd hc hl]
  exact factors _ _ _ _ _ _ (cross_square p hh hu) (KleinRadial.energy p hh hu)

end
end KleinDiscriminant
