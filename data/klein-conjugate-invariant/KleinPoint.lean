import Proposal.KleinInput

/-!
# A test point on the protected cone

Use (0,0,1,0,0,2). Substitution into the expression language retains
only the cubic generator. The three reduced coefficients check that
the normal derivative is one and that the factors of the determinant
take the displayed values.
Prepared with OpenAI Codex.
-/

namespace KleinPoint

open KleinRadix KleinAngular KleinTangent KleinEnergy KleinMinor
open PolynomialEncoding.SignedExpressions

noncomputable section

def plug : E → E
  | .var 0 => .var 0
  | .var 1 => 2
  | .var 4 => 1
  | .var _ => 0
  | .num n => .num n
  | .natCast n => .natCast n
  | .intCast n => .intCast n
  | .neg a => -plug a
  | .add a b => plug a + plug b
  | .sub a b => plug a - plug b
  | .mul a b => plug a * plug b
  | .pow a n => plug a ^ n

def sample : Fin 6 → ℂ := ![0,0,1,0,0,2]

def atPoint (r : ℂ) := MvPolynomial.eval sample ∘ KleinInput.args r

theorem plug_eval (r : ℂ) (e : E) :
    ringEval (point 0 r) (plug e) = ringEval (atPoint r) e := by
  induction e with
  | var i =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [plug, ringEval, point, atPoint, sample, KleinInput.args]
    | i+7 =>
      have h₅ : ¬ (i+5 < 5) := Nat.not_lt.mpr (Nat.le_add_left _ _)
      simp [plug, ringEval, atPoint, sample, KleinInput.args, h₅]
  | num | natCast | intCast => rfl
  | neg a ha => rw [plug, eval_neg, ha]; rfl
  | add a b ha hb => rw [plug, eval_add, ha, hb]; rfl
  | sub a b ha hb => rw [plug, eval_sub, ha, hb]; rfl
  | mul a b ha hb => rw [plug, eval_mul, ha, hb]; rfl
  | pow a n ha => rw [plug, eval_pow, ha]; rfl

variable {r : ℂ} (hr : r^3+r^2-2*r-1 = 0)

include hr

theorem check (e : E) (he : test 0 (2^80) (reduce (plug e)) = true) :
    MvPolynomial.eval sample (KleinInput.form r e) = 0 := by
  rw [KleinInput.map_form]
  exact (plug_eval r e).symm.trans (test_zero 0 r hr (by decide) he)

theorem on_cone : MvPolynomial.eval sample HodgeSubmission.F = 0 := by
  rw [← KleinInput.sextic r]
  exact check hr F (by decide +kernel)

theorem normal : MvPolynomial.eval sample (KleinInput.form r (diff (inc 1) F)) = 1 := by
  have he := check hr (diff (inc 1) F - 1) (by decide +kernel)
  rw [KleinInput.map_form, eval_sub] at he
  rw [KleinInput.map_form]
  simpa only [ringEval, Nat.cast_one] using sub_eq_zero.mp he

theorem evaluate_L : MvPolynomial.eval sample (KleinInput.form r L) = 3*(2*r^2-r+1) := by
  have he := check hr (L - 3*(2*h^2-h+1)) (by decide +kernel)
  rw [KleinInput.map_form, eval_sub] at he
  rw [KleinInput.map_form]
  simpa [h, ringEval, eval_mul, eval_sub, eval_add, eval_pow, KleinInput.args] using sub_eq_zero.mp he

theorem evaluate_c : MvPolynomial.eval sample (KleinInput.form r c) = 2*(2*r^2-r+1) := by
  have he := check hr (c - 2*(2*h^2-h+1)) (by decide +kernel)
  rw [KleinInput.map_form, eval_sub] at he
  rw [KleinInput.map_form]
  simpa [h, ringEval, eval_mul, eval_sub, eval_add, eval_pow, KleinInput.args] using sub_eq_zero.mp he

theorem evaluate_m : MvPolynomial.eval sample (KleinInput.form r m) = 2*(3-2*r^2-r) := by
  have he := check hr (m - 2*(3-2*h^2-h)) (by decide +kernel)
  rw [KleinInput.map_form, eval_sub] at he
  rw [KleinInput.map_form]
  simpa [h, ringEval, eval_mul, eval_sub, eval_pow, KleinInput.args] using sub_eq_zero.mp he

theorem evaluate_omega :
    MvPolynomial.eval sample (KleinInput.form r omegaF) = 63*(r^2+r+1) := by
  have he := check hr (omegaF - 63*(h^2+h+1)) (by decide +kernel)
  rw [KleinInput.map_form, eval_sub] at he
  rw [KleinInput.map_form]
  simpa [h, ringEval, eval_mul, eval_add, eval_pow, KleinInput.args] using sub_eq_zero.mp he

end
end KleinPoint
