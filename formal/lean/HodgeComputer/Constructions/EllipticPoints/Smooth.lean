import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smoothness estimate for the skew sextic (page 2) -/

noncomputable section
namespace EllipticPoints.Smooth
open Polynomial

/-- Seven times the homogenization of the polynomial on page 1, plus 7v⁶,
or the formula as printed on page 2 if `printed` is true. -/
def F {R : Type} [CommRing R] (printed : Bool) (a b c d e v : R) : R :=
  7 * (a^6 + b^6 + c^6 + d^6 + e^6 + v^6 + a^3*b*d*e + (if printed then a else b)*b^2*c*d*e) +
    a*b*d^3*e - a*b*d*e^3

theorem equation (a b c d e v : ℂ) :
    F false a b c d e v = 7 * (a^6 + b^6 + c^6 + d^6 + e^6 + v^6 +
      b^3*c*d*e + a*b*d*e*(a^2 + (d^2-e^2)/7)) := by
  simp only [F, Bool.false_eq_true, ↓reduceIte]
  ring

theorem equation_printed (a b c d e v : ℂ) :
    F true a b c d e v = 7 * (a^6 + b^6 + c^6 + d^6 + e^6 + v^6 +
      a*b*d*e*(a^2 + b*c + (d^2-e^2)/7)) := by
  simp only [F, ↓reduceIte]
  ring

/-- Page 2 prints ab²cde instead of b³cde, even though (1) uses b³cde.
At (a,b,c,d,e,v) = (1,2,1,1,1,0), the difference in unscaled values is 4. -/
theorem mismatch :
    (F false (1 : ℂ) 2 1 1 1 0 - F true (1 : ℂ) 2 1 1 1 0) / 7 = 4 := by
  norm_num [F]

private theorem bound {x y : ℂ} {M : ℝ} (hp : 0 < M) (h : 42*x^5 + y = 0)
    (hy : ‖y‖ ≤ 30*M^5) : ‖x‖ < M := by
  by_contra! hx
  have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
  norm_num [norm_mul, norm_pow] at he
  have hm : M^5 ≤ ‖x‖^5 := by gcongr
  linarith [show 0 < M^5 by positivity]

/-- All six partial derivatives vanish only at the cone vertex. -/
theorem smooth (printed : Bool) (a b c d e v : ℂ)
    (ha : (derivative (F printed X (C b) (C c) (C d) (C e) (C v))).eval a = 0)
    (hb : (derivative (F printed (C a) X (C c) (C d) (C e) (C v))).eval b = 0)
    (hc : (derivative (F printed (C a) (C b) X (C d) (C e) (C v))).eval c = 0)
    (hd : (derivative (F printed (C a) (C b) (C c) X (C e) (C v))).eval d = 0)
    (he : (derivative (F printed (C a) (C b) (C c) (C d) X (C v))).eval e = 0)
    (hv : (derivative (F printed (C a) (C b) (C c) (C d) (C e) X)).eval v = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ v = 0 := by
  let M := max ‖a‖ (max ‖b‖ (max ‖c‖ (max ‖d‖ (max ‖e‖ ‖v‖))))
  have hma : ‖a‖ ≤ M := by simp [M]
  have hmb : ‖b‖ ≤ M := by simp [M, le_max_iff]
  have hmc : ‖c‖ ≤ M := by simp [M, le_max_iff]
  have hmd : ‖d‖ ≤ M := by simp [M, le_max_iff]
  have hme : ‖e‖ ≤ M := by simp [M, le_max_iff]
  by_cases hp : 0 < M
  · exfalso
    have hx : M < M := by
      change max _ (max _ (max _ (max _ (max _ _)))) < M
      simp only [max_lt_iff]
      cases printed <;> simp [F, derivative_mul, derivative_pow, eval_ofNat] at ha hb hc hd he hv
      case' false => refine ⟨bound hp (y := 21*a^2*b*d*e + b*d^3*e - b*d*e^3) (by linear_combination ha) ?_,
        bound hp (y := 7*a^3*d*e + 21*b^2*c*d*e + a*d^3*e - a*d*e^3) (by linear_combination hb) ?_,
        bound hp (y := 7*b^3*d*e) (by linear_combination 7 * hc) ?_,
        bound hp (y := 7*a^3*b*e + 7*b^3*c*e + 3*a*b*d^2*e - a*b*e^3) (by linear_combination hd) ?_,
        bound hp (y := 7*a^3*b*d + 7*b^3*c*d + a*b*d^3 - 3*a*b*d*e^2) (by linear_combination he) ?_,
        by simpa [hv] using hp⟩
      case' true => refine ⟨bound hp (y := 21*a^2*b*d*e + 7*b^2*c*d*e + b*d^3*e - b*d*e^3) (by linear_combination ha) ?_,
        bound hp (y := 7*a^3*d*e + 14*a*b*c*d*e + a*d^3*e - a*d*e^3) (by linear_combination hb) ?_,
        bound hp (y := 7*a*b^2*d*e) (by linear_combination 7 * hc) ?_,
        bound hp (y := 7*a^3*b*e + 7*a*b^2*c*e + 3*a*b*d^2*e - a*b*e^3) (by linear_combination hd) ?_,
        bound hp (y := 7*a^3*b*d + 7*a*b^2*c*d + a*b*d^3 - 3*a*b*d*e^2) (by linear_combination he) ?_,
        by simpa [hv] using hp⟩
      all_goals
        repeat first | grw [norm_sub_le] | grw [norm_add_le]
        norm_num [norm_mul, norm_pow]
        repeat first | grw [hma] | grw [hmb] | grw [hmc] | grw [hmd] | grw [hme]
        linarith [show 0 < M^5 by positivity]
    exact lt_irrefl _ hx
  · simpa [M, max_le_iff, norm_le_zero_iff] using le_of_not_gt hp

end EllipticPoints.Smooth
