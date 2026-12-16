import HodgeComputer.Constructions.DoubleOctic.Tower
import Proposal.KleinBranchValue

/-!
# Branch equation for the Klein chart

Identify the cleared expressions in the determinant proof with
the base polynomials used in the twisted divergence equation.
Prepared with OpenAI Codex.
-/

namespace KleinMatch

open KleinAngular KleinMinor KleinRadial KleinDiscriminant KleinBranchValue
open PolynomialEncoding.SignedExpressions KleinRadix DoubleOctic.Tower

noncomputable section

variable {K : Type*} [Field K] [CharZero K] (p : ℕ → K)

omit [CharZero K] in
theorem affine : tail (chart p) =
    base (ringEval p x) (ringEval p y) (ringEval p u) (ringEval p v) := by
  funext i
  fin_cases i <;> simp [tail, chart, KleinPencilJac.pencil, first, data, base,
    x, y, u, v, eval_neg, eval_sub, eval_add, eval_mul, ringEval]

omit [CharZero K] in
theorem parameter : chart p 1 = ringEval p W / ringEval p L := rfl

theorem pairing : ringEval p Q = KleinBranch.T 8⁻¹ (tail (chart p)) := by
  rw [affine, KleinBranch.T]
  simp [base, u, v, eval_sub, eval_mul, ringEval]
  ring

omit [CharZero K] in
theorem d_eval : ringEval p D = dc (ringEval p y) (ringEval p v) (ringEval p W) := by
  simp [D, dc, eval_add, eval_sub, eval_pow, ringEval]

omit [CharZero K] in
theorem p_eval : ringEval p polyP =
    pc (ringEval p x) (ringEval p y) (ringEval p u) (ringEval p v) (ringEval p L) (ringEval p W) := by
  simp [polyP, pc, eval_add, eval_sub, eval_pow, ringEval]

omit [CharZero K] in
theorem e_eval : ringEval p polyE =
    ec (ringEval p x) (ringEval p y) (ringEval p u) (ringEval p v) (ringEval p L) (ringEval p W) := by
  simp [polyE, ec, bc, d_eval, kc, ac, cc, eval_sub, eval_mul, eval_pow, ringEval]

variable (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hu : p 1 ≠ 0)
  (hl : ringEval p L ≠ 0)

include hh hu in
omit [CharZero K] in
theorem rank_formula : ringEval p x ^ 2 - ringEval p u ^ 2 = 4 * ringEval p L ^ 2 := by
  simp only [x, u, L, eval_neg, eval_mul, eval_sub, ringEval, Nat.cast_ofNat]
  linear_combination 16 * rank p hh hu

include hh hu hl in
theorem branch (d : Fin 6 → Derivation ℤ K K)
    (hd : ∀ j i, ringEval p (inc j i) = d j (p i)) (hc : ringEval p c ≠ 0) :
    let U := chart p
    (jac d U).det ^ 2 = KleinBranch.H (U 1) 8⁻¹ (tail U) +
      KleinBranch.d (U 1) 8⁻¹ (tail U) *
        ((256 * U 0 - KleinBranch.P (U 1) (tail U)) ^ 2 -
          KleinBranch.P (U 1) (tail U) ^ 2) := by
  have hr := rank_formula p hh hu
  dsimp only
  rw [KleinDiscriminant.square p d hh hu hd hc hl, KleinBranch.H, parameter, affine,
    d_base _ _ _ hr hl, p_base _ _ _ hr hl, e_base _ _ _ hr hl,
    d_eval, p_eval, e_eval, show chart p 0 = ringEval p F from rfl]
  ring

end
end KleinMatch
