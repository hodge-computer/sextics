import Proposal.KleinEnergy
import Proposal.KleinMinor

/-!
# The first Jacobian

The density of the map (F, a, b, U, V, 14Q) is the product of c,
the angular cross term, and the angular derivative. All six derivatives
here are arbitrary derivations with the specified values on the inputs.
Prepared with OpenAI Codex.
-/

namespace KleinRadial

open KleinRadix KleinAngular KleinTangent KleinMinor KleinEnergy
open PolynomialEncoding.SignedExpressions Matrix

variable {K : Type*} [Field K] (p : ℕ → K)
  (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hu : p 1 ≠ 0)

include hh hu in
theorem rank : ringEval p a * ringEval p b = ringEval p c ^ 2 := by
  have H := KleinTangent.zero p hh hu 4 (2^48) (by decide) (by decide +kernel) rank_check
  rw [eval_sub, eval_mul, eval_pow] at H
  exact sub_eq_zero.mp H

include hh hu in
theorem cross_square : ringEval p D = 14 * ringEval p m ^ 2 := by
  have H := KleinTangent.zero p hh hu 4 (2^48) (by decide) (by decide +kernel) square_check
  rw [eval_sub, eval_mul, eval_pow] at H
  simpa only [ringEval, Nat.cast_ofNat] using sub_eq_zero.mp H

include hh hu in
theorem energy :
    7 * ((256 * 14 ^ 3 * ringEval p F - ringEval p polyP)^2 + ringEval p polyE) =
      1024 * 14 ^ 6 * ringEval p omegaF ^ 2 := by
  have H := KleinEnergy.identity p hh hu
  rw [KleinEnergy.energy, eval_sub, eval_mul, eval_add, eval_pow, eval_sub, eval_mul,
    eval_mul, eval_pow, eval_mul, eval_mul, eval_pow, eval_pow] at H
  simpa only [ringEval, Nat.cast_ofNat] using sub_eq_zero.mp H

def jac (d : Fin 6 → Derivation ℤ K K) (f : Fin 6 → K) : Matrix (Fin 6) (Fin 6) K :=
  of fun i j => d j (f i)

def first : Fin 6 → K := vecCons (ringEval p F) (fun i => ringEval p (data i))

variable (d : Fin 6 → Derivation ℤ K K)
  (hd : ∀ j i, ringEval p (inc j i) = d j (p i))

def angular : Derivation ℤ K K :=
  ∑ j, ringEval p (direction j) • d j

theorem angular_apply (q : K) :
    angular p d q = ∑ j, ringEval p (direction j) * d j q := by
  suffices h : ∀ s : Finset (Fin 6), (∑ j ∈ s, ringEval p (direction j) • d j) q =
      ∑ j ∈ s, ringEval p (direction j) * d j q from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, ih]

include hd in
theorem acts (i : ℕ) : ringEval p (velocity i) = angular p d (p i) := by
  rw [angular_apply]
  simp_rw [← hd]
  match i with
  | 0 => simp [velocity, inc, ringEval]
  | 1 =>
    rw [Finset.sum_eq_single (5 : Fin 6)]
    · simp [velocity, inc, ringEval]
    · intro j _ hj
      have h5 : j.val ≠ 5 := fun h => hj (Fin.ext h)
      simp [inc, h5, ringEval]
    · simp
  | n+2 =>
    by_cases h : n < 5
    · rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin 6)]
      · simp [velocity, inc, h, ringEval]
      · intro j _ hj
        have hn : j.val ≠ n := fun w => hj (Fin.ext w)
        simp [inc, hn, ringEval]
      · simp
    · simp [velocity, inc, h, ringEval]

include hh hu hd in
theorem determinant : (jac d (first p)).det =
    -(4 * 14 ^ 3 * ringEval p c * ringEval p m) * ringEval p omegaF := by
  have hrows (i : Fin 5) (j : Fin 6) :
      ringEval p (rows i j) = d j (ringEval p (data i)) := diff_eval p (d j) _ (hd j) _
  rw [omegaF, diff_eval _ _ _ (acts p d hd), angular_apply, Finset.mul_sum, det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := cofactor p hh hu j
  simp_rw [hrows] at h
  change (-1 : K)^j.val * d j (ringEval p F) *
      (of fun i k => d (j.succAbove k) (ringEval p (data i))).det = _
  rw [mul_right_comm, h]
  ring

end KleinRadial
