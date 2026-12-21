import Mathlib.Tactic.FinCases
import Proposal.KleinAngular
import Proposal.KleinCheck
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Signed five-row minors before taking the pencil

The intermediate coordinates a, b, U, V, 14Q give cofactors of degree
five with two disjoint triples in their first four rows. The remaining
change of variables will only need a small scalar determinant.
This determinant calculation is due to fqlx.
Prepared with OpenAI Codex.
-/

namespace KleinMinor

open KleinRadix KleinAngular KleinTangent PolynomialEncoding.SignedExpressions
open Matrix

def total : {n : ℕ} → (Fin n → E) → E
  | 0, _ => 0
  | _+1, f => sumE (f 0) (total fun i => f i.succ)

def detE : {n : ℕ} → (Fin n → Fin n → E) → E
  | 0, _ => 1
  | _+1, M => total fun j =>
      product (product ((-1 : E) ^ j.val) (M 0 j)) (detE (fun i k => M i.succ (j.succAbove k)))

variable {K : Type*} [CommRing K] (p : ℕ → K)

theorem total_eval {n : ℕ} (f : Fin n → E) :
    ringEval p (total f) = ∑ i, ringEval p (f i) := by
  induction n with
  | zero => simp [total, ringEval]
  | succ n ih => rw [total, sum_eval, ih, Fin.sum_univ_succ]

theorem det_eval {n : ℕ} (M : Fin n → Fin n → E) :
    ringEval p (detE M) = (of fun i j => ringEval p (M i j)).det := by
  induction n with
  | zero => simp [detE, ringEval]
  | succ n ih =>
    rw [detE, total_eval, det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [product_eval, product_eval, eval_pow, eval_neg, ih]
    simp only [ringEval, Nat.cast_one, of_apply]
    rfl

def inc (i : Fin 6) : ℕ → E
  | 0 => 0
  | 1 => if i.val = 5 then 1 else 0
  | j+2 => if j < 5 ∧ i.val = j then 1 else 0

def data : Fin 5 → E := ![a, b, U, V, 14*Q]

def rows (i : Fin 5) (j : Fin 6) : E := diff (inc j) (data i)

def signed (j : Fin 6) : E :=
  (-1 : E) ^ j.val * detE (fun i k => rows i (j.succAbove k))

def compare (j : Fin 6) : E :=
  signed j + 4 * 14 ^ 3 * c * m * direction j

theorem degree (j : Fin 6) : grade (compare j) = some 5 := by
  fin_cases j <;> decide +kernel

theorem minor_check (j : Fin 6) : test 5 (2^64) (reduce (compare j)) = true := by
  fin_cases j <;> decide +kernel

theorem cofactor {K : Type*} [Field K] (p : ℕ → K)
    (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hu : p 1 ≠ 0) (j : Fin 6) :
    (-1 : K) ^ j.val * (of fun i k => ringEval p (rows i (j.succAbove k))).det =
      -(4 * 14 ^ 3 * ringEval p c * ringEval p m * ringEval p (direction j)) := by
  have H := KleinTangent.zero p hh hu 5 (2^64) (by decide) (degree j) (minor_check j)
  rw [compare, eval_add, signed, eval_mul, eval_pow, eval_neg, det_eval] at H
  simp only [eval_pow, enum, ringEval, Nat.cast_ofNat, Nat.cast_one] at H
  exact eq_neg_of_add_eq_zero_left H

end KleinMinor

/-!
## The first Jacobian

The density of the map (F, a, b, U, V, 14Q) is the product of c,
the angular cross term, and the angular derivative. All six derivatives
here are arbitrary derivations with the specified values on the inputs.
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
