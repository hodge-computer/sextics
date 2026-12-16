import Mathlib.Tactic.FinCases
import Proposal.KleinAngular
import Proposal.KleinTangent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Signed five-row minors before taking the pencil

The intermediate coordinates a, b, U, V, 14Q give cofactors of degree
five with two disjoint triples in their first four rows. The remaining
change of variables will only need a small scalar determinant.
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
