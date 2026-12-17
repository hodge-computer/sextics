import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import HodgeComputer.Constructions.DoubleOctic.CliffordMatrix

/-!
# Graded Koszul matrix factorizations and six-factor supertraces

Defines the `4 × 4` graded Koszul matrix factorization `(koszulP Y, koszulQ Y)`
of `qform Y = y₀ y₁ + y₂ y₃ + y₄ y₅`, proves the exact six-factor supertrace
determinant identity `str₆ = det`, and establishes commutator cancellation,
block upper-triangular additivity, and derivative anticommutation for
arbitrary rectangular graded matrix factorizations `(P, Q)`.
-/

set_option autoImplicit false

namespace KoszulTrace.KoszulMatrix

open Matrix DoubleOctic.CliffordMatrix

section Koszul4

variable {R : Type*} [CommRing R]

/-- The split quadratic form `y₀ y₁ + y₂ y₃ + y₄ y₅` on six entries. -/
def qform (Y : Fin 6 → R) : R :=
  Y 0 * Y 1 + Y 2 * Y 3 + Y 4 * Y 5

/-- Polar bilinear form of `qform`. -/
def polar (a b : Fin 6 → R) : R :=
  a 0 * b 1 + a 1 * b 0 + a 2 * b 3 + a 3 * b 2 + a 4 * b 5 + a 5 * b 4

/-- Odd-to-even `4 × 4` Koszul block on `Λ•(R³)`. -/
def koszulP (Y : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R
  | 0, 0 => Y 1
  | 0, 1 => Y 3
  | 0, 2 => Y 5
  | 0, 3 => 0
  | 1, 0 => 0
  | 1, 1 => -Y 4
  | 1, 2 => Y 2
  | 1, 3 => Y 1
  | 2, 0 => -Y 4
  | 2, 1 => 0
  | 2, 2 => Y 0
  | 2, 3 => -Y 3
  | 3, 0 => -Y 2
  | 3, 1 => Y 0
  | 3, 2 => 0
  | 3, 3 => Y 5

/-- Even-to-odd `4 × 4` Koszul block on `Λ•(R³)`. -/
def koszulQ (Y : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R
  | 0, 0 => Y 0
  | 0, 1 => 0
  | 0, 2 => -Y 5
  | 0, 3 => -Y 3
  | 1, 0 => Y 2
  | 1, 1 => -Y 5
  | 1, 2 => 0
  | 1, 3 => Y 1
  | 2, 0 => Y 4
  | 2, 1 => Y 3
  | 2, 2 => Y 1
  | 2, 3 => 0
  | 3, 0 => 0
  | 3, 1 => Y 0
  | 3, 2 => -Y 2
  | 3, 3 => Y 4

private def qpMat (a b : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R
  | 0, 0 => a 0 * b 1 + a 3 * b 2 + a 5 * b 4
  | 0, 1 => a 0 * b 3 - a 3 * b 0
  | 0, 2 => a 0 * b 5 - a 5 * b 0
  | 0, 3 => -(a 3 * b 5) + a 5 * b 3
  | 1, 0 => -(a 1 * b 2) + a 2 * b 1
  | 1, 1 => a 1 * b 0 + a 2 * b 3 + a 5 * b 4
  | 1, 2 => a 2 * b 5 - a 5 * b 2
  | 1, 3 => a 1 * b 5 - a 5 * b 1
  | 2, 0 => -(a 1 * b 4) + a 4 * b 1
  | 2, 1 => -(a 3 * b 4) + a 4 * b 3
  | 2, 2 => a 1 * b 0 + a 3 * b 2 + a 4 * b 5
  | 2, 3 => -(a 1 * b 3) + a 3 * b 1
  | 3, 0 => a 2 * b 4 - a 4 * b 2
  | 3, 1 => -(a 0 * b 4) + a 4 * b 0
  | 3, 2 => a 0 * b 2 - a 2 * b 0
  | 3, 3 => a 0 * b 1 + a 2 * b 3 + a 4 * b 5

private def pqMat (a b : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R
  | 0, 0 => a 1 * b 0 + a 3 * b 2 + a 5 * b 4
  | 0, 1 => -(a 3 * b 5) + a 5 * b 3
  | 0, 2 => -(a 1 * b 5) + a 5 * b 1
  | 0, 3 => -(a 1 * b 3) + a 3 * b 1
  | 1, 0 => a 2 * b 4 - a 4 * b 2
  | 1, 1 => a 1 * b 0 + a 2 * b 3 + a 4 * b 5
  | 1, 2 => -(a 1 * b 2) + a 2 * b 1
  | 1, 3 => a 1 * b 4 - a 4 * b 1
  | 2, 0 => a 0 * b 4 - a 4 * b 0
  | 2, 1 => a 0 * b 3 - a 3 * b 0
  | 2, 2 => a 0 * b 1 + a 3 * b 2 + a 4 * b 5
  | 2, 3 => -(a 3 * b 4) + a 4 * b 3
  | 3, 0 => a 0 * b 2 - a 2 * b 0
  | 3, 1 => -(a 0 * b 5) + a 5 * b 0
  | 3, 2 => a 2 * b 5 - a 5 * b 2
  | 3, 3 => a 0 * b 1 + a 2 * b 3 + a 5 * b 4

private theorem koszulQ_mul_koszulP (a b : Fin 6 → R) :
    koszulQ a * koszulP b = qpMat a b := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, koszulQ, koszulP, qpMat, Fin.isValue]; ring

private theorem koszulP_mul_koszulQ (a b : Fin 6 → R) :
    koszulP a * koszulQ b = pqMat a b := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, koszulP, koszulQ, pqMat, Fin.isValue]; ring

theorem koszul_PQ (Y : Fin 6 → R) :
    koszulP Y * koszulQ Y = qform Y • (1 : Matrix (Fin 4) (Fin 4) R) := by
  rw [koszulP_mul_koszulQ]
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [pqMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, qform,
      Fin.reduceEq, ite_true, ite_false]; ring

theorem koszul_QP (Y : Fin 6 → R) :
    koszulQ Y * koszulP Y = qform Y • (1 : Matrix (Fin 4) (Fin 4) R) := by
  rw [koszulQ_mul_koszulP]
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [qpMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, qform,
      Fin.reduceEq, ite_true, ite_false]; ring

theorem koszul_PQ_polar (a b : Fin 6 → R) :
    koszulP a * koszulQ b + koszulP b * koszulQ a =
      polar a b • (1 : Matrix (Fin 4) (Fin 4) R) := by
  rw [koszulP_mul_koszulQ, koszulP_mul_koszulQ]
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [Matrix.add_apply, pqMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, polar,
      Fin.reduceEq, ite_true, ite_false]; ring

theorem koszul_QP_polar (a b : Fin 6 → R) :
    koszulQ a * koszulP b + koszulQ b * koszulP a =
      polar a b • (1 : Matrix (Fin 4) (Fin 4) R) := by
  rw [koszulQ_mul_koszulP, koszulQ_mul_koszulP]
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [Matrix.add_apply, qpMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, polar,
      Fin.reduceEq, ite_true, ite_false]; ring

theorem koszulP_add (a b : Fin 6 → R) : koszulP (a + b) = koszulP a + koszulP b := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [Matrix.add_apply, Pi.add_apply, koszulP, neg_add, add_zero]

theorem koszulQ_add (a b : Fin 6 → R) : koszulQ (a + b) = koszulQ a + koszulQ b := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [Matrix.add_apply, Pi.add_apply, koszulQ, neg_add, add_zero]

theorem koszulP_smul (c : R) (a : Fin 6 → R) : koszulP (c • a) = c • koszulP a := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, koszulP, mul_neg, mul_zero]

theorem koszulQ_smul (c : R) (a : Fin 6 → R) : koszulQ (c • a) = c • koszulQ a := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, koszulQ, mul_neg, mul_zero]

private theorem diag_str4_zero {x0 y0 x1 y1 x2 y2 x0' y0' x1' y1' x2' y2' : R} :
    ((x0 + y1 + y2) * (x0' + y1' + y2') + (y0 + x1 + y2) * (y0' + x1' + y2') +
     (y0 + y1 + x2) * (y0' + y1' + x2') + (x0 + x1 + x2) * (x0' + x1' + x2')) -
    ((y0 + y1 + y2) * (y0' + y1' + y2') + (y0 + x1 + x2) * (y0' + x1' + x2') +
     (x0 + y1 + x2) * (x0' + y1' + x2') + (x0 + x1 + y2) * (x0' + x1' + y2')) = 0 := by
  ring

/-- The four-factor Koszul supertrace vanishes identically. -/
theorem str4_zero (a b c d : Fin 6 → R) :
    (koszulQ a * koszulP b * koszulQ c * koszulP d).trace -
      (koszulP a * koszulQ b * koszulP c * koszulQ d).trace = 0 := by
  have h1 : koszulQ a * koszulP b * koszulQ c * koszulP d = qpMat a b * qpMat c d := by
    rw [Matrix.mul_assoc (koszulQ a * koszulP b), koszulQ_mul_koszulP, koszulQ_mul_koszulP]
  have h2 : koszulP a * koszulQ b * koszulP c * koszulQ d = pqMat a b * pqMat c d := by
    rw [Matrix.mul_assoc (koszulP a * koszulQ b), koszulP_mul_koszulQ, koszulP_mul_koszulQ]
  rw [h1, h2]
  set A := qpMat a b; set B := qpMat c d; set C := pqMat a b; set D := pqMat c d
  have h01 : A 0 1 * B 1 0 = C 2 1 * D 1 2 := rfl
  have h10 : A 1 0 * B 0 1 = C 1 2 * D 2 1 := rfl
  have h02 : A 0 2 * B 2 0 = C 3 1 * D 1 3 := by simp only [A, B, C, D, qpMat, pqMat]; ring
  have h20 : A 2 0 * B 0 2 = C 1 3 * D 3 1 := by simp only [A, B, C, D, qpMat, pqMat]; ring
  have h03 : A 0 3 * B 3 0 = C 0 1 * D 1 0 := rfl
  have h30 : A 3 0 * B 0 3 = C 1 0 * D 0 1 := rfl
  have h12 : A 1 2 * B 2 1 = C 3 2 * D 2 3 := rfl
  have h21 : A 2 1 * B 1 2 = C 2 3 * D 3 2 := rfl
  have h13 : A 1 3 * B 3 1 = C 0 2 * D 2 0 := by simp only [A, B, C, D, qpMat, pqMat]; ring
  have h31 : A 3 1 * B 1 3 = C 2 0 * D 0 2 := by simp only [A, B, C, D, qpMat, pqMat]; ring
  have h23 : A 2 3 * B 3 2 = C 0 3 * D 3 0 := rfl
  have h32 : A 3 2 * B 2 3 = C 3 0 * D 0 3 := rfl
  have hdiag : (A 0 0 * B 0 0 + A 1 1 * B 1 1 + A 2 2 * B 2 2 + A 3 3 * B 3 3) -
      (C 0 0 * D 0 0 + C 1 1 * D 1 1 + C 2 2 * D 2 2 + C 3 3 * D 3 3) = 0 := by
    simp only [A, B, C, D, qpMat, pqMat]
    exact diag_str4_zero
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four]
  rw [h01, h10, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32]
  rw [← hdiag]
  ring

/-- Raw six-factor Koszul supertrace of six row vectors. -/
def str6 (M : Fin 6 → Fin 6 → R) : R :=
  (koszulQ (M 0) * koszulP (M 1) * koszulQ (M 2) *
      koszulP (M 3) * koszulQ (M 4) * koszulP (M 5)).trace -
    (koszulP (M 0) * koszulQ (M 1) * koszulP (M 2) *
      koszulQ (M 3) * koszulP (M 4) * koszulQ (M 5)).trace

private def rot6 (M : Fin 6 → Fin 6 → R) : Fin 6 → Fin 6 → R :=
  fun i => M (i + 1)

private theorem str6_rot (M : Fin 6 → Fin 6 → R) : str6 (rot6 M) = -str6 M := by
  have h1 : (koszulQ (M 1) * koszulP (M 2) * koszulQ (M 3) *
      koszulP (M 4) * koszulQ (M 5) * koszulP (M 0)).trace =
      (koszulP (M 0) * koszulQ (M 1) * koszulP (M 2) *
        koszulQ (M 3) * koszulP (M 4) * koszulQ (M 5)).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : (koszulP (M 1) * koszulQ (M 2) * koszulP (M 3) *
      koszulQ (M 4) * koszulP (M 5) * koszulQ (M 0)).trace =
      (koszulQ (M 0) * koszulP (M 1) * koszulQ (M 2) *
        koszulP (M 3) * koszulQ (M 4) * koszulP (M 5)).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  change (koszulQ (M 1) * koszulP (M 2) * koszulQ (M 3) *
      koszulP (M 4) * koszulQ (M 5) * koszulP (M 0)).trace -
    (koszulP (M 1) * koszulQ (M 2) * koszulP (M 3) *
      koszulQ (M 4) * koszulP (M 5) * koszulQ (M 0)).trace = -str6 M
  rw [h1, h2, str6, neg_sub]

private theorem str6_rot_iter (k : ℕ) (M : Fin 6 → Fin 6 → R) :
    str6 (rot6^[k] M) = (-1 : R) ^ k * str6 M := by
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', str6_rot, ih, pow_succ]
    ring

omit [CommRing R] in
private theorem rot6_iter_apply (k : ℕ) (M : Fin 6 → Fin 6 → R) (i : Fin 6) :
    rot6^[k] M i = M (i + Fin.ofNat 6 k) := by
  induction k generalizing M i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, rot6]
    have h : i + Fin.ofNat 6 k + 1 = i + Fin.ofNat 6 (k + 1) := by
      rw [add_assoc]; congr 1
      apply Fin.ext; change (k % 6 + 1) % 6 = (k + 1) % 6; omega
    rw [h]

private theorem str6_eq_zero_01 (M : Fin 6 → Fin 6 → R) (h : M 0 = M 1) : str6 M = 0 := by
  unfold str6
  rw [h, koszul_QP, koszul_PQ]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, ← smul_sub,
    str4_zero, smul_zero]

private theorem str6_swap_01 (M : Fin 6 → Fin 6 → R) :
    str6 M + str6 (M ∘ Equiv.swap (0 : Fin 6) 1) = 0 := by
  have hs0 : (M ∘ Equiv.swap (0 : Fin 6) 1) 0 = M 1 := rfl
  have hs1 : (M ∘ Equiv.swap (0 : Fin 6) 1) 1 = M 0 := rfl
  have hs2 : (M ∘ Equiv.swap (0 : Fin 6) 1) 2 = M 2 := rfl
  have hs3 : (M ∘ Equiv.swap (0 : Fin 6) 1) 3 = M 3 := rfl
  have hs4 : (M ∘ Equiv.swap (0 : Fin 6) 1) 4 = M 4 := rfl
  have hs5 : (M ∘ Equiv.swap (0 : Fin 6) 1) 5 = M 5 := rfl
  unfold str6
  rw [hs0, hs1, hs2, hs3, hs4, hs5]
  have h1 : (koszulQ (M 0) * koszulP (M 1) * koszulQ (M 2) *
        koszulP (M 3) * koszulQ (M 4) * koszulP (M 5)).trace +
      (koszulQ (M 1) * koszulP (M 0) * koszulQ (M 2) *
        koszulP (M 3) * koszulQ (M 4) * koszulP (M 5)).trace =
      polar (M 0) (M 1) • (koszulQ (M 2) * koszulP (M 3) * koszulQ (M 4) * koszulP (M 5)).trace := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.add_mul,
      ← Matrix.add_mul, koszul_QP_polar, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
  have h2 : (koszulP (M 0) * koszulQ (M 1) * koszulP (M 2) *
        koszulQ (M 3) * koszulP (M 4) * koszulQ (M 5)).trace +
      (koszulP (M 1) * koszulQ (M 0) * koszulP (M 2) *
        koszulQ (M 3) * koszulP (M 4) * koszulQ (M 5)).trace =
      polar (M 0) (M 1) • (koszulP (M 2) * koszulQ (M 3) * koszulP (M 4) * koszulQ (M 5)).trace := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.add_mul,
      ← Matrix.add_mul, koszul_PQ_polar, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
  have hsub : ∀ x y z w : R, (x - y) + (z - w) = (x + z) - (y + w) := fun _ _ _ _ => by ring
  rw [hsub, h1, h2, ← smul_sub, str4_zero, smul_zero]

private theorem str6_swap_adj (k : Fin 5) (M : Fin 6 → Fin 6 → R) :
    str6 (M ∘ Equiv.swap k.castSucc k.succ) = -str6 M := by
  have heq : rot6^[k.val] (M ∘ Equiv.swap k.castSucc k.succ) =
      (rot6^[k.val] M) ∘ Equiv.swap (0 : Fin 6) 1 := by
    ext i j
    simp only [Function.comp_apply, rot6_iter_apply]
    have hidx : Equiv.swap k.castSucc k.succ (i + Fin.ofNat 6 k.val) =
        Equiv.swap (0 : Fin 6) 1 i + Fin.ofNat 6 k.val := by
      fin_cases k <;> fin_cases i <;> decide
    rw [hidx]
  have h0 := str6_swap_01 (rot6^[k.val] M)
  rw [← heq, str6_rot_iter, str6_rot_iter] at h0
  have hmul := congrArg ((-1 : R) ^ k.val * ·) h0
  simp only [mul_add, mul_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul] at hmul
  exact eq_neg_of_add_eq_zero_right hmul

private theorem str6_eq_zero_adj (k : Fin 5) (M : Fin 6 → Fin 6 → R)
    (h : M k.castSucc = M k.succ) : str6 M = 0 := by
  have h0 : rot6^[k.val] M 0 = rot6^[k.val] M 1 := by
    rw [rot6_iter_apply, rot6_iter_apply, zero_add]
    have hk0 : Fin.ofNat 6 k.val = k.castSucc := by fin_cases k <;> decide
    have hk1 : (1 : Fin 6) + Fin.ofNat 6 k.val = k.succ := by fin_cases k <;> decide
    rw [hk1, hk0, h]
  have hz := str6_eq_zero_01 (rot6^[k.val] M) h0
  rw [str6_rot_iter] at hz
  have hmul := congrArg ((-1 : R) ^ k.val * ·) hz
  simp only [mul_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul] at hmul
  exact hmul

private theorem str6_eq_zero_of_lt {i j : Fin 6} (hlt : i < j) (M : Fin 6 → Fin 6 → R)
    (he : M i = M j) : str6 M = 0 := by
  induction hd : j.val - i.val generalizing i j M with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      have hi : i.val < 5 := by omega
      let k : Fin 5 := ⟨i.val, hi⟩
      have hk1 : k.castSucc = i := Fin.ext rfl
      have hk2 : k.succ = j := Fin.ext (by show i.val + 1 = j.val; omega)
      exact str6_eq_zero_adj k M (by rw [hk1, hk2]; exact he)
    | succ d =>
      have hj : j.val - 1 < 5 := by omega
      let k : Fin 5 := ⟨j.val - 1, hj⟩
      have hk2 : k.succ = j := Fin.ext (by show j.val - 1 + 1 = j.val; omega)
      have hne1 : i ≠ k.castSucc := by intro h; have := congrArg Fin.val h; simp [k] at this; omega
      have hne2 : i ≠ k.succ := by rw [hk2]; exact ne_of_lt hlt
      have hswap := str6_swap_adj k M
      have hzero : str6 (M ∘ Equiv.swap k.castSucc k.succ) = 0 := by
        apply ih (i := i) (j := k.castSucc) (by show i.val < j.val - 1; omega)
        · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
            Equiv.swap_apply_left]
          rw [hk2, he]
        · show j.val - 1 - i.val = d + 1; omega
      rw [hzero] at hswap
      exact neg_eq_zero.mp hswap.symm

omit [CommRing R] in
private theorem rot6_update (M : Fin 6 → Fin 6 → R) (i : Fin 6) (v : Fin 6 → R) :
    rot6^[i.val] (Function.update M i v) = Function.update (rot6^[i.val] M) 0 v := by
  ext j c
  rw [rot6_iter_apply]
  by_cases hj : j = 0
  · subst hj
    have hi : (0 : Fin 6) + Fin.ofNat 6 i.val = i := by fin_cases i <;> decide
    rw [hi, Function.update_self, Function.update_self]
  · have hne : j + Fin.ofNat 6 i.val ≠ i := by
      fin_cases i <;> fin_cases j <;> first | contradiction | decide
    rw [Function.update_of_ne hne, Function.update_of_ne hj, rot6_iter_apply]

private theorem str6_update_add_0 (M : Fin 6 → Fin 6 → R) (x y : Fin 6 → R) :
    str6 (Function.update M 0 (x + y)) =
      str6 (Function.update M 0 x) + str6 (Function.update M 0 y) := by
  have h0 (v : Fin 6 → R) : Function.update M 0 v 0 = v := Function.update_self 0 v M
  have h1 (v : Fin 6 → R) : Function.update M 0 v 1 = M 1 := Function.update_of_ne (by decide) v M
  have h2 (v : Fin 6 → R) : Function.update M 0 v 2 = M 2 := Function.update_of_ne (by decide) v M
  have h3 (v : Fin 6 → R) : Function.update M 0 v 3 = M 3 := Function.update_of_ne (by decide) v M
  have h4 (v : Fin 6 → R) : Function.update M 0 v 4 = M 4 := Function.update_of_ne (by decide) v M
  have h5 (v : Fin 6 → R) : Function.update M 0 v 5 = M 5 := Function.update_of_ne (by decide) v M
  unfold str6
  simp only [h0, h1, h2, h3, h4, h5, koszulQ_add, koszulP_add, Matrix.add_mul, Matrix.trace_add]
  abel

private theorem str6_update_smul_0 (M : Fin 6 → Fin 6 → R) (c : R) (x : Fin 6 → R) :
    str6 (Function.update M 0 (c • x)) = c * str6 (Function.update M 0 x) := by
  have h0 (v : Fin 6 → R) : Function.update M 0 v 0 = v := Function.update_self 0 v M
  have h1 (v : Fin 6 → R) : Function.update M 0 v 1 = M 1 := Function.update_of_ne (by decide) v M
  have h2 (v : Fin 6 → R) : Function.update M 0 v 2 = M 2 := Function.update_of_ne (by decide) v M
  have h3 (v : Fin 6 → R) : Function.update M 0 v 3 = M 3 := Function.update_of_ne (by decide) v M
  have h4 (v : Fin 6 → R) : Function.update M 0 v 4 = M 4 := Function.update_of_ne (by decide) v M
  have h5 (v : Fin 6 → R) : Function.update M 0 v 5 = M 5 := Function.update_of_ne (by decide) v M
  unfold str6
  simp only [h0, h1, h2, h3, h4, h5, koszulQ_smul, koszulP_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  ring

private theorem str6_update_add (M : Fin 6 → Fin 6 → R) (i : Fin 6) (x y : Fin 6 → R) :
    str6 (Function.update M i (x + y)) =
      str6 (Function.update M i x) + str6 (Function.update M i y) := by
  have h := str6_update_add_0 (rot6^[i.val] M) x y
  rw [← rot6_update, ← rot6_update, ← rot6_update, str6_rot_iter, str6_rot_iter,
    str6_rot_iter] at h
  have hmul := congrArg ((-1 : R) ^ i.val * ·) h
  simp only [mul_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul] at hmul
  exact hmul

private theorem str6_update_smul (M : Fin 6 → Fin 6 → R) (i : Fin 6) (c : R) (x : Fin 6 → R) :
    str6 (Function.update M i (c • x)) = c * str6 (Function.update M i x) := by
  have h := str6_update_smul_0 (rot6^[i.val] M) c x
  rw [← rot6_update, ← rot6_update, str6_rot_iter, str6_rot_iter] at h
  have hmul := congrArg ((-1 : R) ^ i.val * ·) h
  simp only [← mul_assoc, mul_left_comm ((-1 : R) ^ i.val) c, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul, mul_one] at hmul
  exact hmul

/-- `str6` packaged as an alternating 6-linear map on `Fin 6 → R`. -/
noncomputable def str6Alt :
    AlternatingMap R (Fin 6 → R) R (Fin 6) where
  toFun := str6
  map_update_add' := fun {inst} M i x y => by
    have hinst : inst = instDecidableEqFin 6 := Subsingleton.elim _ _
    subst hinst
    exact str6_update_add M i x y
  map_update_smul' := fun {inst} M i c x => by
    have hinst : inst = instDecidableEqFin 6 := Subsingleton.elim _ _
    subst hinst
    simpa [smul_eq_mul] using str6_update_smul M i c x
  map_eq_zero_of_eq' M i j hij hne := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact str6_eq_zero_of_lt h M hij
    · exact str6_eq_zero_of_lt h M hij.symm

private theorem str6_one : str6 (1 : Matrix (Fin 6) (Fin 6) R) = 1 := by
  let I : Matrix (Fin 6) (Fin 6) R := 1
  have hQP01 : koszulQ (I 0) * koszulP (I 1) = Matrix.diagonal ![1, 0, 0, 1] := by
    rw [koszulQ_mul_koszulP]; ext i j
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp [I, qpMat]
  have hQP23 : koszulQ (I 2) * koszulP (I 3) = Matrix.diagonal ![0, 1, 0, 1] := by
    rw [koszulQ_mul_koszulP]; ext i j
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp [I, qpMat]
  have hQP45 : koszulQ (I 4) * koszulP (I 5) = Matrix.diagonal ![0, 0, 1, 1] := by
    rw [koszulQ_mul_koszulP]; ext i j
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp [I, qpMat]
  have hPQ01 : koszulP (I 0) * koszulQ (I 1) = Matrix.diagonal ![0, 0, 1, 1] := by
    rw [koszulP_mul_koszulQ]; ext i j
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp [I, pqMat]
  have hPQ23 : koszulP (I 2) * koszulQ (I 3) = Matrix.diagonal ![0, 1, 0, 1] := by
    rw [koszulP_mul_koszulQ]; ext i j
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp [I, pqMat]
  have hPQ45 : koszulP (I 4) * koszulQ (I 5) = Matrix.diagonal ![0, 1, 1, 0] := by
    rw [koszulP_mul_koszulQ]; ext i j
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp [I, pqMat]
  have h1 : koszulQ (I 0) * koszulP (I 1) * koszulQ (I 2) *
      koszulP (I 3) * koszulQ (I 4) * koszulP (I 5) =
      (koszulQ (I 0) * koszulP (I 1)) * (koszulQ (I 2) * koszulP (I 3)) *
        (koszulQ (I 4) * koszulP (I 5)) := by simp only [Matrix.mul_assoc]
  have h2 : koszulP (I 0) * koszulQ (I 1) * koszulP (I 2) *
      koszulQ (I 3) * koszulP (I 4) * koszulQ (I 5) =
      (koszulP (I 0) * koszulQ (I 1)) * (koszulP (I 2) * koszulQ (I 3)) *
        (koszulP (I 4) * koszulQ (I 5)) := by simp only [Matrix.mul_assoc]
  change (koszulQ (I 0) * koszulP (I 1) * koszulQ (I 2) *
      koszulP (I 3) * koszulQ (I 4) * koszulP (I 5)).trace -
    (koszulP (I 0) * koszulQ (I 1) * koszulP (I 2) *
      koszulQ (I 3) * koszulP (I 4) * koszulQ (I 5)).trace = 1
  rw [h1, h2, hQP01, hQP23, hQP45, hPQ01, hPQ23, hPQ45]
  simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_four]

/-- Exact six-factor Koszul supertrace identity: `str₆(M) = det(M)` over any commutative ring. -/
theorem supertrace_six (M : Matrix (Fin 6) (Fin 6) R) :
    (koszulQ (M 0) * koszulP (M 1) * koszulQ (M 2) *
        koszulP (M 3) * koszulQ (M 4) * koszulP (M 5)).trace -
      (koszulP (M 0) * koszulQ (M 1) * koszulP (M 2) *
        koszulQ (M 3) * koszulP (M 4) * koszulQ (M 5)).trace = M.det := by
  let b := Pi.basisFun R (Fin 6)
  have hb : (⇑b : Fin 6 → Fin 6 → R) = (1 : Matrix (Fin 6) (Fin 6) R) := by
    ext i j
    simp [b, Matrix.one_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  have h1 : (str6Alt (R := R)) b = 1 := by
    show str6 (⇑b) = 1
    rw [hb]
    exact str6_one
  have hdet := (str6Alt (R := R)).eq_smul_basis_det b
  rw [h1, one_smul] at hdet
  exact (DFunLike.congr_fun hdet (fun i => M i)).trans (Pi.basisFun_det_apply (fun i => M i))

end Koszul4

section GradedTrace

variable {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [Fintype m]

/-- Six-factor supertrace of a graded pair `(P, Q)` of rectangular matrices. -/
def sprod (P : Fin 6 → Matrix n m R) (Q : Fin 6 → Matrix m n R) : R :=
  (Q 0 * P 1 * Q 2 * P 3 * Q 4 * P 5).trace -
    (P 0 * Q 1 * P 2 * Q 3 * P 4 * Q 5).trace

/-- Anticommutation of a graded derivative pair `(X, Y)` against `(P, Q)`. -/
def oddPair (P : Matrix n m R) (Q : Matrix m n R)
    (X : Matrix n m R) (Y : Matrix m n R) : Prop :=
  P * Y = -(X * Q) ∧ Q * X = -(Y * P)

/-- Gauge-adjusted odd-to-even block `X + C P - P E`. -/
def adjustP (P X : Matrix n m R) (C : Matrix n n R) (E : Matrix m m R) : Matrix n m R :=
  X + (C * P - P * E)

/-- Gauge-adjusted even-to-odd block `Y + E Q - Q C`. -/
def adjustQ (Q Y : Matrix m n R) (C : Matrix n n R) (E : Matrix m m R) : Matrix m n R :=
  Y + (E * Q - Q * C)

theorem oddPair.symm {P : Matrix n m R} {Q : Matrix m n R}
    {X : Matrix n m R} {Y : Matrix m n R} (h : oddPair P Q X Y) :
    oddPair Q P Y X :=
  ⟨h.2, h.1⟩

theorem oddPair_adjust {P : Matrix n m R} {Q : Matrix m n R}
    {X : Matrix n m R} {Y : Matrix m n R}
    (C : Matrix n n R) (E : Matrix m m R)
    (h : oddPair P Q X Y)
    (hPQ : P * Q * C = C * (P * Q)) (hQP : Q * P * E = E * (Q * P)) :
    oddPair P Q (adjustP P X C E) (adjustQ Q Y C E) := by
  constructor
  · simp only [adjustP, adjustQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      h.1, ← Matrix.mul_assoc, hPQ]
    simp only [Matrix.mul_assoc]
    abel
  · simp only [adjustP, adjustQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      h.2, ← Matrix.mul_assoc, hQP]
    simp only [Matrix.mul_assoc]
    abel

private theorem five_intertwine_PQ {P : Matrix n m R} {Q : Matrix m n R}
    {X₀ X₁ X₂ X₃ X₄ : Matrix n m R} {Y₀ Y₁ Y₂ Y₃ Y₄ : Matrix m n R}
    (h₀ : oddPair P Q X₀ Y₀) (h₁ : oddPair P Q X₁ Y₁) (h₂ : oddPair P Q X₂ Y₂)
    (h₃ : oddPair P Q X₃ Y₃) (h₄ : oddPair P Q X₄ Y₄) :
    P * (Y₀ * X₁ * Y₂ * X₃ * Y₄) = -(X₀ * Y₁ * X₂ * Y₃ * X₄ * Q) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P Y₀, h₀.1, Matrix.neg_mul, Matrix.mul_assoc X₀,
      ← Matrix.mul_assoc Q X₁, h₁.2, Matrix.neg_mul, Matrix.mul_assoc Y₁,
      ← Matrix.mul_assoc P Y₂, h₂.1, Matrix.neg_mul, Matrix.mul_assoc X₂,
      ← Matrix.mul_assoc Q X₃, h₃.2, Matrix.neg_mul, Matrix.mul_assoc Y₃,
      h₄.1]
  simp only [Matrix.mul_neg, neg_neg]

private theorem five_intertwine_QP {P : Matrix n m R} {Q : Matrix m n R}
    {X₀ X₁ X₂ X₃ X₄ : Matrix n m R} {Y₀ Y₁ Y₂ Y₃ Y₄ : Matrix m n R}
    (h₀ : oddPair P Q X₀ Y₀) (h₁ : oddPair P Q X₁ Y₁) (h₂ : oddPair P Q X₂ Y₂)
    (h₃ : oddPair P Q X₃ Y₃) (h₄ : oddPair P Q X₄ Y₄) :
    Q * (X₀ * Y₁ * X₂ * Y₃ * X₄) = -(Y₀ * X₁ * Y₂ * X₃ * Y₄ * P) :=
  five_intertwine_PQ h₀.symm h₁.symm h₂.symm h₃.symm h₄.symm

/-- Adjusting the last slot `(P₅, Q₅)` leaves the six-factor supertrace unchanged. -/
theorem sprod_adjust_last {P : Matrix n m R} {Q : Matrix m n R}
    {X₀ X₁ X₂ X₃ X₄ X₅ : Matrix n m R} {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : Matrix m n R}
    (C : Matrix n n R) (E : Matrix m m R)
    (h₀ : oddPair P Q X₀ Y₀) (h₁ : oddPair P Q X₁ Y₁) (h₂ : oddPair P Q X₂ Y₂)
    (h₃ : oddPair P Q X₃ Y₃) (h₄ : oddPair P Q X₄ Y₄) :
    (Y₀ * X₁ * Y₂ * X₃ * Y₄ * adjustP P X₅ C E).trace -
      (X₀ * Y₁ * X₂ * Y₃ * X₄ * adjustQ Q Y₅ C E).trace =
    (Y₀ * X₁ * Y₂ * X₃ * Y₄ * X₅).trace -
      (X₀ * Y₁ * X₂ * Y₃ * X₄ * Y₅).trace := by
  let W₁ := Y₀ * X₁ * Y₂ * X₃ * Y₄
  let W₂ := X₀ * Y₁ * X₂ * Y₃ * X₄
  have h1 : (W₁ * (C * P)).trace = -(W₂ * (Q * C)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc P W₁,
      five_intertwine_PQ h₀ h₁ h₂ h₃ h₄, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
  have h2 : (W₂ * (E * Q)).trace = -(W₁ * (P * E)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc Q W₂,
      five_intertwine_QP h₀ h₁ h₂ h₃ h₄, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
  change (W₁ * (X₅ + (C * P - P * E))).trace - (W₂ * (Y₅ + (E * Q - Q * C))).trace = _
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, h1, h2]
  ring

private theorem adjust_rotate {P : Matrix n m R} {Q : Matrix m n R}
    {X₀ X₁ X₂ X₃ X₄ X₅ : Matrix n m R} {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : Matrix m n R}
    (C : Matrix n n R) (E : Matrix m m R)
    (h₀ : oddPair P Q X₀ Y₀) (h₁ : oddPair P Q X₁ Y₁) (h₂ : oddPair P Q X₂ Y₂)
    (h₃ : oddPair P Q X₃ Y₃) (h₄ : oddPair P Q X₄ Y₄) :
    (Y₀ * X₁ * Y₂ * X₃ * Y₄ * adjustP P X₅ C E).trace -
      (X₀ * Y₁ * X₂ * Y₃ * X₄ * adjustQ Q Y₅ C E).trace =
    (X₅ * Y₀ * X₁ * Y₂ * X₃ * Y₄).trace -
      (Y₅ * X₀ * Y₁ * X₂ * Y₃ * X₄).trace := by
  rw [sprod_adjust_last C E h₀ h₁ h₂ h₃ h₄]
  have h1 : (Y₀ * X₁ * Y₂ * X₃ * Y₄ * X₅).trace = (X₅ * Y₀ * X₁ * Y₂ * X₃ * Y₄).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have h2 : (X₀ * Y₁ * X₂ * Y₃ * X₄ * Y₅).trace = (Y₅ * X₀ * Y₁ * X₂ * Y₃ * X₄).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h1, h2]

private theorem adjust_rotate_symm {P : Matrix n m R} {Q : Matrix m n R}
    {X₀ X₁ X₂ X₃ X₄ X₅ : Matrix n m R} {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : Matrix m n R}
    (C : Matrix n n R) (E : Matrix m m R)
    (h₀ : oddPair P Q X₀ Y₀) (h₁ : oddPair P Q X₁ Y₁) (h₂ : oddPair P Q X₂ Y₂)
    (h₃ : oddPair P Q X₃ Y₃) (h₄ : oddPair P Q X₄ Y₄) :
    (X₀ * Y₁ * X₂ * Y₃ * X₄ * adjustQ Q Y₅ C E).trace -
      (Y₀ * X₁ * Y₂ * X₃ * Y₄ * adjustP P X₅ C E).trace =
    (Y₅ * X₀ * Y₁ * X₂ * Y₃ * X₄).trace -
      (X₅ * Y₀ * X₁ * Y₂ * X₃ * Y₄).trace :=
  adjust_rotate (P := Q) (Q := P) E C h₀.symm h₁.symm h₂.symm h₃.symm h₄.symm

/-- All six slots may be gauge-adjusted simultaneously without changing the supertrace. -/
theorem sprod_adjust (P : Matrix n m R) (Q : Matrix m n R)
    (X : Fin 6 → Matrix n m R) (Y : Fin 6 → Matrix m n R)
    (C : Fin 6 → Matrix n n R) (E : Fin 6 → Matrix m m R)
    (h : ∀ j, oddPair P Q (X j) (Y j))
    (hPQ : ∀ j, P * Q * C j = C j * (P * Q))
    (hQP : ∀ j, Q * P * E j = E j * (Q * P)) :
    sprod (fun j => adjustP P (X j) (C j) (E j))
          (fun j => adjustQ Q (Y j) (C j) (E j)) = sprod X Y := by
  have e (j) := oddPair_adjust (C j) (E j) (h j) (hPQ j) (hQP j)
  dsimp only [sprod]
  rw [adjust_rotate (C 5) (E 5) (e 0) (e 1) (e 2) (e 3) (e 4),
      adjust_rotate_symm (C 4) (E 4) (h 5) (e 0) (e 1) (e 2) (e 3),
      adjust_rotate (C 3) (E 3) (h 4) (h 5) (e 0) (e 1) (e 2),
      adjust_rotate_symm (C 2) (E 2) (h 3) (h 4) (h 5) (e 0) (e 1),
      adjust_rotate (C 1) (E 1) (h 2) (h 3) (h 4) (h 5) (e 0),
      adjust_rotate_symm (C 0) (E 0) (h 1) (h 2) (h 3) (h 4) (h 5)]

/-- Block upper-triangular graded pairs have additive six-factor supertrace. -/
theorem sprod_upper {n' m' : Type*} [Fintype n'] [Fintype m']
    (P₁ : Fin 6 → Matrix n m R) (U : Fin 6 → Matrix n m' R) (P₂ : Fin 6 → Matrix n' m' R)
    (Q₁ : Fin 6 → Matrix m n R) (V : Fin 6 → Matrix m n' R) (Q₂ : Fin 6 → Matrix m' n' R) :
    sprod (fun j => Matrix.fromBlocks (P₁ j) (U j) 0 (P₂ j))
          (fun j => Matrix.fromBlocks (Q₁ j) (V j) 0 (Q₂ j)) =
      sprod P₁ Q₁ + sprod P₂ Q₂ := by
  simp only [sprod, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
  ring

/-- Differentiating `P * Q = f • 1` and `Q * P = f • 1` yields an anticommuting pair
whenever `φ (δ f) = 0`. -/
theorem oddPair_derivative [DecidableEq n] [DecidableEq m]
    (δ : Derivation ℤ R R) (P : Matrix n m R) (Q : Matrix m n R) (f : R)
    (hPQ : P * Q = f • (1 : Matrix n n R)) (hQP : Q * P = f • (1 : Matrix m m R))
    {S : Type*} [CommRing S] (φ : R →+* S) (hf : φ (δ f) = 0) :
    oddPair (P.map φ) (Q.map φ) ((P.map δ).map φ) ((Q.map δ).map φ) := by
  constructor
  · have e : ((P * Q).map δ).map φ = 0 := by
      ext i j; by_cases h : i = j <;> simp [hPQ, h, hf]
    rw [matrix_leibniz] at e
    have eq : (P.map δ * Q).map φ + (P * Q.map δ).map φ = 0 := by
      rw [← e]; ext i j; simp only [Matrix.map_apply, Matrix.add_apply, map_add]
    rw [Matrix.map_mul, Matrix.map_mul, add_comm] at eq
    exact eq_neg_of_add_eq_zero_left eq
  · have e : ((Q * P).map δ).map φ = 0 := by
      ext i j; by_cases h : i = j <;> simp [hQP, h, hf]
    rw [matrix_leibniz] at e
    have eq : (Q.map δ * P).map φ + (Q * P.map δ).map φ = 0 := by
      rw [← e]; ext i j; simp only [Matrix.map_apply, Matrix.add_apply, map_add]
    rw [Matrix.map_mul, Matrix.map_mul, add_comm] at eq
    exact eq_neg_of_add_eq_zero_left eq

end GradedTrace

end KoszulTrace.KoszulMatrix
