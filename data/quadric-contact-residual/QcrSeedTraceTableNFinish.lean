import Proposal.QcrSeedTraceTableNSeal

/-!
# Bordered-determinant reduction of the index-28 numerator

The lift/Euler sum is a single determinant. This reduction avoids expanding
its coefficients. The arithmetic comparison with the frozen numerator vector
remains open; this module does not yet export `numerator_identification`.
-/

set_option autoImplicit false

namespace QcrSeedTraceTableNFinish
open QcrSeedTraceCert28
open scoped BigOperators Matrix

/-- Euler, lift, and tangent rows in their original coordinate order. -/
def borderedMatrix {R : Type*} (z a b : Fin 6 → R) (v : Fin 3 → Fin 6 → R) :
    Matrix (Fin 6) (Fin 6) R := ![z, a, b, v 0, v 1, v 2]

private theorem rows_det {R : Type*} [CommRing R]
    (z a b : Fin 6 → R) (v : Fin 3 → Fin 6 → R) :
    (borderedMatrix z a b v).det =
      ∑ k : Fin 6, (-1 : R) ^ k.val * z k *
        ∑ l : Fin 5, (-1 : R) ^ l.val * a (k.succAbove l) *
          ∑ m : Fin 4, (-1 : R) ^ m.val * b (k.succAbove (l.succAbove m)) *
            Matrix.det (fun r q ↦ v r (k.succAbove (l.succAbove (m.succAbove q)))) := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro k _
  simp only [borderedMatrix, Matrix.cons_val_zero]
  congr 1
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro m _
  congr 1

/-- The lift/Euler contraction is a single bordered determinant. -/
theorem euler_sum_det {R : Type*} [CommRing R]
    (z a b : Fin 6 → R) (v : Fin 3 → Fin 6 → R) :
    (∑ i : Fin 6, ∑ j : Fin 6, (a i * b j) * eulerDeterminant z v i j) =
      (borderedMatrix z a b v).det := by
  rw [rows_det]
  simp only [eulerDeterminant, Finset.mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, k, 2, i]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, k, 2, l, 2, i]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, k, 2, l]
    rw [Finset.sum_comm]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

open QcrSeedTraceTableN QcrSeedTraceST QcrMonomials QcrSeedSpecialization

/-- The six rows used in the index-28 lift/Euler numerator. -/
noncomputable def numeratorMatrix : Matrix (Fin 6) (Fin 6) QcrSeedTraceST.P :=
  borderedMatrix MvPolynomial.X hyperplaneLift0 hyperplaneLift1 tangentPolynomial

/-- A determinant formula for the numerator, without expanding its coefficients. -/
theorem numeratorPolynomial_eq_determinant :
    numeratorPolynomial = orbitPoly SeedField (B6 ⟨28, by decide⟩) * numeratorMatrix.det := by
  exact congrArg (orbitPoly SeedField (B6 ⟨28, by decide⟩) * ·)
    (euler_sum_det MvPolynomial.X hyperplaneLift0 hyperplaneLift1 tangentPolynomial)

end QcrSeedTraceTableNFinish
