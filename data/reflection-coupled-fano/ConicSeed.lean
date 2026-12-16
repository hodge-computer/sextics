import Proposal.ConicIncidence
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
An explicit weighted conic on the characteristic-eleven reduction of the
reflection quotient `H_{5/7} = 0` (where `5/7 ≡ -4 (mod 11)`), obtained by
pulling back a weighted line from the reflection quotient of the hyperplane
slice `{x₃ = 0}` where the coupling collapses to a single term. Its full
twelve-by-twelve incidence Jacobian on `H_{5/7}` is invertible over `ZMod 11`,
checked by an explicit right inverse via `decide`.
-/

noncomputable section

namespace ReflectionCoupledFano

open Polynomial

instance fact_prime_11 : Fact (Nat.Prime 11) := ⟨by decide⟩

abbrev SeedField := ZMod 11

def seedCoupling : SeedField := -4

theorem seed_char : (11 : SeedField[X]) = 0 := by
  rw [← map_ofNat (Polynomial.C (R := SeedField)) 11]
  rw [show (OfNat.ofNat 11 : SeedField) = 0 from rfl, map_zero]

def seedCurve : Fin 6 → SeedField[X] :=
  ![1 - 3 * X ^ 2, X, 5 + 4 * X ^ 2, 0, 3 - 3 * X + 2 * X ^ 2,
    -4 + 4 * X - 2 * X ^ 2 - X ^ 3 - 3 * X ^ 4]

theorem seedCurve_equation : H (Polynomial.C seedCoupling) seedCurve = 0 := by
  simp only [H, seedCoupling, seedCurve, map_neg, map_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (1481 - 354 * X + 7971 * X ^ 2 - 2584 * X ^ 3 + 17838 * X ^ 4 -
    5090 * X ^ 5 + 19202 * X ^ 6 - 3412 * X ^ 7 + 10783 * X ^ 8 - 899 * X ^ 9 +
    2973 * X ^ 10 - 81 * X ^ 11 + 442 * X ^ 12) * seed_char

def seedTable : Fin 6 → Fin 11 → SeedField :=
  ![![6, 2, 3, 6, 5, 7, 7, 10, 7, 8, 5],
    ![2, 5, 0, 0, 0, 4, 0, 0, 0, 9, 9],
    ![6, 0, 2, 0, 1, 0, 3, 0, 10, 0, 6],
    ![10, 10, 1, 0, 0, 1, 10, 7, 6, 7, 10],
    ![6, 8, 4, 8, 5, 0, 7, 6, 2, 10, 5],
    ![4, 8, 9, 2, 10, 5, 4, 4, 5, 0, 0]]

def seedGradient (k : Fin 6) : SeedField[X] :=
  ∑ m : Fin 11, Polynomial.C (seedTable k m) * X ^ (m : ℕ)

def seedCoeff (n : ℕ) (k : Fin 6) : SeedField :=
  if h : n < 11 then seedTable k ⟨n, h⟩ else 0

theorem seedGradient_coeff (k : Fin 6) (n : ℕ) :
    (seedGradient k).coeff n = seedCoeff n k := by
  simp only [seedGradient, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, seedCoeff]
  split_ifs with hn
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro h
      apply hb
      exact Fin.ext h.symm
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [ite_eq_right]
    intro h
    have := b.isLt
    omega

theorem seedCurve_gradient :
    gradient (Polynomial.C seedCoupling) seedCurve = seedGradient := by
  funext k
  fin_cases k
  · simp [gradient, seedCoupling, seedCurve, seedGradient, seedTable,
      Fin.sum_univ_succ, map_ofNat]
    linear_combination (26 * X - 87 * X ^ 2 + 126 * X ^ 3 - 67 * X ^ 4 + 83 * X ^ 5 -
      201 * X ^ 6 + 42 * X ^ 7 + 197 * X ^ 8 + 8 * X ^ 9 - 133 * X ^ 10) * seed_char
  · simp [gradient, seedCoupling, seedCurve, seedGradient, seedTable,
      Fin.sum_univ_succ, map_ofNat]
    linear_combination (26 - 79 * X + 48 * X ^ 2 + 120 * X ^ 3 - 296 * X ^ 4 + 294 * X ^ 5 -
      208 * X ^ 6 + 136 * X ^ 7 - 120 * X ^ 8 + 69 * X ^ 9 - 27 * X ^ 10) * seed_char
  · simp [gradient, seedCoupling, seedCurve, seedGradient, seedTable,
      Fin.sum_univ_succ, map_ofNat]
    linear_combination (1704 + 6818 * X ^ 2 + 10909 * X ^ 4 + 8727 * X ^ 6 +
      3490 * X ^ 8 + 558 * X ^ 10) * seed_char
  · simp [gradient, seedCoupling, seedCurve, seedGradient, seedTable,
      Fin.sum_univ_succ, map_ofNat]
    linear_combination (-410 + 358 * X + 121 * X ^ 2 - 532 * X ^ 3 + 2688 * X ^ 4 -
      2559 * X ^ 5 + 3886 * X ^ 6 - 2289 * X ^ 7 + 2082 * X ^ 8 - 621 * X ^ 9 +
      418 * X ^ 10) * seed_char
  · simp [gradient, seedCoupling, seedCurve, seedGradient, seedTable,
      Fin.sum_univ_succ, map_ofNat]
    linear_combination (132 - 646 * X + 1732 * X ^ 2 - 3108 * X ^ 3 + 3991 * X ^ 4 -
      3766 * X ^ 5 + 2639 * X ^ 6 - 1410 * X ^ 7 + 554 * X ^ 8 - 158 * X ^ 9 +
      17 * X ^ 10) * seed_char
  · simp [gradient, seedCoupling, seedCurve, seedGradient, seedTable,
      Fin.sum_univ_succ, map_ofNat]
    linear_combination (4 - 16 * X + 21 * X ^ 2 + 2 * X ^ 3 - 26 * X ^ 4 + 37 * X ^ 5 -
      23 * X ^ 6 + 10 * X ^ 7 + 2 * X ^ 8) * seed_char

def seedMatrix : Matrix Index Index SeedField := fun i k =>
  if k.2.val + 1 ≤ equationDegree i then
    seedCoeff (equationDegree i - (k.2.val + 1)) k.1
  else 0

def seedInvTable : Fin 12 → Fin 12 → SeedField :=
  ![![9, 3, 10, 4, 4, 4, 4, 10, 9, 5, 3, 0],
    ![8, 0, 2, 5, 1, 4, 9, 7, 0, 0, 5, 7],
    ![3, 5, 3, 5, 5, 4, 0, 1, 7, 1, 0, 7],
    ![5, 6, 5, 0, 6, 9, 2, 0, 1, 8, 8, 3],
    ![3, 1, 7, 4, 3, 9, 8, 5, 7, 10, 8, 10],
    ![1, 6, 6, 3, 9, 3, 1, 3, 4, 8, 3, 9],
    ![6, 1, 10, 4, 4, 10, 4, 0, 10, 4, 8, 4],
    ![8, 0, 4, 2, 5, 1, 10, 3, 6, 4, 6, 2],
    ![1, 10, 4, 4, 8, 1, 3, 0, 10, 4, 2, 2],
    ![1, 4, 9, 5, 7, 5, 8, 1, 10, 1, 9, 6],
    ![0, 7, 8, 8, 9, 7, 6, 10, 4, 5, 10, 7],
    ![6, 4, 6, 2, 3, 4, 5, 2, 10, 4, 9, 9]]

def seedMatrixInv : Matrix Index Index SeedField := fun i k =>
  seedInvTable (finProdFinEquiv i) (finProdFinEquiv k)

theorem seedMatrix_mul_inv : seedMatrix * seedMatrixInv = 1 := by
  decide

theorem seedMatrix_det_isUnit : IsUnit seedMatrix.det :=
  Matrix.isUnit_det_of_right_inverse seedMatrix_mul_inv

end ReflectionCoupledFano

#print axioms ReflectionCoupledFano.seedCurve_equation
#print axioms ReflectionCoupledFano.seedMatrix_det_isUnit
