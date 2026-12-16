import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The five-variable quadratic presentation

Algebraic identities for the determinant argument in Section 5 of
*A matrix proof of the certificate*. The coefficients may lie
in any commutative ring. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.CliffordMatrix

open Matrix
variable {R : Type*} [CommRing R]

/-- The five coordinates are a, b, c, h, k in this order. -/
def quad (Y : Fin 5 → R) : R := -Y 0 * Y 0 + Y 1 * Y 2 + Y 3 * Y 4

/-- A square root of the negative of the quadratic form. -/
def cliff (Y : Fin 5 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![Y 0, 0, Y 1, Y 3;
     0, Y 0, -Y 4, Y 2;
     -Y 2, Y 3, -Y 0, 0;
     -Y 4, -Y 1, 0, -Y 0]

theorem cliff_square (Y : Fin 5 → R) :
    cliff Y * cliff Y = (-quad Y) • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliff, quad, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The ordered trace, with the sign fixed by the order of the five columns. -/
theorem trace_five (M : Matrix (Fin 5) (Fin 5) R) :
    trace (cliff (M 0) * cliff (M 1) * cliff (M 2) * cliff (M 3) * cliff (M 4)) =
      M.det := by
  simp [Matrix.trace, cliff, Fin.sum_univ_succ,
    Matrix.det_succ_row_zero, Matrix.submatrix_apply, Fin.succAbove]
  ring

/-- The polynomial path used to kill the first row at parameter zero. -/
def path (Y : Fin 5 → R) (U V s : R) : Fin 5 → R :=
  ![s * Y 0, Y 1, Y 2 + (s^2 - 1) * Y 0^2 * V, Y 3,
    Y 4 + (s^2 - 1) * Y 0^2 * U]

theorem path_quad (Y : Fin 5 → R) {U V : R} (s : R)
    (h : U * Y 3 + V * Y 1 = 1) : quad (path Y U V s) = quad Y := by
  have H : quad (path Y U V s) = quad Y +
      (s^2 - 1) * Y 0^2 * (U * Y 3 + V * Y 1 - 1) := by
    simp [quad, path]
    ring
  rw [H, h, sub_self, mul_zero, add_zero]

theorem path_one (Y : Fin 5 → R) (U V : R) : path Y U V 1 = Y := by
  funext i
  fin_cases i <;> simp [path]

theorem path_zero (Y : Fin 5 → R) (U V : R) : path Y U V 0 0 = 0 := by
  simp [path]

section Trace
variable {n : Type*} [Fintype n]
local notation "Mat" => Matrix n n R

/-- Anticommutation after passing to the Jacobian quotient. -/
def oddFor (B X : Mat) : Prop := B * X = -(X * B)

def adjust (B X C : Mat) : Mat := X + (C * B - B * C)

theorem odd_adjust {B X : Mat} (C : Mat) (h : oddFor B X)
    (hB : B * B * C = C * (B * B)) : oddFor B (adjust B X C) := by
  unfold oddFor at *
  simp only [adjust, mul_add, add_mul, mul_sub, sub_mul, h, ← mul_assoc, hB]
  simp only [mul_assoc]
  abel

theorem four_commute {B A C D E : Mat} (ha : oddFor B A) (hc : oddFor B C)
    (hd : oddFor B D) (he : oddFor B E) :
    B * (A * C * D * E) = A * C * D * E * B := by
  unfold oddFor at *
  simp only [mul_assoc]
  rw [← mul_assoc B A, ha, neg_mul, mul_assoc A, ← mul_assoc B C, hc,
    neg_mul, mul_assoc C, ← mul_assoc B D, hd, neg_mul, mul_assoc D, he]
  simp

/-- A commutator in the last slot vanishes against the product of four odd matrices. -/
theorem trace_adjust_last {B A C D E : Mat} (X Y : Mat)
    (ha : oddFor B A) (hc : oddFor B C) (hd : oddFor B D) (he : oddFor B E) :
    (A * C * D * E * adjust B X Y).trace = (A * C * D * E * X).trace := by
  have H := four_commute ha hc hd he
  let W := A * C * D * E
  change (W * (X + (Y * B - B * Y))).trace = (W * X).trace
  have hcyc : (W * (Y * B)).trace = (W * (B * Y)).trace := by
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc B W, H, mul_assoc]
  rw [mul_add, mul_sub, trace_add, trace_sub, hcyc, sub_self, add_zero]

private theorem adjust_rotate {B A C D E : Mat} (X Y : Mat)
    (ha : oddFor B A) (hc : oddFor B C) (hd : oddFor B D) (he : oddFor B E) :
    (A * C * D * E * adjust B X Y).trace = (X * A * C * D * E).trace := by
  rw [trace_adjust_last X Y ha hc hd he, trace_mul_comm]
  simp only [mul_assoc]

/-- All five corrections may be made at the same time. -/
theorem trace_adjust (B : Mat) (X C : Fin 5 → Mat)
    (h : ∀ j, oddFor B (X j)) (hB : ∀ j, B * B * C j = C j * (B * B)) :
    let A := fun j => adjust B (X j) (C j)
    (A 0 * A 1 * A 2 * A 3 * A 4).trace =
      (X 0 * X 1 * X 2 * X 3 * X 4).trace := by
  have e := fun j => odd_adjust (C j) (h j) (hB j)
  dsimp only
  rw [adjust_rotate _ _ (e 0) (e 1) (e 2) (e 3),
      adjust_rotate _ _ (h 4) (e 0) (e 1) (e 2),
      adjust_rotate _ _ (h 3) (h 4) (e 0) (e 1),
      adjust_rotate _ _ (h 2) (h 3) (h 4) (e 0),
      adjust_rotate _ _ (h 1) (h 2) (h 3) (h 4)]

/-- Multiplication of block triangular matrices adds the two end traces. -/
theorem trace_upper {m : Type*} [Fintype m] (X : Fin 5 → Mat)
    (Y : Fin 5 → Matrix n m R) (Z : Fin 5 → Matrix m m R) :
    let P := fun j => Matrix.fromBlocks (X j) (Y j) 0 (Z j)
    (P 0 * P 1 * P 2 * P 3 * P 4).trace =
      (X 0 * X 1 * X 2 * X 3 * X 4).trace + (Z 0 * Z 1 * Z 2 * Z 3 * Z 4).trace := by
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

omit [Fintype n] in
/-- Product rule for an entrywise derivation. -/
theorem matrix_leibniz {m l : Type*} [Fintype m] (δ : Derivation ℤ R R)
    (A : Matrix n m R) (B : Matrix m l R) :
    (A * B).map δ = A.map δ * B + A * B.map δ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

/-- A scalar square gives anticommuting derivatives in a quotient that kills
the derivative of the scalar. -/
theorem odd_derivative [DecidableEq n] (δ : Derivation ℤ R R) (B : Mat) (f : R)
    (hsq : B * B = f • (1 : Mat)) {S : Type*} [CommRing S] (φ : R →+* S)
    (h : φ (δ f) = 0) : oddFor (B.map φ) ((B.map δ).map φ) := by
  have e : ((B * B).map δ).map φ = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [hsq, hij, h]
  rw [matrix_leibniz] at e
  have eq : (B.map δ * B).map φ + (B * B.map δ).map φ = 0 := by
    rw [← e]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, map_add]
  rw [Matrix.map_mul, Matrix.map_mul, add_comm] at eq
  exact eq_neg_of_add_eq_zero_left eq

end Trace
end DoubleOctic.CliffordMatrix
