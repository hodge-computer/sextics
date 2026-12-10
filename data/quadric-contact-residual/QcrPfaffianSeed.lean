import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.List.Sort
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
Self-contained Pfaffian algebra and exact integer certification of the tiny
quadric-contact seed. The sparse parameter formulas and inverse matrix are
explicit data; all identities are checked by ring normalization or kernel
reduction. No results from the other quadric-contact modules are used.
-/

set_option autoImplicit false

noncomputable section

namespace QcrPfaffianSeed

open scoped BigOperators
open Matrix MvPolynomial

section Algebra
variable {R : Type*} [CommRing R]

/-- The four-index Pfaffian, with the indices in the displayed order. -/
def pf4 (A : Matrix (Fin 6) (Fin 6) R) (a b c d : Fin 6) : R :=
  A a b * A c d - A a c * A b d + A a d * A b c

/-- Expansion along the first row, fixing all sign conventions. -/
def pf6 (A : Matrix (Fin 6) (Fin 6) R) : R :=
  A 0 1 * pf4 A 2 3 4 5 - A 0 2 * pf4 A 1 3 4 5 +
  A 0 3 * pf4 A 1 2 4 5 - A 0 4 * pf4 A 1 2 3 5 +
  A 0 5 * pf4 A 1 2 3 4

/-- Cleared pivot coordinates; no inverse of the pivot is needed. -/
def pivot (A : Matrix (Fin 6) (Fin 6) R) (i j : Fin 6) : R :=
  A 0 1 * A i j - A 0 i * A 1 j + A 0 j * A 1 i

/-- The pivot identity actually uses only the upper triangular entries. -/
theorem pivot_pf6_eq (A : Matrix (Fin 6) (Fin 6) R) :
    A 0 1 * pf6 A = pivot A 2 3 * pivot A 4 5 -
      pivot A 2 4 * pivot A 3 5 + pivot A 2 5 * pivot A 3 4 := by
  unfold pf6 pf4 pivot
  ring

/-- The same identity in any ordered permutation of the six coordinates. -/
theorem pivot_pf6_eq_perm (A : Matrix (Fin 6) (Fin 6) R)
    (σ : Equiv.Perm (Fin 6)) :
    A (σ 0) (σ 1) * pf6 (A.submatrix σ σ) =
      pivot (A.submatrix σ σ) 2 3 * pivot (A.submatrix σ σ) 4 5 -
      pivot (A.submatrix σ σ) 2 4 * pivot (A.submatrix σ σ) 3 5 +
      pivot (A.submatrix σ σ) 2 5 * pivot (A.submatrix σ σ) 3 4 :=
  pivot_pf6_eq (A.submatrix σ σ)

/-- Signed maximal Pfaffians of a five by five alternating matrix. -/
def pf5 (B : Matrix (Fin 5) (Fin 5) R) : Fin 5 → R :=
  ![B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3,
    -(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3),
    B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3,
    -(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2),
    B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2]

/-- Buchsbaum–Eisenbud's alternating syzygy. -/
theorem pf5_syzygy (B : Matrix (Fin 5) (Fin 5) R)
    (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j) (i : Fin 5) :
    ∑ j, B i j * pf5 B j = 0 := by
  simp only [Fin.sum_univ_succ]
  fin_cases i
  · change B 0 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) + (B 0 1 * (-(B 0 2 * B 3 4 - B 0
      3 * B 2 4 + B 0 4 * B 2 3)) + (B 0 2 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) + (B 0
      3 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) + (B 0 4 * (B 0 1 * B 2 3 - B 0 2 * B 1
      3 + B 0 3 * B 1 2) + (0))))) = 0
    rw [hd 0]
    ring
  · change B 1 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) + (B 1 1 * (-(B 0 2 * B 3 4 - B 0
      3 * B 2 4 + B 0 4 * B 2 3)) + (B 1 2 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) + (B 1
      3 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) + (B 1 4 * (B 0 1 * B 2 3 - B 0 2 * B 1
      3 + B 0 3 * B 1 2) + (0))))) = 0
    rw [hd 1, hs 0 1]
    ring
  · change B 2 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) + (B 2 1 * (-(B 0 2 * B 3 4 - B 0
      3 * B 2 4 + B 0 4 * B 2 3)) + (B 2 2 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) + (B 2
      3 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) + (B 2 4 * (B 0 1 * B 2 3 - B 0 2 * B 1
      3 + B 0 3 * B 1 2) + (0))))) = 0
    rw [hd 2, hs 0 2, hs 1 2]
    ring
  · change B 3 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) + (B 3 1 * (-(B 0 2 * B 3 4 - B 0
      3 * B 2 4 + B 0 4 * B 2 3)) + (B 3 2 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) + (B 3
      3 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) + (B 3 4 * (B 0 1 * B 2 3 - B 0 2 * B 1
      3 + B 0 3 * B 1 2) + (0))))) = 0
    rw [hd 3, hs 0 3, hs 1 3, hs 2 3]
    ring
  · change B 4 0 * (B 1 2 * B 3 4 - B 1 3 * B 2 4 + B 1 4 * B 2 3) + (B 4 1 * (-(B 0 2 * B 3 4 - B 0
      3 * B 2 4 + B 0 4 * B 2 3)) + (B 4 2 * (B 0 1 * B 3 4 - B 0 3 * B 1 4 + B 0 4 * B 1 3) + (B 4
      3 * (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) + (B 4 4 * (B 0 1 * B 2 3 - B 0 2 * B 1
      3 + B 0 3 * B 1 2) + (0))))) = 0
    rw [hd 4, hs 0 4, hs 1 4, hs 2 4, hs 3 4]
    ring

/-- Cross-product convention used by the seed. -/
def K (p : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  ![![0, p 2, -p 1], ![-p 2, 0, p 0], ![p 1, -p 0, 0]]

/-- The skew block matrix [[cK,cN],[-cNᵀ,-K]]. -/
def calM (c : R) (N : Matrix (Fin 3) (Fin 3) R) (p : Fin 3 → R) :
    Matrix (Fin 6) (Fin 6) R :=
  ![![0, c*p 2, -c*p 1, c*N 0 0, c*N 0 1, c*N 0 2],
    ![-c*p 2, 0, c*p 0, c*N 1 0, c*N 1 1, c*N 1 2],
    ![c*p 1, -c*p 0, 0, c*N 2 0, c*N 2 1, c*N 2 2],
    ![-c*N 0 0, -c*N 1 0, -c*N 2 0, 0, -p 2, p 1],
    ![-c*N 0 1, -c*N 1 1, -c*N 2 1, p 2, 0, -p 0],
    ![-c*N 0 2, -c*N 1 2, -c*N 2 2, -p 1, p 0, 0]]

theorem calM_diag (c : R) (N : Matrix (Fin 3) (Fin 3) R) (p : Fin 3 → R)
    (i : Fin 6) : calM c N p i i = 0 := by
  fin_cases i <;> rfl

theorem calM_skew (c : R) (N : Matrix (Fin 3) (Fin 3) R) (p : Fin 3 → R)
    (i j : Fin 6) : calM c N p j i = -calM c N p i j := by
  fin_cases i <;> fin_cases j
  · change (0) = -(0)
    ring
  · change (-c*p 2) = -(c*p 2)
    ring
  · change (c*p 1) = -(-c*p 1)
    ring
  · change (-c*N 0 0) = -(c*N 0 0)
    ring
  · change (-c*N 0 1) = -(c*N 0 1)
    ring
  · change (-c*N 0 2) = -(c*N 0 2)
    ring
  · change (c*p 2) = -(-c*p 2)
    ring
  · change (0) = -(0)
    ring
  · change (-c*p 0) = -(c*p 0)
    ring
  · change (-c*N 1 0) = -(c*N 1 0)
    ring
  · change (-c*N 1 1) = -(c*N 1 1)
    ring
  · change (-c*N 1 2) = -(c*N 1 2)
    ring
  · change (-c*p 1) = -(c*p 1)
    ring
  · change (c*p 0) = -(-c*p 0)
    ring
  · change (0) = -(0)
    ring
  · change (-c*N 2 0) = -(c*N 2 0)
    ring
  · change (-c*N 2 1) = -(c*N 2 1)
    ring
  · change (-c*N 2 2) = -(c*N 2 2)
    ring
  · change (c*N 0 0) = -(-c*N 0 0)
    ring
  · change (c*N 1 0) = -(-c*N 1 0)
    ring
  · change (c*N 2 0) = -(-c*N 2 0)
    ring
  · change (0) = -(0)
    ring
  · change (p 2) = -(-p 2)
    ring
  · change (-p 1) = -(p 1)
    ring
  · change (c*N 0 1) = -(-c*N 0 1)
    ring
  · change (c*N 1 1) = -(-c*N 1 1)
    ring
  · change (c*N 2 1) = -(-c*N 2 1)
    ring
  · change (-p 2) = -(p 2)
    ring
  · change (0) = -(0)
    ring
  · change (p 0) = -(-p 0)
    ring
  · change (c*N 0 2) = -(-c*N 0 2)
    ring
  · change (c*N 1 2) = -(-c*N 1 2)
    ring
  · change (c*N 2 2) = -(-c*N 2 2)
    ring
  · change (p 1) = -(-p 1)
    ring
  · change (-p 0) = -(p 0)
    ring
  · change (0) = -(0)
    ring

/-- Universal Pfaffian sextic identity over an arbitrary commutative ring. -/
theorem pf6_calM_eq (c : R) (N : Matrix (Fin 3) (Fin 3) R) (p : Fin 3 → R) :
    pf6 (calM c N p) = -c ^ 2 * (c * N.det + ∑ i, ∑ j, p i * N i j * p j) := by
  simp [pf6, pf4, calM, Matrix.det_fin_three, Fin.sum_univ_succ]
  ring

/-- Determinant of a symmetric matrix plus a cross-product matrix. -/
theorem det_sym_add_skew (S : Matrix (Fin 3) (Fin 3) R)
    (hs : ∀ i j, S j i = S i j) (a : Fin 3 → R) :
    (S + K a).det = S.det + ∑ i, ∑ j, a i * S i j * a j := by
  simp only [Matrix.det_fin_three, Matrix.add_apply]
  simp [K, Fin.sum_univ_succ]
  simp only [hs 0 1, hs 0 2, hs 1 2]
  ring

/-- Unipotent change of basis whose first five columns are C and last column is e₅. -/
def blockT (r : Fin 5 → R) : Matrix (Fin 6) (Fin 6) R :=
  ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![r 0, r 1, r 2, r 3, r 4, 1]]

theorem blockT_det (r : Fin 5 → R) : (blockT r).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [blockT, Fin.prod_univ_succ]
  · intro i j hij
    have hij' : i < j := hij
    fin_cases i <;> fin_cases j <;> simp_all [blockT]

/-- Pfaffian invariance under the specific unipotent change of basis. -/
theorem pf6_blockT (M : Matrix (Fin 6) (Fin 6) R) (r : Fin 5 → R)
    (hd : ∀ i, M i i = 0) (hs : ∀ i j, M j i = -M i j) :
    pf6 ((blockT r).transpose * M * blockT r) = pf6 M := by
  simp only [pf6, pf4]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp [blockT, Fin.sum_univ_succ, hd, hs 0 5, hs 1 5, hs 2 5, hs 3 5, hs 4 5]
  ring

/-- Explicit entries in the five-dimensional block after the shear. -/
theorem blockT_entry (M : Matrix (Fin 6) (Fin 6) R) (r : Fin 5 → R)
    (hd : M 5 5 = 0) (i j : Fin 5) :
    ((blockT r).transpose * M * blockT r) (Fin.castSucc i) (Fin.castSucc j) =
      M (Fin.castSucc i) (Fin.castSucc j) + r j * M (Fin.castSucc i) 5 +
        r i * M 5 (Fin.castSucc j) := by
  have dot (f : Fin 6 → R) (j : Fin 5) :
      (∑ k, f k * blockT r k (Fin.castSucc j)) = f (Fin.castSucc j) + f 5 * r j := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    fin_cases j
    · change f 0 * 1 + (f 1 * 0 + (f 2 * 0 + (f 3 * 0 + (f 4 * 0 + (f 5 * r 0))))) = f 0 + f 5 * r 0
      ring
    · change f 0 * 0 + (f 1 * 1 + (f 2 * 0 + (f 3 * 0 + (f 4 * 0 + (f 5 * r 1))))) = f 1 + f 5 * r 1
      ring
    · change f 0 * 0 + (f 1 * 0 + (f 2 * 1 + (f 3 * 0 + (f 4 * 0 + (f 5 * r 2))))) = f 2 + f 5 * r 2
      ring
    · change f 0 * 0 + (f 1 * 0 + (f 2 * 0 + (f 3 * 1 + (f 4 * 0 + (f 5 * r 3))))) = f 3 + f 5 * r 3
      ring
    · change f 0 * 0 + (f 1 * 0 + (f 2 * 0 + (f 3 * 0 + (f 4 * 1 + (f 5 * r 4))))) = f 4 + f 5 * r 4
      ring
  have dotT (f : Fin 6 → R) (i : Fin 5) :
      (∑ k, blockT r k (Fin.castSucc i) * f k) = f (Fin.castSucc i) + r i * f 5 := by
    simpa only [mul_comm] using dot f i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dot, dotT, hd, mul_zero, add_zero]
  ring

theorem pf6_blockT_det (M : Matrix (Fin 6) (Fin 6) R) (r : Fin 5 → R)
    (hd : ∀ i, M i i = 0) (hs : ∀ i j, M j i = -M i j) :
    pf6 ((blockT r).transpose * M * blockT r) = (blockT r).det * pf6 M := by
  rw [blockT_det, one_mul, pf6_blockT M r hd hs]

end Algebra

section PolynomialMap
variable {R : Type*} [CommRing R]

/-- The variable order is X₀,X₁,X₂,Y₀,Y₁,Y₂. -/
def z0 : MvPolynomial (Fin 6) R := X 0 ^ 2 + X 3 ^ 2
def z1 : MvPolynomial (Fin 6) R := X 1 ^ 2 + X 4 ^ 2
def z2 : MvPolynomial (Fin 6) R := X 2 ^ 2
def z3 : MvPolynomial (Fin 6) R := X 5 ^ 2
def p0 : MvPolynomial (Fin 6) R := X 0 * X 3
def p1 : MvPolynomial (Fin 6) R := X 1 * X 4
def p2 : MvPolynomial (Fin 6) R := X 2 * X 5
def d0 : MvPolynomial (Fin 6) R := X 0 ^ 2 - X 3 ^ 2
def d1 : MvPolynomial (Fin 6) R := X 1 ^ 2 - X 4 ^ 2

def z : Fin 4 → MvPolynomial (Fin 6) R := ![z0, z1, z2, z3]
def p : Fin 3 → MvPolynomial (Fin 6) R := ![p0, p1, p2]

def polyN (N : Fin 4 → Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 6) R) :=
  fun i j ↦ ∑ k, C (N k i j) * z k

def polyR (r : Fin 4 → R) : MvPolynomial (Fin 6) R := ∑ k, C (r k) * z k

def FpMap (c : R) (N : Fin 4 → Matrix (Fin 3) (Fin 3) R) :
    MvPolynomial (Fin 6) R :=
  C c * (polyN N).det + ∑ i, ∑ j, p i * polyN N i j * p j

def qMap (s : R) : MvPolynomial (Fin 6) R := d0 + C s * d1
def qmMap (s : R) : MvPolynomial (Fin 6) R := d0 - C s * d1

def phiMap (c : R) (N : Fin 4 → Matrix (Fin 3) (Fin 3) R)
    (r : Fin 4 → R) (s : R) : MvPolynomial (Fin 6) R :=
  FpMap c N + (d0 ^ 2 - C s ^ 2 * d1 ^ 2) * polyR r

theorem phiMap_contact (c : R) (N : Fin 4 → Matrix (Fin 3) (Fin 3) R)
    (r : Fin 4 → R) (s : R) :
    phiMap c N r s = FpMap c N + qMap s * qmMap s * polyR r := by
  unfold phiMap qMap qmMap
  ring

/-- Parameters: c; the nine entries of N, each with four z coefficients; R; s. -/
def paramN (t : Fin 42 → R) : Fin 4 → Matrix (Fin 3) (Fin 3) R :=
  fun k i j ↦ t ⟨1 + 4 * (3 * i.val + j.val) + k.val, by omega⟩

def paramR (t : Fin 42 → R) : Fin 4 → R :=
  fun k ↦ t ⟨37 + k.val, by omega⟩

end PolynomialMap

/-- Sparse integer formulas for the forty coordinates. Each list records a coefficient
and the parameter indices in its monomial, with repetitions for powers. -/
def phiRows : Fin 40 → List (ℤ × List (Fin 42)) :=
  ![[(1, [0, 1, 17, 33]), (-1, [0, 1, 21, 29]), (-1, [0, 5, 13, 33]), (1, [0, 5, 21, 25]), (1, [0,
      9, 13, 29]), (-1, [0, 9, 17, 25]), (1, [37])],
    [(1, [0, 1, 17, 34]), (1, [0, 1, 18, 33]), (-1, [0, 1, 21, 30]), (-1, [0, 1, 22, 29]), (1, [0,
        2, 17, 33]), (-1, [0, 2, 21, 29]), (-1, [0, 5, 13, 34]), (-1, [0, 5, 14, 33]), (1, [0, 5,
        21, 26]), (1, [0, 5, 22, 25]), (-1, [0, 6, 13, 33]), (1, [0, 6, 21, 25]), (1, [0, 9, 13,
        30]), (1, [0, 9, 14, 29]), (-1, [0, 9, 17, 26]), (-1, [0, 9, 18, 25]), (1, [0, 10, 13, 29]),
        (-1, [0, 10, 17, 25]), (1, [38])],
    [(1, [0, 1, 17, 35]), (1, [0, 1, 19, 33]), (-1, [0, 1, 21, 31]), (-1, [0, 1, 23, 29]), (1, [0,
        3, 17, 33]), (-1, [0, 3, 21, 29]), (-1, [0, 5, 13, 35]), (-1, [0, 5, 15, 33]), (1, [0, 5,
        21, 27]), (1, [0, 5, 23, 25]), (-1, [0, 7, 13, 33]), (1, [0, 7, 21, 25]), (1, [0, 9, 13,
        31]), (1, [0, 9, 15, 29]), (-1, [0, 9, 17, 27]), (-1, [0, 9, 19, 25]), (1, [0, 11, 13, 29]),
        (-1, [0, 11, 17, 25]), (1, [39])],
    [(1, [0, 1, 17, 36]), (1, [0, 1, 20, 33]), (-1, [0, 1, 21, 32]), (-1, [0, 1, 24, 29]), (1, [0,
        4, 17, 33]), (-1, [0, 4, 21, 29]), (-1, [0, 5, 13, 36]), (-1, [0, 5, 16, 33]), (1, [0, 5,
        21, 28]), (1, [0, 5, 24, 25]), (-1, [0, 8, 13, 33]), (1, [0, 8, 21, 25]), (1, [0, 9, 13,
        32]), (1, [0, 9, 16, 29]), (-1, [0, 9, 17, 28]), (-1, [0, 9, 20, 25]), (1, [0, 12, 13, 29]),
        (-1, [0, 12, 17, 25]), (1, [40])],
    [(1, [0, 1, 18, 34]), (-1, [0, 1, 22, 30]), (1, [0, 2, 17, 34]), (1, [0, 2, 18, 33]), (-1, [0,
        2, 21, 30]), (-1, [0, 2, 22, 29]), (-1, [0, 5, 14, 34]), (1, [0, 5, 22, 26]), (-1, [0, 6,
        13, 34]), (-1, [0, 6, 14, 33]), (1, [0, 6, 21, 26]), (1, [0, 6, 22, 25]), (1, [0, 9, 14,
        30]), (-1, [0, 9, 18, 26]), (1, [0, 10, 13, 30]), (1, [0, 10, 14, 29]), (-1, [0, 10, 17,
        26]), (-1, [0, 10, 18, 25]), (-1, [37, 41, 41])],
    [(1, [0, 1, 18, 35]), (1, [0, 1, 19, 34]), (-1, [0, 1, 22, 31]), (-1, [0, 1, 23, 30]), (1, [0,
        2, 17, 35]), (1, [0, 2, 19, 33]), (-1, [0, 2, 21, 31]), (-1, [0, 2, 23, 29]), (1, [0, 3, 17,
        34]), (1, [0, 3, 18, 33]), (-1, [0, 3, 21, 30]), (-1, [0, 3, 22, 29]), (-1, [0, 5, 14, 35]),
        (-1, [0, 5, 15, 34]), (1, [0, 5, 22, 27]), (1, [0, 5, 23, 26]), (-1, [0, 6, 13, 35]), (-1,
        [0, 6, 15, 33]), (1, [0, 6, 21, 27]), (1, [0, 6, 23, 25]), (-1, [0, 7, 13, 34]), (-1, [0, 7,
        14, 33]), (1, [0, 7, 21, 26]), (1, [0, 7, 22, 25]), (1, [0, 9, 14, 31]), (1, [0, 9, 15,
        30]), (-1, [0, 9, 18, 27]), (-1, [0, 9, 19, 26]), (1, [0, 10, 13, 31]), (1, [0, 10, 15,
        29]), (-1, [0, 10, 17, 27]), (-1, [0, 10, 19, 25]), (1, [0, 11, 13, 30]), (1, [0, 11, 14,
        29]), (-1, [0, 11, 17, 26]), (-1, [0, 11, 18, 25])],
    [(1, [0, 1, 18, 36]), (1, [0, 1, 20, 34]), (-1, [0, 1, 22, 32]), (-1, [0, 1, 24, 30]), (1, [0,
        2, 17, 36]), (1, [0, 2, 20, 33]), (-1, [0, 2, 21, 32]), (-1, [0, 2, 24, 29]), (1, [0, 4, 17,
        34]), (1, [0, 4, 18, 33]), (-1, [0, 4, 21, 30]), (-1, [0, 4, 22, 29]), (-1, [0, 5, 14, 36]),
        (-1, [0, 5, 16, 34]), (1, [0, 5, 22, 28]), (1, [0, 5, 24, 26]), (-1, [0, 6, 13, 36]), (-1,
        [0, 6, 16, 33]), (1, [0, 6, 21, 28]), (1, [0, 6, 24, 25]), (-1, [0, 8, 13, 34]), (-1, [0, 8,
        14, 33]), (1, [0, 8, 21, 26]), (1, [0, 8, 22, 25]), (1, [0, 9, 14, 32]), (1, [0, 9, 16,
        30]), (-1, [0, 9, 18, 28]), (-1, [0, 9, 20, 26]), (1, [0, 10, 13, 32]), (1, [0, 10, 16,
        29]), (-1, [0, 10, 17, 28]), (-1, [0, 10, 20, 25]), (1, [0, 12, 13, 30]), (1, [0, 12, 14,
        29]), (-1, [0, 12, 17, 26]), (-1, [0, 12, 18, 25])],
    [(1, [0, 1, 19, 35]), (-1, [0, 1, 23, 31]), (1, [0, 3, 17, 35]), (1, [0, 3, 19, 33]), (-1, [0,
        3, 21, 31]), (-1, [0, 3, 23, 29]), (-1, [0, 5, 15, 35]), (1, [0, 5, 23, 27]), (-1, [0, 7,
        13, 35]), (-1, [0, 7, 15, 33]), (1, [0, 7, 21, 27]), (1, [0, 7, 23, 25]), (1, [0, 9, 15,
        31]), (-1, [0, 9, 19, 27]), (1, [0, 11, 13, 31]), (1, [0, 11, 15, 29]), (-1, [0, 11, 17,
        27]), (-1, [0, 11, 19, 25])],
    [(1, [0, 1, 19, 36]), (1, [0, 1, 20, 35]), (-1, [0, 1, 23, 32]), (-1, [0, 1, 24, 31]), (1, [0,
        3, 17, 36]), (1, [0, 3, 20, 33]), (-1, [0, 3, 21, 32]), (-1, [0, 3, 24, 29]), (1, [0, 4, 17,
        35]), (1, [0, 4, 19, 33]), (-1, [0, 4, 21, 31]), (-1, [0, 4, 23, 29]), (-1, [0, 5, 15, 36]),
        (-1, [0, 5, 16, 35]), (1, [0, 5, 23, 28]), (1, [0, 5, 24, 27]), (-1, [0, 7, 13, 36]), (-1,
        [0, 7, 16, 33]), (1, [0, 7, 21, 28]), (1, [0, 7, 24, 25]), (-1, [0, 8, 13, 35]), (-1, [0, 8,
        15, 33]), (1, [0, 8, 21, 27]), (1, [0, 8, 23, 25]), (1, [0, 9, 15, 32]), (1, [0, 9, 16,
        31]), (-1, [0, 9, 19, 28]), (-1, [0, 9, 20, 27]), (1, [0, 11, 13, 32]), (1, [0, 11, 16,
        29]), (-1, [0, 11, 17, 28]), (-1, [0, 11, 20, 25]), (1, [0, 12, 13, 31]), (1, [0, 12, 15,
        29]), (-1, [0, 12, 17, 27]), (-1, [0, 12, 19, 25]), (1, [33])],
    [(1, [0, 1, 20, 36]), (-1, [0, 1, 24, 32]), (1, [0, 4, 17, 36]), (1, [0, 4, 20, 33]), (-1, [0,
        4, 21, 32]), (-1, [0, 4, 24, 29]), (-1, [0, 5, 16, 36]), (1, [0, 5, 24, 28]), (-1, [0, 8,
        13, 36]), (-1, [0, 8, 16, 33]), (1, [0, 8, 21, 28]), (1, [0, 8, 24, 25]), (1, [0, 9, 16,
        32]), (-1, [0, 9, 20, 28]), (1, [0, 12, 13, 32]), (1, [0, 12, 16, 29]), (-1, [0, 12, 17,
        28]), (-1, [0, 12, 20, 25])],
    [(1, [0, 2, 18, 34]), (-1, [0, 2, 22, 30]), (-1, [0, 6, 14, 34]), (1, [0, 6, 22, 26]), (1, [0,
        10, 14, 30]), (-1, [0, 10, 18, 26]), (-1, [38, 41, 41])],
    [(1, [0, 2, 18, 35]), (1, [0, 2, 19, 34]), (-1, [0, 2, 22, 31]), (-1, [0, 2, 23, 30]), (1, [0,
        3, 18, 34]), (-1, [0, 3, 22, 30]), (-1, [0, 6, 14, 35]), (-1, [0, 6, 15, 34]), (1, [0, 6,
        22, 27]), (1, [0, 6, 23, 26]), (-1, [0, 7, 14, 34]), (1, [0, 7, 22, 26]), (1, [0, 10, 14,
        31]), (1, [0, 10, 15, 30]), (-1, [0, 10, 18, 27]), (-1, [0, 10, 19, 26]), (1, [0, 11, 14,
        30]), (-1, [0, 11, 18, 26]), (-1, [39, 41, 41])],
    [(1, [0, 2, 18, 36]), (1, [0, 2, 20, 34]), (-1, [0, 2, 22, 32]), (-1, [0, 2, 24, 30]), (1, [0,
        4, 18, 34]), (-1, [0, 4, 22, 30]), (-1, [0, 6, 14, 36]), (-1, [0, 6, 16, 34]), (1, [0, 6,
        22, 28]), (1, [0, 6, 24, 26]), (-1, [0, 8, 14, 34]), (1, [0, 8, 22, 26]), (1, [0, 10, 14,
        32]), (1, [0, 10, 16, 30]), (-1, [0, 10, 18, 28]), (-1, [0, 10, 20, 26]), (1, [0, 12, 14,
        30]), (-1, [0, 12, 18, 26]), (-1, [40, 41, 41])],
    [(1, [0, 2, 19, 35]), (-1, [0, 2, 23, 31]), (1, [0, 3, 18, 35]), (1, [0, 3, 19, 34]), (-1, [0,
        3, 22, 31]), (-1, [0, 3, 23, 30]), (-1, [0, 6, 15, 35]), (1, [0, 6, 23, 27]), (-1, [0, 7,
        14, 35]), (-1, [0, 7, 15, 34]), (1, [0, 7, 22, 27]), (1, [0, 7, 23, 26]), (1, [0, 10, 15,
        31]), (-1, [0, 10, 19, 27]), (1, [0, 11, 14, 31]), (1, [0, 11, 15, 30]), (-1, [0, 11, 18,
        27]), (-1, [0, 11, 19, 26])],
    [(1, [0, 2, 19, 36]), (1, [0, 2, 20, 35]), (-1, [0, 2, 23, 32]), (-1, [0, 2, 24, 31]), (1, [0,
        3, 18, 36]), (1, [0, 3, 20, 34]), (-1, [0, 3, 22, 32]), (-1, [0, 3, 24, 30]), (1, [0, 4, 18,
        35]), (1, [0, 4, 19, 34]), (-1, [0, 4, 22, 31]), (-1, [0, 4, 23, 30]), (-1, [0, 6, 15, 36]),
        (-1, [0, 6, 16, 35]), (1, [0, 6, 23, 28]), (1, [0, 6, 24, 27]), (-1, [0, 7, 14, 36]), (-1,
        [0, 7, 16, 34]), (1, [0, 7, 22, 28]), (1, [0, 7, 24, 26]), (-1, [0, 8, 14, 35]), (-1, [0, 8,
        15, 34]), (1, [0, 8, 22, 27]), (1, [0, 8, 23, 26]), (1, [0, 10, 15, 32]), (1, [0, 10, 16,
        31]), (-1, [0, 10, 19, 28]), (-1, [0, 10, 20, 27]), (1, [0, 11, 14, 32]), (1, [0, 11, 16,
        30]), (-1, [0, 11, 18, 28]), (-1, [0, 11, 20, 26]), (1, [0, 12, 14, 31]), (1, [0, 12, 15,
        30]), (-1, [0, 12, 18, 27]), (-1, [0, 12, 19, 26]), (1, [34])],
    [(1, [0, 2, 20, 36]), (-1, [0, 2, 24, 32]), (1, [0, 4, 18, 36]), (1, [0, 4, 20, 34]), (-1, [0,
        4, 22, 32]), (-1, [0, 4, 24, 30]), (-1, [0, 6, 16, 36]), (1, [0, 6, 24, 28]), (-1, [0, 8,
        14, 36]), (-1, [0, 8, 16, 34]), (1, [0, 8, 22, 28]), (1, [0, 8, 24, 26]), (1, [0, 10, 16,
        32]), (-1, [0, 10, 20, 28]), (1, [0, 12, 14, 32]), (1, [0, 12, 16, 30]), (-1, [0, 12, 18,
        28]), (-1, [0, 12, 20, 26])],
    [(1, [0, 3, 19, 35]), (-1, [0, 3, 23, 31]), (-1, [0, 7, 15, 35]), (1, [0, 7, 23, 27]), (1, [0,
        11, 15, 31]), (-1, [0, 11, 19, 27])],
    [(1, [0, 3, 19, 36]), (1, [0, 3, 20, 35]), (-1, [0, 3, 23, 32]), (-1, [0, 3, 24, 31]), (1, [0,
        4, 19, 35]), (-1, [0, 4, 23, 31]), (-1, [0, 7, 15, 36]), (-1, [0, 7, 16, 35]), (1, [0, 7,
        23, 28]), (1, [0, 7, 24, 27]), (-1, [0, 8, 15, 35]), (1, [0, 8, 23, 27]), (1, [0, 11, 15,
        32]), (1, [0, 11, 16, 31]), (-1, [0, 11, 19, 28]), (-1, [0, 11, 20, 27]), (1, [0, 12, 15,
        31]), (-1, [0, 12, 19, 27]), (1, [35])],
    [(1, [0, 3, 20, 36]), (-1, [0, 3, 24, 32]), (1, [0, 4, 19, 36]), (1, [0, 4, 20, 35]), (-1, [0,
        4, 23, 32]), (-1, [0, 4, 24, 31]), (-1, [0, 7, 16, 36]), (1, [0, 7, 24, 28]), (-1, [0, 8,
        15, 36]), (-1, [0, 8, 16, 35]), (1, [0, 8, 23, 28]), (1, [0, 8, 24, 27]), (1, [0, 11, 16,
        32]), (-1, [0, 11, 20, 28]), (1, [0, 12, 15, 32]), (1, [0, 12, 16, 31]), (-1, [0, 12, 19,
        28]), (-1, [0, 12, 20, 27]), (1, [36])],
    [(1, [0, 4, 20, 36]), (-1, [0, 4, 24, 32]), (-1, [0, 8, 16, 36]), (1, [0, 8, 24, 28]), (1, [0,
        12, 16, 32]), (-1, [0, 12, 20, 28])],
    [(1, [1]), (-4, [37])],
    [(1, [2]), (-4, [38])],
    [(1, [3]), (-4, [39])],
    [(1, [4]), (-4, [40])],
    [(1, [17]), (4, [37, 41, 41])],
    [(1, [18]), (4, [38, 41, 41])],
    [(1, [19]), (4, [39, 41, 41])],
    [(1, [20]), (4, [40, 41, 41])],
    [(1, [5]), (1, [13])],
    [(1, [6]), (1, [14])],
    [(1, [7]), (1, [15])],
    [(1, [8]), (1, [16])],
    [(1, [9]), (1, [25])],
    [(1, [10]), (1, [26])],
    [(1, [11]), (1, [27])],
    [(1, [12]), (1, [28])],
    [(1, [21]), (1, [29])],
    [(1, [22]), (1, [30])],
    [(1, [23]), (1, [31])],
    [(1, [24]), (1, [32])]]

/-! The coordinate identity is certified by a proved signed-monomial normalizer. -/

namespace KernelSort
variable {α : Type*}
private noncomputable def merge (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
      if le x y then x :: merge le n xs (y::ys) else y :: merge le n (x::xs) ys

private theorem merge_perm (le : α → α → Bool) (n : ℕ) (xs ys : List α) :
    (merge le n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => simp [merge]
  | succ n ih =>
    cases xs with
    | nil => simp [merge]
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        simp only [merge]
        split
        · exact (ih xs (y::ys)).cons x
        · exact ((ih (x::xs) ys).cons y).trans List.perm_middle.symm

private noncomputable def sort (le : α → α → Bool) : ℕ → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, x::y::xs =>
      let all := x::y::xs
      let mid := all.length / 2
      merge le all.length (sort le n (all.take mid)) (sort le n (all.drop mid))

private theorem sort_perm (le : α → α → Bool) (n : ℕ) (xs : List α) : (sort le n xs).Perm xs := by
  induction n generalizing xs with
  | zero => simp [sort]
  | succ n ih =>
    cases xs with
    | nil => simp [sort]
    | cons x xs =>
      cases xs with
      | nil => simp [sort]
      | cons y xs =>
        simp only [sort]
        refine (merge_perm _ _ _ _).trans ?_
        simpa only [List.take_append_drop] using
          (ih ((x::y::xs).take ((x::y::xs).length / 2))).append
            (ih ((x::y::xs).drop ((x::y::xs).length / 2)))

end KernelSort

namespace SparseCheck
private inductive Expr where
  | zero | one | lit (z : ℤ) | nat (n : ℕ) | sub (a b : Expr) | var (i : ℕ) | add (a b : Expr) | neg (a : Expr) | mul (a b : Expr) | pow (a : Expr) (n : ℕ)
private noncomputable def eval {R : Type*} [CommRing R] (v : ℕ → R) : Expr → R
  | .zero => 0 | .one => 1 | .lit z => (z : R) | .nat n => (n : R) | .sub a b => eval v a - eval v b | .var i => v i
  | .add a b => eval v a + eval v b
  | .neg a => -eval v a
  | .mul a b => eval v a * eval v b
  | .pow a n => eval v a ^ n
private noncomputable def mon {R : Type*} [CommRing R] (v : ℕ → R) (m : List ℕ) : R := (m.map v).prod
private noncomputable def poly {R : Type*} [CommRing R] (v : ℕ → R) (p : List (List ℕ)) : R := (p.map (mon v)).sum
private noncomputable def times (p q : List (List ℕ)) := p.flatMap fun a => q.map (a ++ ·)
private noncomputable def power (p : List (List ℕ) × List (List ℕ)) : ℕ → List (List ℕ) × List (List ℕ)
  | 0 => ([[]], [])
  | n+1 => let q := power p n
           (times q.1 p.1 ++ times q.2 p.2, times q.1 p.2 ++ times q.2 p.1)
private noncomputable def norm : Expr → List (List ℕ) × List (List ℕ)
  | .zero => ([], []) | .one => ([[]], []) | .var i => ([[i]], [])
  | .nat n => (List.replicate n [], [])
  | .sub a b => let p := norm a; let q := norm b; (p.1 ++ q.2, p.2 ++ q.1)
  | .lit (.ofNat n) => (List.replicate n [], [])
  | .lit (.negSucc n) => ([], List.replicate (n+1) [])
  | .add a b => let p := norm a; let q := norm b; (p.1 ++ q.1, p.2 ++ q.2)
  | .neg a => let p := norm a; (p.2, p.1)
  | .pow a n => power (norm a) n
  | .mul a b => let p := norm a; let q := norm b
                (times p.1 q.1 ++ times p.2 q.2, times p.1 q.2 ++ times p.2 q.1)
variable {R : Type*} [CommRing R] (v : ℕ → R)
private theorem poly_append (p q : List (List ℕ)) : poly v (p ++ q) = poly v p + poly v q := by
  simp [poly, List.map_append, List.sum_append]
private theorem mon_append (a b : List ℕ) : mon v (a ++ b) = mon v a * mon v b := by
  simp [mon, List.map_append, List.prod_append]
private theorem poly_row (a : List ℕ) (q : List (List ℕ)) :
    poly v (q.map (a ++ ·)) = mon v a * poly v q := by
  induction q with
  | nil => simp [poly]
  | cons b q ih =>
    change mon v (a ++ b) + poly v (q.map (a ++ ·)) = mon v a * (mon v b + poly v q)
    rw [mon_append, ih, mul_add]
private theorem poly_times (p q : List (List ℕ)) : poly v (times p q) = poly v p * poly v q := by
  induction p with
  | nil => simp [times, poly]
  | cons a p ih =>
    change poly v ((q.map (a ++ ·)) ++ times p q) = (mon v a + poly v p) * poly v q
    rw [poly_append, poly_row, ih, add_mul]
private theorem power_sound (p : List (List ℕ) × List (List ℕ)) (n : ℕ) :
    poly v (power p n).1 - poly v (power p n).2 = (poly v p.1 - poly v p.2) ^ n := by
  induction n with
  | zero => simp [power, poly, mon]
  | succ n ih =>
    simp only [power, poly_append, poly_times, pow_succ]
    rw [← ih]
    ring
private theorem norm_sound (e : Expr) : eval v e = poly v (norm e).1 - poly v (norm e).2 := by
  induction e with
  | zero => simp [eval, norm, poly]
  | one => simp [eval, norm, poly, mon]
  | nat n => simp [eval, norm, poly, mon, List.sum_replicate, nsmul_eq_mul]
  | sub a b ha hb => simp only [eval, norm, poly_append, ha, hb]; ring
  | lit z => cases z <;> simp [eval, norm, poly, mon, List.sum_replicate, nsmul_eq_mul]
  | var i => simp [eval, norm, poly, mon]
  | add a b ha hb => simp only [eval, norm, poly_append, ha, hb]; ring
  | neg a ha => simp only [eval, norm, ha]; ring
  | pow a n ha => simpa only [eval, norm, ha] using (power_sound v (norm a) n).symm
  | mul a b ha hb => simp only [eval, norm, poly_append, poly_times, ha, hb]; ring
private noncomputable def monKey (m : List ℕ) : ℕ := m.foldl (fun k i => 50*k+i+1) 1
private noncomputable def canon (p : List (List ℕ)) : List (List ℕ) :=
  (KernelSort.sort (fun a b : ℕ × List ℕ => a.1 ≤ b.1) 10
    (p.map fun m => let ms := m.insertionSort (· ≤ ·); (monKey ms, ms))).map Prod.snd
private theorem canon_sound (p : List (List ℕ)) : poly v (canon p) = poly v p := by
  unfold canon poly
  simp only [List.map_map]
  rw [((KernelSort.sort_perm _ 10 _).map (mon v ∘ Prod.snd)).sum_eq]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro m hm
  exact ((List.perm_insertionSort _ m).map v).prod_eq
private theorem sound (e : Expr) (h : canon (norm e).1 = canon (norm e).2) : eval v e = 0 := by
  rw [norm_sound, ← canon_sound v (norm e).1, ← canon_sound v (norm e).2, h, sub_self]
end SparseCheck

section Coordinates
variable {R : Type*} [CommRing R]

def evalParamTerm (t : Fin 42 → R) (a : ℤ × List (Fin 42)) : R :=
  (a.1 : R) * (a.2.map t).prod

/-- Exact forty coordinates: lexicographic pure z triples, then
p₀²z, p₁²z, p₀p₁z, p₀p₂z, p₁p₂z, in increasing z index. -/
def phiCoords (t : Fin 42 → R) (i : Fin 40) : R :=
  ((phiRows i).map (evalParamTerm t)).sum

/-- Product-rule derivative of a parameter monomial. -/
def derivParamProd (t : Fin 42 → R) (j : Fin 42) : List (Fin 42) → R
  | [] => 0
  | i :: is => (if i = j then (is.map t).prod else 0) + t i * derivParamProd t j is

/-- The analytical Jacobian, including multiplicities of repeated parameter factors. -/
def dPhi (t : Fin 42 → R) : Matrix (Fin 40) (Fin 42) R :=
  fun i j ↦ ((phiRows i).map (fun a ↦ (a.1 : R) * derivParamProd t j a.2)).sum

private theorem eval_pderiv_paramProd (t : Fin 42 → R) (j : Fin 42)
    (is : List (Fin 42)) :
    eval t (pderiv j ((is.map (X : Fin 42 → MvPolynomial (Fin 42) R)).prod)) =
      derivParamProd t j is := by
  induction is with
  | nil => simp [derivParamProd]
  | cons i is ih =>
    simp only [List.map_cons, List.prod_cons, pderiv_mul, map_add, map_mul,
      eval_X, ih]
    by_cases h : i = j
    · simp [derivParamProd, h, map_list_prod, List.map_map, Function.comp_def]
    · simp [derivParamProd, h]

/-- The product-rule matrix is precisely the formal Jacobian of the coordinate map. -/
theorem dPhi_eq_eval_pderiv (t : Fin 42 → R) (i : Fin 40) (j : Fin 42) :
    dPhi t i j =
      eval t (pderiv j (phiCoords (R := MvPolynomial (Fin 42) R) X i)) := by
  have h (as : List (ℤ × List (Fin 42))) :
      (as.map (fun a ↦ (a.1 : R) * derivParamProd t j a.2)).sum =
        eval t (pderiv j ((as.map (evalParamTerm (R := MvPolynomial (Fin 42) R) X)).sum)) := by
    induction as with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, map_add, ← ih]
      congr 1
      have hc : (a.1 : MvPolynomial (Fin 42) R) = C (a.1 : R) := by simp
      simp only [evalParamTerm, hc, pderiv_C_mul, map_mul, eval_C,
        eval_pderiv_paramProd]
  exact h (phiRows i)

private theorem map_derivParamProd {S : Type*} [CommRing S] (f : R →+* S)
    (t : Fin 42 → R) (j : Fin 42) (is : List (Fin 42)) :
    f (derivParamProd t j is) = derivParamProd (fun k ↦ f (t k)) j is := by
  induction is with
  | nil => simp [derivParamProd]
  | cons i is ih =>
    simp only [derivParamProd, map_add, map_mul, ih]
    congr 1
    split_ifs <;> simp [map_list_prod, List.map_map, Function.comp_def]

/-- The analytical Jacobian commutes with every change of coefficient ring. -/
theorem map_dPhi {S : Type*} [CommRing S] (f : R →+* S) (t : Fin 42 → R) :
    (dPhi t).map f = dPhi (fun k ↦ f (t k)) := by
  funext i j
  simp only [Matrix.map_apply, dPhi]
  generalize phiRows i = as
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_mul, map_intCast,
      map_derivParamProd, ih]

/-- Scalar version of the forty sextic coordinates in seven quadratic generators. -/
def basis40Scalar (zs : Fin 4 → R) (ps : Fin 3 → R) : Fin 40 → R :=
  ![(zs 0 ^ 3),
    (zs 1 * (zs 0 ^ 2)),
    (zs 2 * (zs 0 ^ 2)),
    (zs 3 * (zs 0 ^ 2)),
    (zs 0 * (zs 1 ^ 2)),
    (zs 0 * zs 1 * zs 2),
    (zs 0 * zs 1 * zs 3),
    (zs 0 * (zs 2 ^ 2)),
    (zs 0 * zs 2 * zs 3),
    (zs 0 * (zs 3 ^ 2)),
    (zs 1 ^ 3),
    (zs 2 * (zs 1 ^ 2)),
    (zs 3 * (zs 1 ^ 2)),
    (zs 1 * (zs 2 ^ 2)),
    (zs 1 * zs 2 * zs 3),
    (zs 1 * (zs 3 ^ 2)),
    (zs 2 ^ 3),
    (zs 3 * (zs 2 ^ 2)),
    (zs 2 * (zs 3 ^ 2)),
    (zs 3 ^ 3),
    (zs 0 * (ps 0 ^ 2)),
    (zs 1 * (ps 0 ^ 2)),
    (zs 2 * (ps 0 ^ 2)),
    (zs 3 * (ps 0 ^ 2)),
    (zs 0 * (ps 1 ^ 2)),
    (zs 1 * (ps 1 ^ 2)),
    (zs 2 * (ps 1 ^ 2)),
    (zs 3 * (ps 1 ^ 2)),
    (ps 0 * ps 1 * zs 0),
    (ps 0 * ps 1 * zs 1),
    (ps 0 * ps 1 * zs 2),
    (ps 0 * ps 1 * zs 3),
    (ps 0 * ps 2 * zs 0),
    (ps 0 * ps 2 * zs 1),
    (ps 0 * ps 2 * zs 2),
    (ps 0 * ps 2 * zs 3),
    (ps 1 * ps 2 * zs 0),
    (ps 1 * ps 2 * zs 1),
    (ps 1 * ps 2 * zs 2),
    (ps 1 * ps 2 * zs 3)]

/-- Coefficient formulas commute with every change of coefficient ring. -/
theorem map_phiCoords {S : Type*} [CommRing S] (f : R →+* S)
    (t : Fin 42 → R) (i : Fin 40) :
    phiCoords (fun j ↦ f (t j)) i = f (phiCoords t i) := by
  unfold phiCoords
  generalize phiRows i = as
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ← ih]
    congr 1
    simp [evalParamTerm, map_list_prod, List.map_map, Function.comp_def]

/-- The fixed forty sextics used by the coefficient map. -/
def basis40 : Fin 40 → MvPolynomial (Fin 6) R := basis40Scalar z p

private noncomputable def linearN (t : Fin 42 → R) (zs : Fin 4 → R) :
    Matrix (Fin 3) (Fin 3) R := fun i j ↦ ∑ k, paramN t k i j * zs k

/-- Closed syntax for the unchanged forty-coordinate identity. -/
private noncomputable def scalarExpr : SparseCheck.Expr :=
  (.sub (.add (.add (.mul (.var 0) (.sub (.add (.add (.sub (.sub (.mul (.mul (.add (.mul (.var 1) (.var 42)) (.add (.mul (.var 2) (.var 43)) (.add (.mul (.var 3) (.var 44)) (.mul (.var 4) (.var 45))))) (.add (.mul (.var 17) (.var 42)) (.add (.mul (.var 18) (.var 43)) (.add (.mul (.var 19) (.var 44)) (.mul (.var 20) (.var 45)))))) (.add (.mul (.var 33) (.var 42)) (.add (.mul (.var 34) (.var 43)) (.add (.mul (.var 35) (.var 44)) (.mul (.var 36) (.var 45)))))) (.mul (.mul (.add (.mul (.var 1) (.var 42)) (.add (.mul (.var 2) (.var 43)) (.add (.mul (.var 3) (.var 44)) (.mul (.var 4) (.var 45))))) (.add (.mul (.var 21) (.var 42)) (.add (.mul (.var 22) (.var 43)) (.add (.mul (.var 23) (.var 44)) (.mul (.var 24) (.var 45)))))) (.add (.mul (.var 29) (.var 42)) (.add (.mul (.var 30) (.var 43)) (.add (.mul (.var 31) (.var 44)) (.mul (.var 32) (.var 45))))))) (.mul (.mul (.add (.mul (.var 5) (.var 42)) (.add (.mul (.var 6) (.var 43)) (.add (.mul (.var 7) (.var 44)) (.mul (.var 8) (.var 45))))) (.add (.mul (.var 13) (.var 42)) (.add (.mul (.var 14) (.var 43)) (.add (.mul (.var 15) (.var 44)) (.mul (.var 16) (.var 45)))))) (.add (.mul (.var 33) (.var 42)) (.add (.mul (.var 34) (.var 43)) (.add (.mul (.var 35) (.var 44)) (.mul (.var 36) (.var 45))))))) (.mul (.mul (.add (.mul (.var 5) (.var 42)) (.add (.mul (.var 6) (.var 43)) (.add (.mul (.var 7) (.var 44)) (.mul (.var 8) (.var 45))))) (.add (.mul (.var 21) (.var 42)) (.add (.mul (.var 22) (.var 43)) (.add (.mul (.var 23) (.var 44)) (.mul (.var 24) (.var 45)))))) (.add (.mul (.var 25) (.var 42)) (.add (.mul (.var 26) (.var 43)) (.add (.mul (.var 27) (.var 44)) (.mul (.var 28) (.var 45))))))) (.mul (.mul (.add (.mul (.var 9) (.var 42)) (.add (.mul (.var 10) (.var 43)) (.add (.mul (.var 11) (.var 44)) (.mul (.var 12) (.var 45))))) (.add (.mul (.var 13) (.var 42)) (.add (.mul (.var 14) (.var 43)) (.add (.mul (.var 15) (.var 44)) (.mul (.var 16) (.var 45)))))) (.add (.mul (.var 29) (.var 42)) (.add (.mul (.var 30) (.var 43)) (.add (.mul (.var 31) (.var 44)) (.mul (.var 32) (.var 45))))))) (.mul (.mul (.add (.mul (.var 9) (.var 42)) (.add (.mul (.var 10) (.var 43)) (.add (.mul (.var 11) (.var 44)) (.mul (.var 12) (.var 45))))) (.add (.mul (.var 17) (.var 42)) (.add (.mul (.var 18) (.var 43)) (.add (.mul (.var 19) (.var 44)) (.mul (.var 20) (.var 45)))))) (.add (.mul (.var 25) (.var 42)) (.add (.mul (.var 26) (.var 43)) (.add (.mul (.var 27) (.var 44)) (.mul (.var 28) (.var 45)))))))) (.add (.add (.mul (.mul (.var 46) (.add (.mul (.var 1) (.var 42)) (.add (.mul (.var 2) (.var 43)) (.add (.mul (.var 3) (.var 44)) (.mul (.var 4) (.var 45)))))) (.var 46)) (.add (.mul (.mul (.var 46) (.add (.mul (.var 5) (.var 42)) (.add (.mul (.var 6) (.var 43)) (.add (.mul (.var 7) (.var 44)) (.mul (.var 8) (.var 45)))))) (.var 47)) (.mul (.mul (.var 46) (.add (.mul (.var 9) (.var 42)) (.add (.mul (.var 10) (.var 43)) (.add (.mul (.var 11) (.var 44)) (.mul (.var 12) (.var 45)))))) (.var 48)))) (.add (.add (.mul (.mul (.var 47) (.add (.mul (.var 13) (.var 42)) (.add (.mul (.var 14) (.var 43)) (.add (.mul (.var 15) (.var 44)) (.mul (.var 16) (.var 45)))))) (.var 46)) (.add (.mul (.mul (.var 47) (.add (.mul (.var 17) (.var 42)) (.add (.mul (.var 18) (.var 43)) (.add (.mul (.var 19) (.var 44)) (.mul (.var 20) (.var 45)))))) (.var 47)) (.mul (.mul (.var 47) (.add (.mul (.var 21) (.var 42)) (.add (.mul (.var 22) (.var 43)) (.add (.mul (.var 23) (.var 44)) (.mul (.var 24) (.var 45)))))) (.var 48)))) (.add (.mul (.mul (.var 48) (.add (.mul (.var 25) (.var 42)) (.add (.mul (.var 26) (.var 43)) (.add (.mul (.var 27) (.var 44)) (.mul (.var 28) (.var 45)))))) (.var 46)) (.add (.mul (.mul (.var 48) (.add (.mul (.var 29) (.var 42)) (.add (.mul (.var 30) (.var 43)) (.add (.mul (.var 31) (.var 44)) (.mul (.var 32) (.var 45)))))) (.var 47)) (.mul (.mul (.var 48) (.add (.mul (.var 33) (.var 42)) (.add (.mul (.var 34) (.var 43)) (.add (.mul (.var 35) (.var 44)) (.mul (.var 36) (.var 45)))))) (.var 48))))))) (.mul (.sub (.sub (.pow (.var 42) 2) (.mul (.nat 4) (.pow (.var 46) 2))) (.mul (.pow (.var 41) 2) (.sub (.pow (.var 43) 2) (.mul (.nat 4) (.pow (.var 47) 2))))) (.add (.mul (.var 37) (.var 42)) (.add (.mul (.var 38) (.var 43)) (.add (.mul (.var 39) (.var 44)) (.mul (.var 40) (.var 45))))))) (.add (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 17) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 21) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 13) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 21) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 13) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 17) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 37) .one)) .zero))))))) (.pow (.var 42) 3)) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 17) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 18) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 21) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 22) (.mul (.var 29) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 17) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 21) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 13) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 14) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 21) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 22) (.mul (.var 25) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 13) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 21) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 13) (.mul (.var 30) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 14) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 17) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 18) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 13) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 17) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 38) .one)) .zero))))))))))))))))))) (.mul (.var 43) (.pow (.var 42) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 17) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 19) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 21) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 23) (.mul (.var 29) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 17) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 21) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 13) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 15) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 21) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 23) (.mul (.var 25) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 13) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 21) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 13) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 15) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 17) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 19) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 13) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 17) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 39) .one)) .zero))))))))))))))))))) (.mul (.var 44) (.pow (.var 42) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 17) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 20) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 21) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 24) (.mul (.var 29) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 17) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 21) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 13) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 16) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 21) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 24) (.mul (.var 25) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 13) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 21) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 13) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 16) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 17) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 20) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 13) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 17) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 40) .one)) .zero))))))))))))))))))) (.mul (.var 45) (.pow (.var 42) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 18) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 22) (.mul (.var 30) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 17) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 18) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 21) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 22) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 14) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 22) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 13) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 14) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 21) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 22) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 14) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 18) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 13) (.mul (.var 30) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 14) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 17) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 18) (.mul (.var 25) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 37) (.mul (.var 41) (.mul (.var 41) .one)))) .zero))))))))))))))))))) (.mul (.var 42) (.pow (.var 43) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 18) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 19) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 22) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 23) (.mul (.var 30) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 17) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 19) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 21) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 23) (.mul (.var 29) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 17) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 18) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 21) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 22) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 14) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 15) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 22) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 23) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 13) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 15) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 21) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 23) (.mul (.var 25) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 13) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 14) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 21) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 22) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 14) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 15) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 18) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 19) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 13) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 15) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 17) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 19) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 13) (.mul (.var 30) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 14) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 17) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 18) (.mul (.var 25) .one))))) .zero)))))))))))))))))))))))))))))))))))) (.mul (.mul (.var 42) (.var 43)) (.var 44))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 18) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 20) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 22) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 24) (.mul (.var 30) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 17) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 20) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 21) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 24) (.mul (.var 29) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 17) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 18) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 21) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 22) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 14) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 16) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 22) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 24) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 13) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 16) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 21) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 24) (.mul (.var 25) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 13) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 14) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 21) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 22) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 14) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 16) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 18) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 20) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 13) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 16) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 17) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 20) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 13) (.mul (.var 30) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 14) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 17) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 18) (.mul (.var 25) .one))))) .zero)))))))))))))))))))))))))))))))))))) (.mul (.mul (.var 42) (.var 43)) (.var 45))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 19) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 23) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 17) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 19) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 21) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 23) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 15) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 23) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 13) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 15) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 21) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 23) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 15) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 19) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 13) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 15) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 17) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 19) (.mul (.var 25) .one))))) .zero)))))))))))))))))) (.mul (.var 42) (.pow (.var 44) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 19) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 20) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 23) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 24) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 17) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 20) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 21) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 24) (.mul (.var 29) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 17) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 19) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 21) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 23) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 15) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 16) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 23) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 24) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 13) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 16) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 21) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 24) (.mul (.var 25) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 13) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 15) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 21) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 23) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 15) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 16) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 19) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 20) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 13) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 16) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 17) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 20) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 13) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 15) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 17) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 19) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 33) .one)) .zero))))))))))))))))))))))))))))))))))))) (.mul (.mul (.var 42) (.var 44)) (.var 45))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 20) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 1) (.mul (.var 24) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 17) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 20) (.mul (.var 33) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 21) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 24) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 16) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 5) (.mul (.var 24) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 13) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 16) (.mul (.var 33) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 21) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 24) (.mul (.var 25) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 16) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 9) (.mul (.var 20) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 13) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 16) (.mul (.var 29) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 17) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 20) (.mul (.var 25) .one))))) .zero)))))))))))))))))) (.mul (.var 42) (.pow (.var 45) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 18) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 22) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 14) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 22) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 14) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 18) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 38) (.mul (.var 41) (.mul (.var 41) .one)))) .zero))))))) (.pow (.var 43) 3)) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 18) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 19) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 22) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 23) (.mul (.var 30) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 18) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 22) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 14) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 15) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 22) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 23) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 14) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 22) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 14) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 15) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 18) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 19) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 14) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 18) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 39) (.mul (.var 41) (.mul (.var 41) .one)))) .zero))))))))))))))))))) (.mul (.var 44) (.pow (.var 43) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 18) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 20) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 22) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 24) (.mul (.var 30) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 18) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 22) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 14) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 16) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 22) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 24) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 14) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 22) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 14) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 16) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 18) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 20) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 14) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 18) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 40) (.mul (.var 41) (.mul (.var 41) .one)))) .zero))))))))))))))))))) (.mul (.var 45) (.pow (.var 43) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 19) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 23) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 18) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 19) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 22) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 23) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 15) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 23) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 14) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 15) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 22) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 23) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 15) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 19) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 14) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 15) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 18) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 19) (.mul (.var 26) .one))))) .zero)))))))))))))))))) (.mul (.var 43) (.pow (.var 44) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 19) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 20) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 23) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 24) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 18) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 20) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 22) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 24) (.mul (.var 30) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 18) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 19) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 22) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 23) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 15) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 16) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 23) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 24) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 14) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 16) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 22) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 24) (.mul (.var 26) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 14) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 15) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 22) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 23) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 15) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 16) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 19) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 20) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 14) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 16) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 18) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 20) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 14) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 15) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 18) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 19) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 34) .one)) .zero))))))))))))))))))))))))))))))))))))) (.mul (.mul (.var 43) (.var 44)) (.var 45))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 20) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 2) (.mul (.var 24) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 18) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 20) (.mul (.var 34) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 22) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 24) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 16) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 6) (.mul (.var 24) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 14) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 16) (.mul (.var 34) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 22) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 24) (.mul (.var 26) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 16) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 10) (.mul (.var 20) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 14) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 16) (.mul (.var 30) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 18) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 20) (.mul (.var 26) .one))))) .zero)))))))))))))))))) (.mul (.var 43) (.pow (.var 45) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 19) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 23) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 15) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 23) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 15) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 19) (.mul (.var 27) .one))))) .zero)))))) (.pow (.var 44) 3)) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 19) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 20) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 23) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 24) (.mul (.var 31) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 19) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 23) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 15) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 16) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 23) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 24) (.mul (.var 27) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 15) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 23) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 15) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 16) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 19) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 20) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 15) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 19) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 35) .one)) .zero))))))))))))))))))) (.mul (.var 45) (.pow (.var 44) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 20) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 3) (.mul (.var 24) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 19) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 20) (.mul (.var 35) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 23) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 24) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 16) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 7) (.mul (.var 24) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 15) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 16) (.mul (.var 35) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 23) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 24) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 16) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 11) (.mul (.var 20) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 15) (.mul (.var 32) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 16) (.mul (.var 31) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 19) (.mul (.var 28) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 20) (.mul (.var 27) .one))))) (.add (.mul (.lit (1)) (.mul (.var 36) .one)) .zero))))))))))))))))))) (.mul (.var 44) (.pow (.var 45) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 20) (.mul (.var 36) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 4) (.mul (.var 24) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 16) (.mul (.var 36) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 8) (.mul (.var 24) (.mul (.var 28) .one))))) (.add (.mul (.lit (1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 16) (.mul (.var 32) .one))))) (.add (.mul (.lit (-1)) (.mul (.var 0) (.mul (.var 12) (.mul (.var 20) (.mul (.var 28) .one))))) .zero)))))) (.pow (.var 45) 3)) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 1) .one)) (.add (.mul (.lit (-4)) (.mul (.var 37) .one)) .zero)) (.mul (.var 42) (.pow (.var 46) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 2) .one)) (.add (.mul (.lit (-4)) (.mul (.var 38) .one)) .zero)) (.mul (.var 43) (.pow (.var 46) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 3) .one)) (.add (.mul (.lit (-4)) (.mul (.var 39) .one)) .zero)) (.mul (.var 44) (.pow (.var 46) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 4) .one)) (.add (.mul (.lit (-4)) (.mul (.var 40) .one)) .zero)) (.mul (.var 45) (.pow (.var 46) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 17) .one)) (.add (.mul (.lit (4)) (.mul (.var 37) (.mul (.var 41) (.mul (.var 41) .one)))) .zero)) (.mul (.var 42) (.pow (.var 47) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 18) .one)) (.add (.mul (.lit (4)) (.mul (.var 38) (.mul (.var 41) (.mul (.var 41) .one)))) .zero)) (.mul (.var 43) (.pow (.var 47) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 19) .one)) (.add (.mul (.lit (4)) (.mul (.var 39) (.mul (.var 41) (.mul (.var 41) .one)))) .zero)) (.mul (.var 44) (.pow (.var 47) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 20) .one)) (.add (.mul (.lit (4)) (.mul (.var 40) (.mul (.var 41) (.mul (.var 41) .one)))) .zero)) (.mul (.var 45) (.pow (.var 47) 2))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 5) .one)) (.add (.mul (.lit (1)) (.mul (.var 13) .one)) .zero)) (.mul (.mul (.var 46) (.var 47)) (.var 42))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 6) .one)) (.add (.mul (.lit (1)) (.mul (.var 14) .one)) .zero)) (.mul (.mul (.var 46) (.var 47)) (.var 43))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 7) .one)) (.add (.mul (.lit (1)) (.mul (.var 15) .one)) .zero)) (.mul (.mul (.var 46) (.var 47)) (.var 44))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 8) .one)) (.add (.mul (.lit (1)) (.mul (.var 16) .one)) .zero)) (.mul (.mul (.var 46) (.var 47)) (.var 45))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 9) .one)) (.add (.mul (.lit (1)) (.mul (.var 25) .one)) .zero)) (.mul (.mul (.var 46) (.var 48)) (.var 42))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 10) .one)) (.add (.mul (.lit (1)) (.mul (.var 26) .one)) .zero)) (.mul (.mul (.var 46) (.var 48)) (.var 43))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 11) .one)) (.add (.mul (.lit (1)) (.mul (.var 27) .one)) .zero)) (.mul (.mul (.var 46) (.var 48)) (.var 44))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 12) .one)) (.add (.mul (.lit (1)) (.mul (.var 28) .one)) .zero)) (.mul (.mul (.var 46) (.var 48)) (.var 45))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 21) .one)) (.add (.mul (.lit (1)) (.mul (.var 29) .one)) .zero)) (.mul (.mul (.var 47) (.var 48)) (.var 42))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 22) .one)) (.add (.mul (.lit (1)) (.mul (.var 30) .one)) .zero)) (.mul (.mul (.var 47) (.var 48)) (.var 43))) (.add (.mul (.add (.mul (.lit (1)) (.mul (.var 23) .one)) (.add (.mul (.lit (1)) (.mul (.var 31) .one)) .zero)) (.mul (.mul (.var 47) (.var 48)) (.var 44))) (.mul (.add (.mul (.lit (1)) (.mul (.var 24) .one)) (.add (.mul (.lit (1)) (.mul (.var 32) .one)) .zero)) (.mul (.mul (.var 47) (.var 48)) (.var 45)))))))))))))))))))))))))))))))))))))))))) (.mul (.add (.mul (.var 33) (.var 42)) (.add (.mul (.var 34) (.var 43)) (.add (.mul (.var 35) (.var 44)) (.mul (.var 36) (.var 45))))) (.sub (.pow (.var 48) 2) (.mul (.var 44) (.var 45))))))

private theorem scalarExpr_checked :
    SparseCheck.canon (SparseCheck.norm scalarExpr).1 =
      SparseCheck.canon (SparseCheck.norm scalarExpr).2 := by
  decide +kernel

private noncomputable def scalarValues (t : Fin 42 → R) (zs : Fin 4 → R) (ps : Fin 3 → R) (i : ℕ) : R :=
  if i < 42 then t ⟨i % 42, Nat.mod_lt _ (by decide)⟩
  else if i < 46 then zs ⟨(i - 42) % 4, Nat.mod_lt _ (by decide)⟩
  else ps ⟨(i - 46) % 3, Nat.mod_lt _ (by decide)⟩

/-- Universal coefficient identity, before imposing p₂²=z₂z₃. -/
private theorem scalar_eq_coords (t : Fin 42 → R) (zs : Fin 4 → R) (ps : Fin 3 → R) :
    t 0 * (linearN t zs).det + (∑ i, ∑ j, ps i * linearN t zs i j * ps j) +
      (zs 0 ^ 2 - 4 * ps 0 ^ 2 - t 41 ^ 2 * (zs 1 ^ 2 - 4 * ps 1 ^ 2)) *
        (∑ k, paramR t k * zs k) =
      (∑ i, phiCoords t i * basis40Scalar zs ps i) +
        linearN t zs 2 2 * (ps 2 ^ 2 - zs 2 * zs 3) := by
  apply sub_eq_zero.mp
  simp only [Matrix.det_fin_three]
  unfold linearN
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change SparseCheck.eval (scalarValues t zs ps) scalarExpr = 0
  exact SparseCheck.sound _ _ scalarExpr_checked

/-- The sparse coefficient map reconstructs the full six-variable sextic. -/
theorem phiMap_eq_coords (t : Fin 42 → R) :
    phiMap (t 0) (paramN t) (paramR t) (t 41) =
      ∑ i, C (phiCoords t i) * basis40 i := by
  have hd0 : (d0 : MvPolynomial (Fin 6) R) ^ 2 = z0 ^ 2 - 4 * p0 ^ 2 := by
    unfold d0 z0 p0
    ring
  have hd1 : (d1 : MvPolynomial (Fin 6) R) ^ 2 = z1 ^ 2 - 4 * p1 ^ 2 := by
    unfold d1 z1 p1
    ring
  have hp2 : (p2 : MvPolynomial (Fin 6) R) ^ 2 = z2 * z3 := by
    unfold p2 z2 z3
    ring
  have h := scalar_eq_coords (fun j ↦ (C (t j) : MvPolynomial (Fin 6) R)) z p
  simp only [map_phiCoords C t] at h
  change C (t 0) * (polyN (paramN t)).det +
    (∑ i, ∑ j, p i * polyN (paramN t) i j * p j) +
    (z0 ^ 2 - 4 * p0 ^ 2 - C (t 41) ^ 2 * (z1 ^ 2 - 4 * p1 ^ 2)) *
      polyR (paramR t) = (∑ i, C (phiCoords t i) * basis40 i) +
      polyN (paramN t) 2 2 * ((p2 : MvPolynomial (Fin 6) R) ^ 2 - z2 * z3) at h
  unfold phiMap FpMap
  rw [hd0, hd1]
  simpa only [hp2, sub_self, mul_zero, add_zero] using h

end Coordinates

section SeedData

/-- The verified integer seed, in the parameter order documented at paramN. -/
def tinySeedZ : Fin 42 → ℤ :=
  ![1, 2, 2, -2, 2, 1, -1, 2, -2, 2, 0, 0, 0, -2, -2, 1, 1, 1, -1, -2, -2, 1, 1, 0, 1, 1, 0, 0, 1,
      2, 0, 0, 0, 0, -1, 1, 1, 1, 2, -1, 2, 2]

def seedN : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ := paramN tinySeedZ
def seedR : Fin 4 → ℤ := paramR tinySeedZ
def seedC_row : Fin 5 → ℤ := ![1, 2, 3, 4, 5]
def seedFp : MvPolynomial (Fin 6) ℤ := FpMap 1 seedN
def seedF : MvPolynomial (Fin 6) ℤ := phiMap 1 seedN seedR 2
def seedQ : MvPolynomial (Fin 6) ℤ := qMap 2

def seedM : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 6) ℤ) :=
  calM 1 (polyN seedN) p

theorem seed_pf6_eq : pf6 seedM = -seedFp := by
  simpa [seedM, seedFp, FpMap] using
    (pf6_calM_eq (1 : MvPolynomial (Fin 6) ℤ) (polyN seedN) p)

def seedB : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 6) ℤ) :=
  fun i j ↦ seedM (Fin.castSucc i) (Fin.castSucc j) +
    C (seedC_row j) * seedM (Fin.castSucc i) 5 +
    C (seedC_row i) * seedM 5 (Fin.castSucc j)

theorem seedB_eq_conjugate : seedB =
    ((blockT (fun i ↦ C (seedC_row i))).transpose * seedM *
      blockT (fun i ↦ C (seedC_row i))).submatrix Fin.castSucc Fin.castSucc := by
  funext i j
  exact (blockT_entry seedM (fun k ↦ C (seedC_row k))
    (calM_diag 1 (polyN seedN) p 5) i j).symm

def seedPf5 : Fin 5 → MvPolynomial (Fin 6) ℤ := pf5 seedB

/-- The first forty columns are already independent modulo 109. -/
def cols40 : Fin 40 → Fin 42 := fun i ↦ ⟨i.val, by omega⟩

theorem cols40_injective : Function.Injective cols40 := by
  intro i j h
  exact Fin.ext (congrArg (fun a : Fin 42 ↦ a.val) h)

def dPhi_sub_Z : Matrix (Fin 40) (Fin 40) ℤ :=
  (dPhi tinySeedZ).submatrix id cols40

/-- Explicit integral Jacobian, independently checked against the analytical formula. -/
def seedJacZ : Matrix (Fin 40) (Fin 42) ℤ :=
  ![![-13, -2, 0, 0, 0, 1, 0, 0, 0, -5, 0, 0, 0, 4, 0, 0, 0, -2, 0, 0, 0, -3, 0, 0, 0, -1, 0, 0, 0,
      -6, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0], ![-18, -3, -2, 0, 0, -1, 1, 0, 0, -3, -5, 0, 0, 1, 4,
      0, 0, -2, -2, 0, 0, -5, -3, 0, 0, 2, -1, 0, 0, -8, -6, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0], ![18,
      1, 0, -2, 0, 2, 0, 1, 0, 4, 0, -5, 0, -1, 0, 4, 0, 2, 0, -2, 0, 6, 0, -3, 0, 6, 0, -1, 0, 4,
      0, -6, 0, -3, 0, 4, 0, 0, 0, 1, 0, 0], ![2, -1, 0, 0, -2, 4, 0, 0, 1, 3, 0, 0, -5, -1, 0, 0,
      4, 0, 0, 0, -2, -5, 0, 0, -3, 3, 0, 0, -1, -2, 0, 0, -6, -7, 0, 0, 4, 0, 0, 0, 1, 0], ![-5, 1,
      -3, 0, 0, -2, -1, 0, 0, 0, -3, 0, 0, -1, 1, 0, 0, -2, -2, 0, 0, 0, -5, 0, 0, -1, 2, 0, 0, -2,
      -8, 0, 0, -4, 0, 0, 0, -4, 0, 0, 0, -4], ![9, 1, 1, -3, 0, 3, 2, -1, 0, 0, 4, -3, 0, 3, -1, 1,
      0, 4, 2, -2, 0, 0, 6, -5, 0, 2, 6, 2, 0, 2, 4, -8, 0, 3, -3, 0, 0, 0, 0, 0, 0, 0], ![-2, 1,
      -1, 0, -3, 4, 4, 0, -1, 1, 3, 0, -3, -1, -1, 0, 1, 0, 0, 0, -2, -1, -5, 0, -5, -3, 3, 0, 2,
      -4, -2, 0, -8, -9, -7, 0, 0, 0, 0, 0, 0, 0], ![-3, -2, 0, 1, 0, -1, 0, 2, 0, 0, 0, 4, 0, -2,
      0, -1, 0, -2, 0, 2, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 4, 0, 2, 0, -3, 0, 0, 0, 0, 0, 0], ![2,
      -4, 0, -1, 1, -2, 0, 4, 2, 2, 0, 3, 4, 0, 0, -1, -1, 0, 0, 0, 2, 2, 0, -5, 6, 2, 0, 3, 6, 2,
      0, -2, 4, 1, 0, -7, -3, 0, 0, 0, 0, 0], ![-10, -2, 0, 0, -1, 0, 0, 0, 4, 2, 0, 0, 3, 2, 0, 0,
      -1, 2, 0, 0, 0, -2, 0, 0, -5, -2, 0, 0, 3, -2, 0, 0, -2, -2, 0, 0, -7, 0, 0, 0, 0, 0], ![4, 0,
      1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, 0,
      0, 0, -4, 0, 0, 0, -4, 0, 0, -8], ![-7, 0, 1, 1, 0, 0, 3, -2, 0, 0, 0, 0, 0, 0, 3, -1, 0, 0,
      4, -2, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 2, -2, 0, 0, 3, -4, 0, 0, 0, -4, 0, 4], ![4, 0, 1, 0, 1,
      0, 4, 0, -2, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, -2, 0, -1, 0, 0, 0, -3, 0, -1, 0, -4, 0, -2,
      0, -9, 0, -4, 0, 0, 0, -4, -8], ![1, 0, -2, 1, 0, 0, -1, 3, 0, 0, 0, 0, 0, 0, -2, 3, 0, 0, -2,
      4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0], ![-4, 0, -4, 1, 1, 0,
      -2, 4, 3, 0, 2, 1, 0, 0, 0, -1, 3, 0, 0, 0, 4, 0, 2, -1, 0, 0, 2, -3, 2, 0, 2, -4, 2, 0, 1,
      -9, 3, 0, 0, 0, 0, 0], ![-10, 0, -2, 0, 1, 0, 0, 0, 4, 0, 2, 0, 1, 0, 2, 0, -1, 0, 2, 0, 0, 0,
      -2, 0, -1, 0, -2, 0, -3, 0, -2, 0, -4, 0, -2, 0, -9, 0, 0, 0, 0, 0], ![2, 0, 0, -2, 0, 0, 0,
      -1, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
      0, 0, 0, 0, 0], ![2, 0, 0, -4, -2, 0, 0, -2, -1, 0, 0, 2, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0,
      2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0], ![0, 0, 0, -2, -4, 0, 0, 0, -2, 0,
      0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, -2, 2, 0, 0, -2, 2, 0, 0, -2, 2, 0, 0, -2, 1, 0, 0, 0,
      0, 0], ![-4, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0,
      0, -2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0], ![0, 0,
      1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, -4, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 16], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 32], ![0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 16, 0, -16], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 32], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def inverseRow0 : List ℤ :=
  [92, 7, 13, 94, 0, 50, 56, 36, 55, 49, 107, 43, 82, 52, 83, 81, 95, 30, 53, 77, 25, 59, 106, 94, 55, 7, 16, 37, 48, 80, 43, 37, 101, 20, 93, 39, 93, 79, 41, 61]

private def inverseRow1 : List ℤ :=
  [30, 63, 41, 22, 107, 82, 103, 34, 80, 95, 33, 10, 81, 68, 82, 99, 89, 24, 1, 58, 81, 25, 54, 56, 86, 31, 102, 74, 49, 66, 41, 68, 92, 101, 52, 33, 75, 99, 2, 26]

private def inverseRow2 : List ℤ :=
  [99, 86, 82, 45, 76, 12, 17, 79, 100, 54, 2, 39, 17, 101, 31, 80, 61, 94, 10, 102, 108, 71, 23, 72, 33, 81, 24, 36, 79, 98, 35, 54, 74, 102, 27, 64, 58, 3, 86, 45]

private def inverseRow3 : List ℤ :=
  [39, 94, 36, 25, 16, 76, 17, 37, 98, 28, 51, 43, 69, 24, 94, 10, 20, 92, 84, 6, 108, 22, 14, 63, 49, 26, 12, 40, 70, 47, 70, 87, 98, 104, 65, 55, 46, 1, 71, 2]

private def inverseRow4 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def inverseRow5 : List ℤ :=
  [42, 71, 15, 17, 29, 15, 30, 7, 104, 54, 27, 16, 58, 79, 75, 58, 58, 35, 25, 17, 0, 63, 90, 87, 100, 93, 46, 65, 40, 29, 65, 96, 75, 77, 21, 0, 79, 6, 108, 107]

private def inverseRow6 : List ℤ :=
  [104, 22, 32, 71, 61, 66, 36, 15, 67, 102, 4, 10, 22, 1, 62, 86, 1, 5, 58, 89, 107, 38, 52, 99, 90, 50, 68, 35, 44, 106, 61, 39, 89, 39, 18, 54, 37, 7, 76, 104]

private def inverseRow7 : List ℤ :=
  [82, 19, 96, 52, 3, 33, 16, 94, 64, 99, 106, 39, 0, 50, 25, 5, 3, 48, 11, 57, 4, 95, 40, 84, 92, 15, 41, 108, 38, 49, 75, 69, 21, 82, 86, 50, 2, 23, 51, 8]

private def inverseRow8 : List ℤ :=
  [29, 49, 88, 96, 63, 88, 85, 102, 107, 23, 75, 68, 55, 79, 52, 23, 104, 20, 56, 27, 1, 62, 101, 6, 21, 38, 64, 36, 61, 61, 75, 5, 70, 58, 98, 49, 92, 29, 97, 42]

private def inverseRow9 : List ℤ :=
  [23, 67, 97, 47, 33, 57, 90, 93, 31, 4, 70, 78, 30, 47, 85, 101, 56, 55, 52, 0, 8, 70, 93, 3, 2, 24, 98, 42, 6, 40, 36, 70, 64, 79, 1, 55, 93, 100, 34, 95]

private def inverseRow10 : List ℤ :=
  [18, 94, 78, 79, 39, 56, 108, 60, 35, 3, 35, 5, 63, 2, 77, 20, 55, 94, 19, 98, 55, 61, 85, 96, 36, 59, 4, 5, 84, 14, 93, 3, 75, 1, 19, 98, 59, 85, 38, 106]

private def inverseRow11 : List ℤ :=
  [106, 59, 35, 11, 48, 105, 6, 49, 0, 41, 61, 77, 94, 57, 32, 19, 32, 105, 32, 101, 59, 102, 64, 40, 61, 3, 108, 102, 81, 45, 69, 16, 10, 23, 98, 101, 1, 103, 4, 98]

private def inverseRow12 : List ℤ :=
  [5, 44, 73, 89, 32, 36, 103, 67, 7, 58, 91, 108, 87, 23, 51, 19, 25, 28, 85, 70, 47, 35, 17, 45, 108, 56, 88, 38, 34, 11, 43, 20, 19, 72, 16, 6, 11, 69, 88, 38]

private def inverseRow13 : List ℤ :=
  [67, 38, 94, 92, 80, 94, 79, 102, 5, 55, 82, 93, 51, 30, 34, 51, 51, 74, 84, 92, 0, 46, 19, 22, 9, 16, 63, 44, 70, 80, 44, 13, 34, 32, 88, 0, 30, 103, 1, 2]

private def inverseRow14 : List ℤ :=
  [5, 87, 77, 38, 48, 43, 73, 94, 42, 7, 105, 99, 87, 108, 47, 23, 108, 104, 51, 20, 2, 71, 57, 10, 19, 59, 41, 74, 65, 4, 48, 70, 20, 70, 91, 55, 72, 102, 33, 5]

private def inverseRow15 : List ℤ :=
  [27, 90, 13, 57, 106, 76, 93, 15, 45, 10, 3, 70, 0, 59, 84, 104, 106, 61, 98, 52, 105, 14, 69, 25, 17, 94, 68, 1, 71, 60, 35, 40, 88, 27, 23, 59, 107, 86, 58, 101]

private def inverseRow16 : List ℤ :=
  [80, 60, 21, 13, 46, 21, 24, 7, 2, 86, 34, 41, 54, 30, 57, 86, 5, 89, 53, 82, 108, 47, 8, 103, 88, 71, 45, 73, 48, 48, 34, 105, 39, 51, 11, 60, 17, 80, 12, 67]

private def inverseRow17 : List ℤ :=
  [98, 75, 54, 21, 8, 108, 24, 82, 7, 56, 86, 69, 3, 55, 108, 40, 80, 13, 105, 95, 7, 9, 2, 103, 93, 94, 28, 31, 22, 63, 54, 55, 68, 32, 10, 86, 27, 40, 101, 5]

private def inverseRow18 : List ℤ :=
  [40, 92, 108, 38, 23, 61, 41, 11, 36, 2, 101, 62, 41, 32, 94, 7, 83, 60, 69, 28, 4, 47, 17, 39, 86, 4, 13, 74, 11, 44, 78, 2, 31, 28, 1, 71, 95, 97, 92, 38]

private def inverseRow19 : List ℤ :=
  [62, 60, 74, 9, 45, 23, 41, 70, 44, 106, 14, 46, 51, 13, 60, 69, 29, 68, 100, 85, 4, 21, 57, 75, 22, 5, 62, 58, 47, 30, 47, 88, 44, 20, 67, 107, 34, 105, 43, 101]

private def inverseRow20 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def inverseRow21 : List ℤ :=
  [38, 43, 44, 79, 36, 96, 9, 108, 51, 62, 25, 68, 40, 54, 84, 42, 33, 67, 35, 24, 98, 66, 81, 25, 72, 95, 89, 13, 104, 0, 91, 31, 107, 56, 71, 90, 56, 61, 21, 88]

private def inverseRow22 : List ℤ :=
  [51, 106, 96, 11, 55, 72, 92, 46, 80, 80, 35, 92, 103, 105, 108, 36, 80, 23, 76, 22, 34, 9, 105, 9, 94, 18, 16, 40, 96, 12, 108, 59, 71, 67, 75, 84, 36, 36, 5, 14]

private def inverseRow23 : List ℤ :=
  [79, 101, 1, 27, 54, 93, 54, 64, 50, 103, 102, 4, 26, 39, 46, 2, 31, 106, 40, 25, 57, 23, 90, 72, 16, 59, 3, 92, 16, 97, 41, 43, 35, 11, 85, 92, 50, 5, 31, 102]

private def inverseRow24 : List ℤ :=
  [105, 10, 62, 9, 68, 32, 83, 68, 91, 10, 97, 40, 91, 12, 42, 43, 16, 44, 90, 59, 88, 107, 101, 31, 12, 64, 45, 95, 30, 13, 104, 69, 104, 52, 96, 104, 68, 32, 91, 37]

private def inverseRow25 : List ℤ :=
  [86, 42, 12, 62, 76, 52, 19, 16, 78, 105, 39, 31, 79, 62, 24, 8, 53, 54, 57, 0, 101, 39, 16, 106, 107, 85, 11, 67, 103, 69, 73, 39, 46, 30, 108, 54, 16, 9, 75, 14]

private def inverseRow26 : List ℤ :=
  [91, 15, 31, 30, 70, 53, 1, 49, 74, 106, 74, 104, 46, 107, 32, 89, 54, 15, 90, 11, 54, 48, 24, 13, 73, 50, 105, 104, 25, 95, 16, 106, 34, 0, 90, 11, 50, 24, 71, 3]

private def inverseRow27 : List ℤ :=
  [3, 50, 74, 98, 61, 4, 103, 60, 0, 68, 48, 32, 15, 52, 77, 90, 77, 4, 77, 8, 50, 7, 45, 69, 48, 106, 1, 7, 28, 64, 40, 93, 99, 86, 12, 8, 108, 6, 105, 11]

private def inverseRow28 : List ℤ :=
  [104, 65, 36, 20, 77, 73, 6, 42, 102, 51, 18, 1, 22, 86, 58, 90, 84, 81, 24, 39, 62, 74, 92, 64, 1, 53, 21, 71, 75, 98, 66, 89, 90, 37, 93, 104, 98, 40, 21, 71]

private def inverseRow29 : List ℤ :=
  [71, 66, 65, 30, 73, 13, 100, 1, 58, 47, 84, 41, 69, 55, 25, 67, 76, 42, 74, 85, 11, 43, 28, 84, 37, 14, 20, 96, 5, 0, 18, 78, 2, 53, 38, 19, 54, 48, 88, 21]

private def inverseRow30 : List ℤ :=
  [58, 3, 13, 98, 54, 37, 17, 63, 29, 29, 74, 17, 6, 4, 1, 73, 29, 86, 33, 87, 75, 100, 4, 100, 15, 91, 93, 69, 13, 97, 1, 50, 38, 42, 34, 25, 73, 74, 104, 95]

private def inverseRow31 : List ℤ :=
  [30, 8, 108, 82, 55, 16, 55, 45, 59, 6, 7, 105, 83, 70, 63, 107, 78, 3, 69, 84, 52, 86, 19, 37, 93, 50, 106, 17, 93, 12, 68, 66, 74, 98, 24, 17, 59, 104, 79, 7]

private def inverseRow32 : List ℤ :=
  [4, 99, 47, 100, 41, 77, 26, 41, 18, 99, 12, 69, 18, 97, 67, 66, 93, 65, 19, 50, 21, 2, 8, 78, 97, 45, 64, 14, 79, 96, 5, 40, 5, 57, 13, 5, 41, 77, 18, 73]

private def inverseRow33 : List ℤ :=
  [74, 60, 33, 40, 99, 17, 11, 13, 70, 2, 102, 95, 54, 74, 70, 24, 6, 91, 4, 59, 82, 91, 101, 104, 27, 99, 81, 72, 16, 96, 99, 51, 34, 36, 21, 15, 72, 45, 25, 8]

private def inverseRow34 : List ℤ :=
  [76, 32, 73, 28, 65, 53, 45, 92, 69, 36, 27, 84, 96, 7, 12, 79, 107, 61, 74, 49, 27, 46, 22, 51, 100, 98, 56, 67, 46, 68, 66, 2, 63, 57, 103, 2, 69, 13, 97, 104]

private def inverseRow35 : List ℤ :=
  [77, 83, 49, 23, 5, 87, 103, 24, 55, 90, 14, 81, 38, 69, 4, 50, 62, 106, 71, 40, 85, 100, 54, 2, 79, 71, 92, 7, 50, 27, 92, 49, 85, 63, 105, 98, 95, 70, 102, 38]

private def inverseRow36 : List ℤ :=
  [15, 25, 32, 3, 1, 102, 9, 69, 15, 104, 2, 62, 64, 81, 102, 71, 83, 85, 8, 13, 43, 108, 48, 4, 85, 60, 80, 76, 20, 19, 34, 71, 93, 46, 75, 102, 71, 60, 106, 20]

private def inverseRow37 : List ℤ :=
  [62, 43, 92, 60, 54, 75, 53, 63, 20, 51, 90, 57, 102, 17, 75, 52, 104, 6, 82, 69, 20, 88, 68, 14, 76, 35, 80, 73, 94, 71, 92, 17, 23, 107, 13, 90, 46, 52, 55, 61]

private def inverseRow38 : List ℤ :=
  [52, 76, 75, 93, 19, 3, 86, 47, 25, 68, 55, 37, 86, 107, 35, 20, 97, 78, 57, 80, 27, 72, 33, 18, 90, 102, 6, 9, 47, 79, 36, 68, 73, 80, 34, 16, 69, 28, 76, 93]

private def inverseRow39 : List ℤ :=
  [37, 78, 9, 88, 4, 19, 86, 91, 79, 7, 40, 38, 99, 6, 78, 57, 5, 23, 21, 56, 27, 60, 85, 43, 94, 61, 3, 10, 72, 39, 72, 49, 79, 26, 98, 41, 66, 82, 45, 55]

private def inverseRows : List (List ℤ) :=
  [inverseRow0, inverseRow1, inverseRow2, inverseRow3, inverseRow4, inverseRow5, inverseRow6, inverseRow7, inverseRow8, inverseRow9, inverseRow10, inverseRow11, inverseRow12, inverseRow13, inverseRow14, inverseRow15, inverseRow16, inverseRow17, inverseRow18, inverseRow19, inverseRow20, inverseRow21, inverseRow22, inverseRow23, inverseRow24, inverseRow25, inverseRow26, inverseRow27, inverseRow28, inverseRow29, inverseRow30, inverseRow31, inverseRow32, inverseRow33, inverseRow34, inverseRow35, inverseRow36, inverseRow37, inverseRow38, inverseRow39]

private def invZ : Matrix (Fin 40) (Fin 40) ℤ :=
  fun i j ↦ (inverseRows.getD i.val []).getD j.val 0

/-- Explicit inverse of the selected minor over the prime field with 109 elements. -/
def invM109 : Matrix (Fin 40) (Fin 40) (ZMod 109) :=
  invZ.map (Int.castRingHom (ZMod 109))

end SeedData

section JacobianCertificates

private theorem of_fin_all {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (h : (List.finRange n).all (fun i ↦ decide (p i)) = true) : ∀ i, p i := by
  intro i
  exact of_decide_eq_true (List.all_eq_true.mp h i (by simp))

private noncomputable def computedJacobianRow0 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (17 : Fin 42) = j then (0) else 0) + (1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (1 : Fin 42) = j then (2) else 0) + (2) * ((if (21 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (1) else 0) + (1) * ((if (5 : Fin 42) = j then (1) else 0) + (1) * ((if (21 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-8) else 0) + (1) * ((if (9 : Fin 42) = j then (-4) else 0) + (2) * ((if (13 : Fin 42) = j then (2) else 0) + (-2) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (9 : Fin 42) = j then (1) else 0) + (2) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (37 : Fin 42) = j then (1) else 0) + (1) * (0)) + (0)))))))

private theorem seed_dPhi_row0 : ∀ j, dPhi tinySeedZ 0 j = seedJacZ 0 j := by
  change ∀ j : Fin 42, computedJacobianRow0 j = ![-13, -2, 0, 0, 0, 1, 0, 0, 0, -5, 0, 0, 0, 4, 0, 0, 0, -2, 0, 0, 0, -3, 0, 0, 0, -1, 0, 0, 0, -6, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow1 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (1 : Fin 42) = j then (-1) else 0) + (2) * ((if (17 : Fin 42) = j then (-1) else 0) + (1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (18 : Fin 42) = j then (0) else 0) + (-1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (1 : Fin 42) = j then (2) else 0) + (2) * ((if (22 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (17 : Fin 42) = j then (0) else 0) + (1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (2 : Fin 42) = j then (2) else 0) + (2) * ((if (21 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (5 : Fin 42) = j then (2) else 0) + (1) * ((if (13 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (1) else 0) + (1) * ((if (5 : Fin 42) = j then (1) else 0) + (1) * ((if (22 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-1) else 0) + (1) * ((if (6 : Fin 42) = j then (1) else 0) + (-1) * ((if (21 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-8) else 0) + (1) * ((if (9 : Fin 42) = j then (-4) else 0) + (2) * ((if (14 : Fin 42) = j then (2) else 0) + (-2) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (17 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (9 : Fin 42) = j then (-1) else 0) + (2) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (-4) else 0) + (0) * ((if (13 : Fin 42) = j then (2) else 0) + (-2) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (1) else 0) + (0) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (38 : Fin 42) = j then (1) else 0) + (2) * (0)) + (0)))))))))))))))))))

private theorem seed_dPhi_row1 : ∀ j, dPhi tinySeedZ 1 j = seedJacZ 1 j := by
  change ∀ j : Fin 42, computedJacobianRow1 j = ![-18, -3, -2, 0, 0, -1, 1, 0, 0, -3, -5, 0, 0, 1, 4, 0, 0, -2, -2, 0, 0, -5, -3, 0, 0, 2, -1, 0, 0, -8, -6, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow2 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (1 : Fin 42) = j then (1) else 0) + (2) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (19 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (2) else 0) + (0) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (17 : Fin 42) = j then (0) else 0) + (1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (3 : Fin 42) = j then (2) else 0) + (-2) * ((if (21 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (5 : Fin 42) = j then (-2) else 0) + (1) * ((if (13 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (23 : Fin 42) = j then (1) else 0) + (0) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (7 : Fin 42) = j then (1) else 0) + (2) * ((if (21 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (9 : Fin 42) = j then (2) else 0) + (2) * ((if (15 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (17 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (9 : Fin 42) = j then (-2) else 0) + (2) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (-4) else 0) + (0) * ((if (13 : Fin 42) = j then (2) else 0) + (-2) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (1) else 0) + (0) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (39 : Fin 42) = j then (1) else 0) + (-1) * (0)) + (0)))))))))))))))))))

private theorem seed_dPhi_row2 : ∀ j, dPhi tinySeedZ 2 j = seedJacZ 2 j := by
  change ∀ j : Fin 42, computedJacobianRow2 j = ![18, 1, 0, -2, 0, 2, 0, 1, 0, 4, 0, -5, 0, -1, 0, 4, 0, 2, 0, -2, 0, 6, 0, -3, 0, 6, 0, -1, 0, 4, 0, -6, 0, -3, 0, 4, 0, 0, 0, 1, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow3 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (1 : Fin 42) = j then (1) else 0) + (2) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (20 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (1 : Fin 42) = j then (2) else 0) + (2) * ((if (24 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (17 : Fin 42) = j then (0) else 0) + (1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (4 : Fin 42) = j then (2) else 0) + (2) * ((if (21 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (5 : Fin 42) = j then (-2) else 0) + (1) * ((if (13 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (1) else 0) + (1) * ((if (5 : Fin 42) = j then (1) else 0) + (1) * ((if (21 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (1) else 0) + (1) * ((if (5 : Fin 42) = j then (1) else 0) + (1) * ((if (24 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (8 : Fin 42) = j then (1) else 0) + (-2) * ((if (21 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (9 : Fin 42) = j then (2) else 0) + (2) * ((if (16 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (9 : Fin 42) = j then (1) else 0) + (2) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (9 : Fin 42) = j then (-2) else 0) + (2) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (-4) else 0) + (0) * ((if (13 : Fin 42) = j then (2) else 0) + (-2) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (1) else 0) + (0) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (40 : Fin 42) = j then (1) else 0) + (2) * (0)) + (0)))))))))))))))))))

private theorem seed_dPhi_row3 : ∀ j, dPhi tinySeedZ 3 j = seedJacZ 3 j := by
  change ∀ j : Fin 42, computedJacobianRow3 j = ![2, -1, 0, 0, -2, 4, 0, 0, 1, 3, 0, 0, -5, -1, 0, 0, 4, 0, 0, 0, -2, -5, 0, 0, -3, 3, 0, 0, -1, -2, 0, 0, -6, -7, 0, 0, 4, 0, 0, 0, 1, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow4 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (1 : Fin 42) = j then (1) else 0) + (2) * ((if (18 : Fin 42) = j then (-1) else 0) + (-1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (2 : Fin 42) = j then (-1) else 0) + (2) * ((if (17 : Fin 42) = j then (-1) else 0) + (1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (18 : Fin 42) = j then (0) else 0) + (-1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (2 : Fin 42) = j then (2) else 0) + (2) * ((if (22 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (5 : Fin 42) = j then (2) else 0) + (1) * ((if (14 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (6 : Fin 42) = j then (2) else 0) + (-1) * ((if (13 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-1) else 0) + (1) * ((if (6 : Fin 42) = j then (1) else 0) + (-1) * ((if (22 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (18 : Fin 42) = j then (0) else 0) + (-1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (-4) else 0) + (0) * ((if (14 : Fin 42) = j then (2) else 0) + (-2) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (17 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (-1) else 0) + (0) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (37 : Fin 42) = j then (4) else 0) + (1) * ((if (41 : Fin 42) = j then (2) else 0) + (2) * ((if (41 : Fin 42) = j then (1) else 0) + (2) * (0)))) + (0)))))))))))))))))))

private theorem seed_dPhi_row4 : ∀ j, dPhi tinySeedZ 4 j = seedJacZ 4 j := by
  change ∀ j : Fin 42, computedJacobianRow4 j = ![-5, 1, -3, 0, 0, -2, -1, 0, 0, 0, -3, 0, 0, -1, 1, 0, 0, -2, -2, 0, 0, 0, -5, 0, 0, -1, 2, 0, 0, -2, -8, 0, 0, -4, 0, 0, 0, -4, 0, 0, 0, -4] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow5 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (1 : Fin 42) = j then (-1) else 0) + (2) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (1 : Fin 42) = j then (2) else 0) + (2) * ((if (19 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (2 : Fin 42) = j then (1) else 0) + (2) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (19 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (2) else 0) + (0) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (3 : Fin 42) = j then (-1) else 0) + (-2) * ((if (17 : Fin 42) = j then (-1) else 0) + (1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (18 : Fin 42) = j then (0) else 0) + (-1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (3 : Fin 42) = j then (2) else 0) + (-2) * ((if (22 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (5 : Fin 42) = j then (-2) else 0) + (1) * ((if (14 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-1) else 0) + (1) * ((if (5 : Fin 42) = j then (-1) else 0) + (1) * ((if (15 : Fin 42) = j then (-1) else 0) + (1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (6 : Fin 42) = j then (-2) else 0) + (-1) * ((if (13 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (23 : Fin 42) = j then (1) else 0) + (0) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (7 : Fin 42) = j then (2) else 0) + (2) * ((if (13 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (7 : Fin 42) = j then (1) else 0) + (2) * ((if (22 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (18 : Fin 42) = j then (0) else 0) + (-1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (19 : Fin 42) = j then (0) else 0) + (-2) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (2) else 0) + (0) * ((if (15 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (17 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (-2) else 0) + (0) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (-4) else 0) + (0) * ((if (14 : Fin 42) = j then (2) else 0) + (-2) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (17 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (-1) else 0) + (0) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + (0))))))))))))))))))))))))))))))))))))

private theorem seed_dPhi_row5 : ∀ j, dPhi tinySeedZ 5 j = seedJacZ 5 j := by
  change ∀ j : Fin 42, computedJacobianRow5 j = ![9, 1, 1, -3, 0, 3, 2, -1, 0, 0, 4, -3, 0, 3, -1, 1, 0, 4, 2, -2, 0, 0, 6, -5, 0, 2, 6, 2, 0, 2, 4, -8, 0, 3, -3, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow6 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (1 : Fin 42) = j then (-1) else 0) + (2) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (1 : Fin 42) = j then (2) else 0) + (2) * ((if (20 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (2 : Fin 42) = j then (1) else 0) + (2) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (20 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (2 : Fin 42) = j then (2) else 0) + (2) * ((if (24 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (4 : Fin 42) = j then (-1) else 0) + (2) * ((if (17 : Fin 42) = j then (-1) else 0) + (1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (18 : Fin 42) = j then (0) else 0) + (-1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (4 : Fin 42) = j then (2) else 0) + (2) * ((if (22 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (5 : Fin 42) = j then (-2) else 0) + (1) * ((if (14 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-1) else 0) + (1) * ((if (5 : Fin 42) = j then (-1) else 0) + (1) * ((if (16 : Fin 42) = j then (-1) else 0) + (1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (1) else 0) + (1) * ((if (5 : Fin 42) = j then (1) else 0) + (1) * ((if (22 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (6 : Fin 42) = j then (-2) else 0) + (-1) * ((if (13 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-1) else 0) + (1) * ((if (6 : Fin 42) = j then (1) else 0) + (-1) * ((if (21 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-1) else 0) + (1) * ((if (6 : Fin 42) = j then (1) else 0) + (-1) * ((if (24 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (8 : Fin 42) = j then (2) else 0) + (-2) * ((if (13 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (8 : Fin 42) = j then (1) else 0) + (-2) * ((if (22 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (9 : Fin 42) = j then (-1) else 0) + (2) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (20 : Fin 42) = j then (0) else 0) + (-2) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (2) else 0) + (0) * ((if (16 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (1) else 0) + (0) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (-2) else 0) + (0) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (-4) else 0) + (0) * ((if (14 : Fin 42) = j then (2) else 0) + (-2) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (17 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (-1) else 0) + (0) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + (0))))))))))))))))))))))))))))))))))))

private theorem seed_dPhi_row6 : ∀ j, dPhi tinySeedZ 6 j = seedJacZ 6 j := by
  change ∀ j : Fin 42, computedJacobianRow6 j = ![-2, 1, -1, 0, -3, 4, 4, 0, -1, 1, 3, 0, -3, -1, -1, 0, 1, 0, 0, 0, -2, -1, -5, 0, -5, -3, 3, 0, 2, -4, -2, 0, -8, -9, -7, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow7 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (1 : Fin 42) = j then (-2) else 0) + (2) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (3 : Fin 42) = j then (1) else 0) + (-2) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (19 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (23 : Fin 42) = j then (2) else 0) + (0) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (1) else 0) + (1) * ((if (5 : Fin 42) = j then (1) else 0) + (1) * ((if (15 : Fin 42) = j then (1) else 0) + (1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (7 : Fin 42) = j then (-2) else 0) + (2) * ((if (13 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (1) else 0) + (0) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (19 : Fin 42) = j then (0) else 0) + (-2) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (2) else 0) + (0) * ((if (15 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (17 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (-2) else 0) + (0) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + (0))))))))))))))))))

private theorem seed_dPhi_row7 : ∀ j, dPhi tinySeedZ 7 j = seedJacZ 7 j := by
  change ∀ j : Fin 42, computedJacobianRow7 j = ![-3, -2, 0, 1, 0, -1, 0, 2, 0, 0, 0, 4, 0, -2, 0, -1, 0, -2, 0, 2, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 4, 0, 2, 0, -3, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow8 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (1 : Fin 42) = j then (-2) else 0) + (2) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (1 : Fin 42) = j then (-2) else 0) + (2) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (3 : Fin 42) = j then (1) else 0) + (-2) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (20 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (3 : Fin 42) = j then (2) else 0) + (-2) * ((if (24 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (4 : Fin 42) = j then (1) else 0) + (2) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (19 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (2) else 0) + (0) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (1) else 0) + (1) * ((if (5 : Fin 42) = j then (1) else 0) + (1) * ((if (15 : Fin 42) = j then (1) else 0) + (1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (1) else 0) + (1) * ((if (5 : Fin 42) = j then (1) else 0) + (1) * ((if (16 : Fin 42) = j then (1) else 0) + (1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (23 : Fin 42) = j then (1) else 0) + (0) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (5 : Fin 42) = j then (0) else 0) + (1) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (7 : Fin 42) = j then (-2) else 0) + (2) * ((if (13 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (7 : Fin 42) = j then (1) else 0) + (2) * ((if (21 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (7 : Fin 42) = j then (1) else 0) + (2) * ((if (24 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (8 : Fin 42) = j then (-2) else 0) + (-2) * ((if (13 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (23 : Fin 42) = j then (1) else 0) + (0) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (9 : Fin 42) = j then (-2) else 0) + (2) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (20 : Fin 42) = j then (0) else 0) + (-2) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (2) else 0) + (0) * ((if (16 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (1) else 0) + (0) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (-2) else 0) + (0) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (2) else 0) + (0) * ((if (15 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (17 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (-2) else 0) + (0) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0)) + (0)))))))))))))))))))))))))))))))))))))

private theorem seed_dPhi_row8 : ∀ j, dPhi tinySeedZ 8 j = seedJacZ 8 j := by
  change ∀ j : Fin 42, computedJacobianRow8 j = ![2, -4, 0, -1, 1, -2, 0, 4, 2, 2, 0, 3, 4, 0, 0, -1, -1, 0, 0, 0, 2, 2, 0, -5, 6, 2, 0, 3, 6, 2, 0, -2, 4, 1, 0, -7, -3, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow9 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (1 : Fin 42) = j then (-2) else 0) + (2) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (1 : Fin 42) = j then (0) else 0) + (2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (4 : Fin 42) = j then (1) else 0) + (2) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (20 : Fin 42) = j then (0) else 0) + (-2) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (21 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (4 : Fin 42) = j then (2) else 0) + (2) * ((if (24 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (1) else 0) + (1) * ((if (5 : Fin 42) = j then (1) else 0) + (1) * ((if (16 : Fin 42) = j then (1) else 0) + (1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (1) else 0) + (1) * ((if (5 : Fin 42) = j then (1) else 0) + (1) * ((if (24 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (8 : Fin 42) = j then (-2) else 0) + (-2) * ((if (13 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (33 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (8 : Fin 42) = j then (1) else 0) + (-2) * ((if (21 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (8 : Fin 42) = j then (1) else 0) + (-2) * ((if (24 : Fin 42) = j then (1) else 0) + (1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (9 : Fin 42) = j then (0) else 0) + (2) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (9 : Fin 42) = j then (-2) else 0) + (2) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (13 : Fin 42) = j then (0) else 0) + (-2) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (2) else 0) + (0) * ((if (16 : Fin 42) = j then (2) else 0) + (1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (1) else 0) + (0) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (-2) else 0) + (0) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0))))) + (0))))))))))))))))))

private theorem seed_dPhi_row9 : ∀ j, dPhi tinySeedZ 9 j = seedJacZ 9 j := by
  change ∀ j : Fin 42, computedJacobianRow9 j = ![-10, -2, 0, 0, -1, 0, 0, 0, 4, 2, 0, 0, 3, 2, 0, 0, -1, 2, 0, 0, 0, -2, 0, 0, -5, -2, 0, 0, 3, -2, 0, 0, -2, -2, 0, 0, -7, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow10 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (2 : Fin 42) = j then (1) else 0) + (2) * ((if (18 : Fin 42) = j then (-1) else 0) + (-1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (6 : Fin 42) = j then (2) else 0) + (-1) * ((if (14 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (18 : Fin 42) = j then (0) else 0) + (-1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (38 : Fin 42) = j then (4) else 0) + (2) * ((if (41 : Fin 42) = j then (2) else 0) + (2) * ((if (41 : Fin 42) = j then (1) else 0) + (2) * (0)))) + (0)))))))

private theorem seed_dPhi_row10 : ∀ j, dPhi tinySeedZ 10 j = seedJacZ 10 j := by
  change ∀ j : Fin 42, computedJacobianRow10 j = ![4, 0, 1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, -4, 0, 0, 0, -4, 0, 0, -8] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow11 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (2 : Fin 42) = j then (-1) else 0) + (2) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (2 : Fin 42) = j then (2) else 0) + (2) * ((if (19 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (3 : Fin 42) = j then (1) else 0) + (-2) * ((if (18 : Fin 42) = j then (-1) else 0) + (-1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (6 : Fin 42) = j then (-2) else 0) + (-1) * ((if (14 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (1) else 0) + (1) * ((if (6 : Fin 42) = j then (-1) else 0) + (-1) * ((if (15 : Fin 42) = j then (-1) else 0) + (1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (7 : Fin 42) = j then (2) else 0) + (2) * ((if (14 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (18 : Fin 42) = j then (0) else 0) + (-1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (19 : Fin 42) = j then (0) else 0) + (-2) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (18 : Fin 42) = j then (0) else 0) + (-1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (39 : Fin 42) = j then (4) else 0) + (-1) * ((if (41 : Fin 42) = j then (2) else 0) + (2) * ((if (41 : Fin 42) = j then (1) else 0) + (2) * (0)))) + (0)))))))))))))))))))

private theorem seed_dPhi_row11 : ∀ j, dPhi tinySeedZ 11 j = seedJacZ 11 j := by
  change ∀ j : Fin 42, computedJacobianRow11 j = ![-7, 0, 1, 1, 0, 0, 3, -2, 0, 0, 0, 0, 0, 0, 3, -1, 0, 0, 4, -2, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 2, -2, 0, 0, 3, -4, 0, 0, 0, -4, 0, 4] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow12 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (2 : Fin 42) = j then (-1) else 0) + (2) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (2 : Fin 42) = j then (2) else 0) + (2) * ((if (20 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (4 : Fin 42) = j then (1) else 0) + (2) * ((if (18 : Fin 42) = j then (-1) else 0) + (-1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (6 : Fin 42) = j then (-2) else 0) + (-1) * ((if (14 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (1) else 0) + (1) * ((if (6 : Fin 42) = j then (-1) else 0) + (-1) * ((if (16 : Fin 42) = j then (-1) else 0) + (1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-1) else 0) + (1) * ((if (6 : Fin 42) = j then (1) else 0) + (-1) * ((if (22 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (8 : Fin 42) = j then (2) else 0) + (-2) * ((if (14 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (-1) else 0) + (0) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (20 : Fin 42) = j then (0) else 0) + (-2) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (18 : Fin 42) = j then (0) else 0) + (-1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (40 : Fin 42) = j then (4) else 0) + (2) * ((if (41 : Fin 42) = j then (2) else 0) + (2) * ((if (41 : Fin 42) = j then (1) else 0) + (2) * (0)))) + (0)))))))))))))))))))

private theorem seed_dPhi_row12 : ∀ j, dPhi tinySeedZ 12 j = seedJacZ 12 j := by
  change ∀ j : Fin 42, computedJacobianRow12 j = ![4, 0, 1, 0, 1, 0, 4, 0, -2, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, -2, 0, -1, 0, 0, 0, -3, 0, -1, 0, -4, 0, -2, 0, -9, 0, -4, 0, 0, 0, -4, -8] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow13 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (2 : Fin 42) = j then (-2) else 0) + (2) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (3 : Fin 42) = j then (-1) else 0) + (-2) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (3 : Fin 42) = j then (2) else 0) + (-2) * ((if (19 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-1) else 0) + (1) * ((if (6 : Fin 42) = j then (1) else 0) + (-1) * ((if (15 : Fin 42) = j then (1) else 0) + (1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (7 : Fin 42) = j then (-2) else 0) + (2) * ((if (14 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (7 : Fin 42) = j then (-1) else 0) + (2) * ((if (15 : Fin 42) = j then (-1) else 0) + (1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (19 : Fin 42) = j then (0) else 0) + (-2) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (18 : Fin 42) = j then (0) else 0) + (-1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (19 : Fin 42) = j then (0) else 0) + (-2) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + (0))))))))))))))))))

private theorem seed_dPhi_row13 : ∀ j, dPhi tinySeedZ 13 j = seedJacZ 13 j := by
  change ∀ j : Fin 42, computedJacobianRow13 j = ![1, 0, -2, 1, 0, 0, -1, 3, 0, 0, 0, 0, 0, 0, -2, 3, 0, 0, -2, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow14 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (2 : Fin 42) = j then (-2) else 0) + (2) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (2 : Fin 42) = j then (-2) else 0) + (2) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (3 : Fin 42) = j then (-1) else 0) + (-2) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (3 : Fin 42) = j then (2) else 0) + (-2) * ((if (20 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (4 : Fin 42) = j then (-1) else 0) + (2) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (4 : Fin 42) = j then (2) else 0) + (2) * ((if (19 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-1) else 0) + (1) * ((if (6 : Fin 42) = j then (1) else 0) + (-1) * ((if (15 : Fin 42) = j then (1) else 0) + (1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-1) else 0) + (1) * ((if (6 : Fin 42) = j then (1) else 0) + (-1) * ((if (16 : Fin 42) = j then (1) else 0) + (1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (23 : Fin 42) = j then (1) else 0) + (0) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (6 : Fin 42) = j then (0) else 0) + (-1) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (7 : Fin 42) = j then (-2) else 0) + (2) * ((if (14 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (7 : Fin 42) = j then (-1) else 0) + (2) * ((if (16 : Fin 42) = j then (-1) else 0) + (1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (7 : Fin 42) = j then (1) else 0) + (2) * ((if (22 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (8 : Fin 42) = j then (-2) else 0) + (-2) * ((if (14 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (8 : Fin 42) = j then (-1) else 0) + (-2) * ((if (15 : Fin 42) = j then (-1) else 0) + (1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (-2) else 0) + (0) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (20 : Fin 42) = j then (0) else 0) + (-2) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (-1) else 0) + (0) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (20 : Fin 42) = j then (0) else 0) + (-2) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (18 : Fin 42) = j then (0) else 0) + (-1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (19 : Fin 42) = j then (0) else 0) + (-2) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0)) + (0)))))))))))))))))))))))))))))))))))))

private theorem seed_dPhi_row14 : ∀ j, dPhi tinySeedZ 14 j = seedJacZ 14 j := by
  change ∀ j : Fin 42, computedJacobianRow14 j = ![-4, 0, -4, 1, 1, 0, -2, 4, 3, 0, 2, 1, 0, 0, 0, -1, 3, 0, 0, 0, 4, 0, 2, -1, 0, 0, 2, -3, 2, 0, 2, -4, 2, 0, 1, -9, 3, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow15 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (2 : Fin 42) = j then (-2) else 0) + (2) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (2 : Fin 42) = j then (0) else 0) + (2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (4 : Fin 42) = j then (-1) else 0) + (2) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (4 : Fin 42) = j then (2) else 0) + (2) * ((if (20 : Fin 42) = j then (-1) else 0) + (-2) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (22 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-1) else 0) + (1) * ((if (6 : Fin 42) = j then (1) else 0) + (-1) * ((if (16 : Fin 42) = j then (1) else 0) + (1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-1) else 0) + (1) * ((if (6 : Fin 42) = j then (1) else 0) + (-1) * ((if (24 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (8 : Fin 42) = j then (-2) else 0) + (-2) * ((if (14 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (8 : Fin 42) = j then (-1) else 0) + (-2) * ((if (16 : Fin 42) = j then (-1) else 0) + (1) * ((if (34 : Fin 42) = j then (1) else 0) + (-1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (8 : Fin 42) = j then (1) else 0) + (-2) * ((if (22 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (0) else 0) + (0) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (10 : Fin 42) = j then (-2) else 0) + (0) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (14 : Fin 42) = j then (0) else 0) + (-2) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (-1) else 0) + (0) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (20 : Fin 42) = j then (0) else 0) + (-2) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0))))) + (0))))))))))))))))))

private theorem seed_dPhi_row15 : ∀ j, dPhi tinySeedZ 15 j = seedJacZ 15 j := by
  change ∀ j : Fin 42, computedJacobianRow15 j = ![-10, 0, -2, 0, 1, 0, 0, 0, 4, 0, 2, 0, 1, 0, 2, 0, -1, 0, 2, 0, 0, 0, -2, 0, -1, 0, -2, 0, -3, 0, -2, 0, -4, 0, -2, 0, -9, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow16 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (3 : Fin 42) = j then (-2) else 0) + (-2) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (7 : Fin 42) = j then (1) else 0) + (2) * ((if (15 : Fin 42) = j then (1) else 0) + (1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (19 : Fin 42) = j then (0) else 0) + (-2) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + (0))))))

private theorem seed_dPhi_row16 : ∀ j, dPhi tinySeedZ 16 j = seedJacZ 16 j := by
  change ∀ j : Fin 42, computedJacobianRow16 j = ![2, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow17 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (3 : Fin 42) = j then (-2) else 0) + (-2) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (3 : Fin 42) = j then (-2) else 0) + (-2) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (4 : Fin 42) = j then (-2) else 0) + (2) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (7 : Fin 42) = j then (1) else 0) + (2) * ((if (15 : Fin 42) = j then (1) else 0) + (1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (7 : Fin 42) = j then (1) else 0) + (2) * ((if (16 : Fin 42) = j then (1) else 0) + (1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (1) else 0) + (0) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (7 : Fin 42) = j then (0) else 0) + (2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (8 : Fin 42) = j then (1) else 0) + (-2) * ((if (15 : Fin 42) = j then (1) else 0) + (1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (-2) else 0) + (0) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (20 : Fin 42) = j then (0) else 0) + (-2) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (19 : Fin 42) = j then (0) else 0) + (-2) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0)) + (0)))))))))))))))))))

private theorem seed_dPhi_row17 : ∀ j, dPhi tinySeedZ 17 j = seedJacZ 17 j := by
  change ∀ j : Fin 42, computedJacobianRow17 j = ![2, 0, 0, -4, -2, 0, 0, -2, -1, 0, 0, 2, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow18 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (4) else 0) + (1) * ((if (3 : Fin 42) = j then (-2) else 0) + (-2) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (3 : Fin 42) = j then (0) else 0) + (-2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (4 : Fin 42) = j then (-2) else 0) + (2) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (4 : Fin 42) = j then (-2) else 0) + (2) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (23 : Fin 42) = j then (0) else 0) + (0) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (7 : Fin 42) = j then (1) else 0) + (2) * ((if (16 : Fin 42) = j then (1) else 0) + (1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (2) else 0) + (1) * ((if (7 : Fin 42) = j then (1) else 0) + (2) * ((if (24 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (8 : Fin 42) = j then (1) else 0) + (-2) * ((if (15 : Fin 42) = j then (1) else 0) + (1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (8 : Fin 42) = j then (1) else 0) + (-2) * ((if (16 : Fin 42) = j then (1) else 0) + (1) * ((if (35 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (23 : Fin 42) = j then (1) else 0) + (0) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (8 : Fin 42) = j then (0) else 0) + (-2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (0) else 0) + (0) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (11 : Fin 42) = j then (-2) else 0) + (0) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (15 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (-2) else 0) + (0) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (20 : Fin 42) = j then (0) else 0) + (-2) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0)) + (0)))))))))))))))))))

private theorem seed_dPhi_row18 : ∀ j, dPhi tinySeedZ 18 j = seedJacZ 18 j := by
  change ∀ j : Fin 42, computedJacobianRow18 j = ![0, 0, 0, -2, -4, 0, 0, 0, -2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, -2, 2, 0, 0, -2, 2, 0, 0, -2, 2, 0, 0, -2, 1, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow19 (j : Fin 42) : ℤ :=
  (1) * ((if (0 : Fin 42) = j then (-4) else 0) + (1) * ((if (4 : Fin 42) = j then (-2) else 0) + (2) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (4 : Fin 42) = j then (0) else 0) + (2) * ((if (24 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (8 : Fin 42) = j then (1) else 0) + (-2) * ((if (16 : Fin 42) = j then (1) else 0) + (1) * ((if (36 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (-2) else 0) + (1) * ((if (8 : Fin 42) = j then (1) else 0) + (-2) * ((if (24 : Fin 42) = j then (1) else 0) + (1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + ((1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (0) else 0) + (0) * ((if (16 : Fin 42) = j then (0) else 0) + (1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0))))) + ((-1) * ((if (0 : Fin 42) = j then (0) else 0) + (1) * ((if (12 : Fin 42) = j then (-2) else 0) + (0) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0))))) + (0))))))

private theorem seed_dPhi_row19 : ∀ j, dPhi tinySeedZ 19 j = seedJacZ 19 j := by
  change ∀ j : Fin 42, computedJacobianRow19 j = ![-4, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow20 (j : Fin 42) : ℤ :=
  (1) * ((if (1 : Fin 42) = j then (1) else 0) + (2) * (0)) + ((-4) * ((if (37 : Fin 42) = j then (1) else 0) + (1) * (0)) + (0))

private theorem seed_dPhi_row20 : ∀ j, dPhi tinySeedZ 20 j = seedJacZ 20 j := by
  change ∀ j : Fin 42, computedJacobianRow20 j = ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow21 (j : Fin 42) : ℤ :=
  (1) * ((if (2 : Fin 42) = j then (1) else 0) + (2) * (0)) + ((-4) * ((if (38 : Fin 42) = j then (1) else 0) + (2) * (0)) + (0))

private theorem seed_dPhi_row21 : ∀ j, dPhi tinySeedZ 21 j = seedJacZ 21 j := by
  change ∀ j : Fin 42, computedJacobianRow21 j = ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow22 (j : Fin 42) : ℤ :=
  (1) * ((if (3 : Fin 42) = j then (1) else 0) + (-2) * (0)) + ((-4) * ((if (39 : Fin 42) = j then (1) else 0) + (-1) * (0)) + (0))

private theorem seed_dPhi_row22 : ∀ j, dPhi tinySeedZ 22 j = seedJacZ 22 j := by
  change ∀ j : Fin 42, computedJacobianRow22 j = ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow23 (j : Fin 42) : ℤ :=
  (1) * ((if (4 : Fin 42) = j then (1) else 0) + (2) * (0)) + ((-4) * ((if (40 : Fin 42) = j then (1) else 0) + (2) * (0)) + (0))

private theorem seed_dPhi_row23 : ∀ j, dPhi tinySeedZ 23 j = seedJacZ 23 j := by
  change ∀ j : Fin 42, computedJacobianRow23 j = ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow24 (j : Fin 42) : ℤ :=
  (1) * ((if (17 : Fin 42) = j then (1) else 0) + (1) * (0)) + ((4) * ((if (37 : Fin 42) = j then (4) else 0) + (1) * ((if (41 : Fin 42) = j then (2) else 0) + (2) * ((if (41 : Fin 42) = j then (1) else 0) + (2) * (0)))) + (0))

private theorem seed_dPhi_row24 : ∀ j, dPhi tinySeedZ 24 j = seedJacZ 24 j := by
  change ∀ j : Fin 42, computedJacobianRow24 j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 16] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow25 (j : Fin 42) : ℤ :=
  (1) * ((if (18 : Fin 42) = j then (1) else 0) + (-1) * (0)) + ((4) * ((if (38 : Fin 42) = j then (4) else 0) + (2) * ((if (41 : Fin 42) = j then (2) else 0) + (2) * ((if (41 : Fin 42) = j then (1) else 0) + (2) * (0)))) + (0))

private theorem seed_dPhi_row25 : ∀ j, dPhi tinySeedZ 25 j = seedJacZ 25 j := by
  change ∀ j : Fin 42, computedJacobianRow25 j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 32] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow26 (j : Fin 42) : ℤ :=
  (1) * ((if (19 : Fin 42) = j then (1) else 0) + (-2) * (0)) + ((4) * ((if (39 : Fin 42) = j then (4) else 0) + (-1) * ((if (41 : Fin 42) = j then (2) else 0) + (2) * ((if (41 : Fin 42) = j then (1) else 0) + (2) * (0)))) + (0))

private theorem seed_dPhi_row26 : ∀ j, dPhi tinySeedZ 26 j = seedJacZ 26 j := by
  change ∀ j : Fin 42, computedJacobianRow26 j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, -16] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow27 (j : Fin 42) : ℤ :=
  (1) * ((if (20 : Fin 42) = j then (1) else 0) + (-2) * (0)) + ((4) * ((if (40 : Fin 42) = j then (4) else 0) + (2) * ((if (41 : Fin 42) = j then (2) else 0) + (2) * ((if (41 : Fin 42) = j then (1) else 0) + (2) * (0)))) + (0))

private theorem seed_dPhi_row27 : ∀ j, dPhi tinySeedZ 27 j = seedJacZ 27 j := by
  change ∀ j : Fin 42, computedJacobianRow27 j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 32] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow28 (j : Fin 42) : ℤ :=
  (1) * ((if (5 : Fin 42) = j then (1) else 0) + (1) * (0)) + ((1) * ((if (13 : Fin 42) = j then (1) else 0) + (-2) * (0)) + (0))

private theorem seed_dPhi_row28 : ∀ j, dPhi tinySeedZ 28 j = seedJacZ 28 j := by
  change ∀ j : Fin 42, computedJacobianRow28 j = ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow29 (j : Fin 42) : ℤ :=
  (1) * ((if (6 : Fin 42) = j then (1) else 0) + (-1) * (0)) + ((1) * ((if (14 : Fin 42) = j then (1) else 0) + (-2) * (0)) + (0))

private theorem seed_dPhi_row29 : ∀ j, dPhi tinySeedZ 29 j = seedJacZ 29 j := by
  change ∀ j : Fin 42, computedJacobianRow29 j = ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow30 (j : Fin 42) : ℤ :=
  (1) * ((if (7 : Fin 42) = j then (1) else 0) + (2) * (0)) + ((1) * ((if (15 : Fin 42) = j then (1) else 0) + (1) * (0)) + (0))

private theorem seed_dPhi_row30 : ∀ j, dPhi tinySeedZ 30 j = seedJacZ 30 j := by
  change ∀ j : Fin 42, computedJacobianRow30 j = ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow31 (j : Fin 42) : ℤ :=
  (1) * ((if (8 : Fin 42) = j then (1) else 0) + (-2) * (0)) + ((1) * ((if (16 : Fin 42) = j then (1) else 0) + (1) * (0)) + (0))

private theorem seed_dPhi_row31 : ∀ j, dPhi tinySeedZ 31 j = seedJacZ 31 j := by
  change ∀ j : Fin 42, computedJacobianRow31 j = ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow32 (j : Fin 42) : ℤ :=
  (1) * ((if (9 : Fin 42) = j then (1) else 0) + (2) * (0)) + ((1) * ((if (25 : Fin 42) = j then (1) else 0) + (1) * (0)) + (0))

private theorem seed_dPhi_row32 : ∀ j, dPhi tinySeedZ 32 j = seedJacZ 32 j := by
  change ∀ j : Fin 42, computedJacobianRow32 j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow33 (j : Fin 42) : ℤ :=
  (1) * ((if (10 : Fin 42) = j then (1) else 0) + (0) * (0)) + ((1) * ((if (26 : Fin 42) = j then (1) else 0) + (0) * (0)) + (0))

private theorem seed_dPhi_row33 : ∀ j, dPhi tinySeedZ 33 j = seedJacZ 33 j := by
  change ∀ j : Fin 42, computedJacobianRow33 j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow34 (j : Fin 42) : ℤ :=
  (1) * ((if (11 : Fin 42) = j then (1) else 0) + (0) * (0)) + ((1) * ((if (27 : Fin 42) = j then (1) else 0) + (0) * (0)) + (0))

private theorem seed_dPhi_row34 : ∀ j, dPhi tinySeedZ 34 j = seedJacZ 34 j := by
  change ∀ j : Fin 42, computedJacobianRow34 j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow35 (j : Fin 42) : ℤ :=
  (1) * ((if (12 : Fin 42) = j then (1) else 0) + (0) * (0)) + ((1) * ((if (28 : Fin 42) = j then (1) else 0) + (1) * (0)) + (0))

private theorem seed_dPhi_row35 : ∀ j, dPhi tinySeedZ 35 j = seedJacZ 35 j := by
  change ∀ j : Fin 42, computedJacobianRow35 j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow36 (j : Fin 42) : ℤ :=
  (1) * ((if (21 : Fin 42) = j then (1) else 0) + (1) * (0)) + ((1) * ((if (29 : Fin 42) = j then (1) else 0) + (2) * (0)) + (0))

private theorem seed_dPhi_row36 : ∀ j, dPhi tinySeedZ 36 j = seedJacZ 36 j := by
  change ∀ j : Fin 42, computedJacobianRow36 j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow37 (j : Fin 42) : ℤ :=
  (1) * ((if (22 : Fin 42) = j then (1) else 0) + (1) * (0)) + ((1) * ((if (30 : Fin 42) = j then (1) else 0) + (0) * (0)) + (0))

private theorem seed_dPhi_row37 : ∀ j, dPhi tinySeedZ 37 j = seedJacZ 37 j := by
  change ∀ j : Fin 42, computedJacobianRow37 j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow38 (j : Fin 42) : ℤ :=
  (1) * ((if (23 : Fin 42) = j then (1) else 0) + (0) * (0)) + ((1) * ((if (31 : Fin 42) = j then (1) else 0) + (0) * (0)) + (0))

private theorem seed_dPhi_row38 : ∀ j, dPhi tinySeedZ 38 j = seedJacZ 38 j := by
  change ∀ j : Fin 42, computedJacobianRow38 j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private noncomputable def computedJacobianRow39 (j : Fin 42) : ℤ :=
  (1) * ((if (24 : Fin 42) = j then (1) else 0) + (1) * (0)) + ((1) * ((if (32 : Fin 42) = j then (1) else 0) + (0) * (0)) + (0))

private theorem seed_dPhi_row39 : ∀ j, dPhi tinySeedZ 39 j = seedJacZ 39 j := by
  change ∀ j : Fin 42, computedJacobianRow39 j = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] j
  apply of_fin_all
  decide +kernel

private theorem seed_dPhi_entries : ∀ i j, dPhi tinySeedZ i j = seedJacZ i j := by
  intro i j
  fin_cases i
  · exact seed_dPhi_row0 j
  · exact seed_dPhi_row1 j
  · exact seed_dPhi_row2 j
  · exact seed_dPhi_row3 j
  · exact seed_dPhi_row4 j
  · exact seed_dPhi_row5 j
  · exact seed_dPhi_row6 j
  · exact seed_dPhi_row7 j
  · exact seed_dPhi_row8 j
  · exact seed_dPhi_row9 j
  · exact seed_dPhi_row10 j
  · exact seed_dPhi_row11 j
  · exact seed_dPhi_row12 j
  · exact seed_dPhi_row13 j
  · exact seed_dPhi_row14 j
  · exact seed_dPhi_row15 j
  · exact seed_dPhi_row16 j
  · exact seed_dPhi_row17 j
  · exact seed_dPhi_row18 j
  · exact seed_dPhi_row19 j
  · exact seed_dPhi_row20 j
  · exact seed_dPhi_row21 j
  · exact seed_dPhi_row22 j
  · exact seed_dPhi_row23 j
  · exact seed_dPhi_row24 j
  · exact seed_dPhi_row25 j
  · exact seed_dPhi_row26 j
  · exact seed_dPhi_row27 j
  · exact seed_dPhi_row28 j
  · exact seed_dPhi_row29 j
  · exact seed_dPhi_row30 j
  · exact seed_dPhi_row31 j
  · exact seed_dPhi_row32 j
  · exact seed_dPhi_row33 j
  · exact seed_dPhi_row34 j
  · exact seed_dPhi_row35 j
  · exact seed_dPhi_row36 j
  · exact seed_dPhi_row37 j
  · exact seed_dPhi_row38 j
  · exact seed_dPhi_row39 j

private theorem sum40 (f : Fin 40 → ℤ) : (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + (f 24 + (f 25 + (f 26 + (f 27 + (f 28 + (f 29 + (f 30 + (f 31 + (f 32 + (f 33 + (f 34 + (f 35 + (f 36 + (f 37 + (f 38 + (f 39))))))))))))))))))))))))))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem seedJacZ_inv_row0 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 0 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 0 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((-13) * (inverseRow0.getD k.val 0) + ((-2) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((1) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((-5) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((4) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((-2) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((-3) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((-1) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((-6) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((4) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((1) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row1 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 1 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 1 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((-18) * (inverseRow0.getD k.val 0) + ((-3) * (inverseRow1.getD k.val 0) + ((-2) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((-1) * (inverseRow5.getD k.val 0) + ((1) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((-3) * (inverseRow9.getD k.val 0) + ((-5) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((1) * (inverseRow13.getD k.val 0) + ((4) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((-2) * (inverseRow17.getD k.val 0) + ((-2) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((-5) * (inverseRow21.getD k.val 0) + ((-3) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((2) * (inverseRow25.getD k.val 0) + ((-1) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((-8) * (inverseRow29.getD k.val 0) + ((-6) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((4) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((1) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row2 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 2 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 2 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((18) * (inverseRow0.getD k.val 0) + ((1) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((-2) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((2) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((1) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((4) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((-5) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((-1) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((4) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((2) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((-2) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((6) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((-3) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((6) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((-1) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((4) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((-6) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((-3) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((4) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((1) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row3 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 3 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 3 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((2) * (inverseRow0.getD k.val 0) + ((-1) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((-2) * (inverseRow4.getD k.val 0) + ((4) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((1) * (inverseRow8.getD k.val 0) + ((3) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((-5) * (inverseRow12.getD k.val 0) + ((-1) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((4) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((-2) * (inverseRow20.getD k.val 0) + ((-5) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((-3) * (inverseRow24.getD k.val 0) + ((3) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((-1) * (inverseRow28.getD k.val 0) + ((-2) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((-6) * (inverseRow32.getD k.val 0) + ((-7) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((4) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row4 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 4 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 4 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((-5) * (inverseRow0.getD k.val 0) + ((1) * (inverseRow1.getD k.val 0) + ((-3) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((-2) * (inverseRow5.getD k.val 0) + ((-1) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((-3) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((-1) * (inverseRow13.getD k.val 0) + ((1) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((-2) * (inverseRow17.getD k.val 0) + ((-2) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((-5) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((-1) * (inverseRow25.getD k.val 0) + ((2) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((-2) * (inverseRow29.getD k.val 0) + ((-8) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((-4) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((-4) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row5 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 5 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 5 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((9) * (inverseRow0.getD k.val 0) + ((1) * (inverseRow1.getD k.val 0) + ((1) * (inverseRow2.getD k.val 0) + ((-3) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((3) * (inverseRow5.getD k.val 0) + ((2) * (inverseRow6.getD k.val 0) + ((-1) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((4) * (inverseRow10.getD k.val 0) + ((-3) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((3) * (inverseRow13.getD k.val 0) + ((-1) * (inverseRow14.getD k.val 0) + ((1) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((4) * (inverseRow17.getD k.val 0) + ((2) * (inverseRow18.getD k.val 0) + ((-2) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((6) * (inverseRow22.getD k.val 0) + ((-5) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((2) * (inverseRow25.getD k.val 0) + ((6) * (inverseRow26.getD k.val 0) + ((2) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((2) * (inverseRow29.getD k.val 0) + ((4) * (inverseRow30.getD k.val 0) + ((-8) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((3) * (inverseRow33.getD k.val 0) + ((-3) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row6 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 6 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 6 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((-2) * (inverseRow0.getD k.val 0) + ((1) * (inverseRow1.getD k.val 0) + ((-1) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((-3) * (inverseRow4.getD k.val 0) + ((4) * (inverseRow5.getD k.val 0) + ((4) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((-1) * (inverseRow8.getD k.val 0) + ((1) * (inverseRow9.getD k.val 0) + ((3) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((-3) * (inverseRow12.getD k.val 0) + ((-1) * (inverseRow13.getD k.val 0) + ((-1) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((1) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((-2) * (inverseRow20.getD k.val 0) + ((-1) * (inverseRow21.getD k.val 0) + ((-5) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((-5) * (inverseRow24.getD k.val 0) + ((-3) * (inverseRow25.getD k.val 0) + ((3) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((2) * (inverseRow28.getD k.val 0) + ((-4) * (inverseRow29.getD k.val 0) + ((-2) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((-8) * (inverseRow32.getD k.val 0) + ((-9) * (inverseRow33.getD k.val 0) + ((-7) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row7 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 7 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 7 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((-3) * (inverseRow0.getD k.val 0) + ((-2) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((1) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((-1) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((2) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((4) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((-2) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((-1) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((-2) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((2) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((6) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((6) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((4) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((2) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((-3) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row8 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 8 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 8 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((2) * (inverseRow0.getD k.val 0) + ((-4) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((-1) * (inverseRow3.getD k.val 0) + ((1) * (inverseRow4.getD k.val 0) + ((-2) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((4) * (inverseRow7.getD k.val 0) + ((2) * (inverseRow8.getD k.val 0) + ((2) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((3) * (inverseRow11.getD k.val 0) + ((4) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((-1) * (inverseRow15.getD k.val 0) + ((-1) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((2) * (inverseRow20.getD k.val 0) + ((2) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((-5) * (inverseRow23.getD k.val 0) + ((6) * (inverseRow24.getD k.val 0) + ((2) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((3) * (inverseRow27.getD k.val 0) + ((6) * (inverseRow28.getD k.val 0) + ((2) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((-2) * (inverseRow31.getD k.val 0) + ((4) * (inverseRow32.getD k.val 0) + ((1) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((-7) * (inverseRow35.getD k.val 0) + ((-3) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row9 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 9 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 9 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((-10) * (inverseRow0.getD k.val 0) + ((-2) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((-1) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((4) * (inverseRow8.getD k.val 0) + ((2) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((3) * (inverseRow12.getD k.val 0) + ((2) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((-1) * (inverseRow16.getD k.val 0) + ((2) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((-2) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((-5) * (inverseRow24.getD k.val 0) + ((-2) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((3) * (inverseRow28.getD k.val 0) + ((-2) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((-2) * (inverseRow32.getD k.val 0) + ((-2) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((-7) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row10 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 10 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 10 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((4) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((1) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((-2) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((-1) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((-2) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((-1) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((-2) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((-4) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((-4) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row11 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 11 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 11 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((-7) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((1) * (inverseRow2.getD k.val 0) + ((1) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((3) * (inverseRow6.getD k.val 0) + ((-2) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((3) * (inverseRow14.getD k.val 0) + ((-1) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((4) * (inverseRow18.getD k.val 0) + ((-2) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((2) * (inverseRow26.getD k.val 0) + ((-1) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((2) * (inverseRow30.getD k.val 0) + ((-2) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((3) * (inverseRow34.getD k.val 0) + ((-4) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((-4) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row12 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 12 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 12 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((4) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((1) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((1) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((4) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((-2) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((1) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((-1) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((-1) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((-2) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((-1) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((-3) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((-1) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((-4) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((-2) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((-9) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((-4) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row13 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 13 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 13 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((1) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((-2) * (inverseRow2.getD k.val 0) + ((1) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((-1) * (inverseRow6.getD k.val 0) + ((3) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((-2) * (inverseRow14.getD k.val 0) + ((3) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((-2) * (inverseRow18.getD k.val 0) + ((4) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((2) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((2) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((2) * (inverseRow34.getD k.val 0) + ((3) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row14 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 14 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 14 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((-4) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((-4) * (inverseRow2.getD k.val 0) + ((1) * (inverseRow3.getD k.val 0) + ((1) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((-2) * (inverseRow6.getD k.val 0) + ((4) * (inverseRow7.getD k.val 0) + ((3) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((2) * (inverseRow10.getD k.val 0) + ((1) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((-1) * (inverseRow15.getD k.val 0) + ((3) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((4) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((2) * (inverseRow22.getD k.val 0) + ((-1) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((2) * (inverseRow26.getD k.val 0) + ((-3) * (inverseRow27.getD k.val 0) + ((2) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((2) * (inverseRow30.getD k.val 0) + ((-4) * (inverseRow31.getD k.val 0) + ((2) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((1) * (inverseRow34.getD k.val 0) + ((-9) * (inverseRow35.getD k.val 0) + ((3) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row15 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 15 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 15 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((-10) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((-2) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((1) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((4) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((2) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((1) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((2) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((-1) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((2) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((-2) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((-1) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((-2) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((-3) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((-2) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((-4) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((-2) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((-9) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row16 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 16 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 16 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((2) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((-2) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((-1) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((-2) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((-2) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((2) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row17 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 17 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 17 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((2) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((-4) * (inverseRow3.getD k.val 0) + ((-2) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((-2) * (inverseRow7.getD k.val 0) + ((-1) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((2) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((-2) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((-2) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((2) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((2) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((2) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((1) * (inverseRow35.getD k.val 0) + ((2) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row18 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 18 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 18 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((-2) * (inverseRow3.getD k.val 0) + ((-4) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((-2) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((2) * (inverseRow11.getD k.val 0) + ((2) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((2) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((2) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((-2) * (inverseRow23.getD k.val 0) + ((2) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((-2) * (inverseRow27.getD k.val 0) + ((2) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((-2) * (inverseRow31.getD k.val 0) + ((2) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((-2) * (inverseRow35.getD k.val 0) + ((1) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row19 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 19 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 19 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((-4) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((-2) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((2) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((2) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((2) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((-2) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((-2) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((-2) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((-2) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row20 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 20 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 20 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((1) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((-4) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row21 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 21 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 21 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((1) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((-4) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row22 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 22 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 22 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((1) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((-4) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row23 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 23 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 23 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((1) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row24 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 24 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 24 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((1) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((16) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row25 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 25 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 25 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((1) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((16) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row26 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 26 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 26 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((1) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((16) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row27 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 27 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 27 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((1) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row28 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 28 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 28 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((1) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((1) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row29 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 29 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 29 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((1) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((1) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row30 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 30 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 30 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((1) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((1) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row31 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 31 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 31 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((1) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((1) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row32 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 32 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 32 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((1) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((1) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row33 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 33 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 33 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((1) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((1) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row34 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 34 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 34 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((1) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((1) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row35 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 35 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 35 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((1) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((1) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row36 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 36 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 36 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((1) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((1) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row37 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 37 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 37 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((1) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((1) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row38 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 38 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 38 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((1) * (inverseRow23.getD k.val 0) + ((0) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((1) * (inverseRow31.getD k.val 0) + ((0) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_inv_row39 : ∀ k : Fin 40,
    ((((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) *
      invM109) 39 k) = (1 : Matrix (Fin 40) (Fin 40) (ZMod 109)) 39 k := by
  rw [invM109, ← Matrix.map_mul]
  intro k
  simp only [Matrix.map_apply, Matrix.mul_apply, sum40]
  change (((0) * (inverseRow0.getD k.val 0) + ((0) * (inverseRow1.getD k.val 0) + ((0) * (inverseRow2.getD k.val 0) + ((0) * (inverseRow3.getD k.val 0) + ((0) * (inverseRow4.getD k.val 0) + ((0) * (inverseRow5.getD k.val 0) + ((0) * (inverseRow6.getD k.val 0) + ((0) * (inverseRow7.getD k.val 0) + ((0) * (inverseRow8.getD k.val 0) + ((0) * (inverseRow9.getD k.val 0) + ((0) * (inverseRow10.getD k.val 0) + ((0) * (inverseRow11.getD k.val 0) + ((0) * (inverseRow12.getD k.val 0) + ((0) * (inverseRow13.getD k.val 0) + ((0) * (inverseRow14.getD k.val 0) + ((0) * (inverseRow15.getD k.val 0) + ((0) * (inverseRow16.getD k.val 0) + ((0) * (inverseRow17.getD k.val 0) + ((0) * (inverseRow18.getD k.val 0) + ((0) * (inverseRow19.getD k.val 0) + ((0) * (inverseRow20.getD k.val 0) + ((0) * (inverseRow21.getD k.val 0) + ((0) * (inverseRow22.getD k.val 0) + ((0) * (inverseRow23.getD k.val 0) + ((1) * (inverseRow24.getD k.val 0) + ((0) * (inverseRow25.getD k.val 0) + ((0) * (inverseRow26.getD k.val 0) + ((0) * (inverseRow27.getD k.val 0) + ((0) * (inverseRow28.getD k.val 0) + ((0) * (inverseRow29.getD k.val 0) + ((0) * (inverseRow30.getD k.val 0) + ((0) * (inverseRow31.getD k.val 0) + ((1) * (inverseRow32.getD k.val 0) + ((0) * (inverseRow33.getD k.val 0) + ((0) * (inverseRow34.getD k.val 0) + ((0) * (inverseRow35.getD k.val 0) + ((0) * (inverseRow36.getD k.val 0) + ((0) * (inverseRow37.getD k.val 0) + ((0) * (inverseRow38.getD k.val 0) + ((0) * (inverseRow39.getD k.val 0)))))))))))))))))))))))))))))))))))))))) : ℤ) : ZMod 109) = _
  simp only [zero_mul, zero_add, add_zero, one_mul]
  revert k
  apply of_fin_all
  decide +kernel

private theorem seedJacZ_mul_inv :
    ((seedJacZ.submatrix id cols40).map (Int.castRingHom (ZMod 109))) * invM109 = 1 := by
  funext i k
  fin_cases i
  · exact seedJacZ_inv_row0 k
  · exact seedJacZ_inv_row1 k
  · exact seedJacZ_inv_row2 k
  · exact seedJacZ_inv_row3 k
  · exact seedJacZ_inv_row4 k
  · exact seedJacZ_inv_row5 k
  · exact seedJacZ_inv_row6 k
  · exact seedJacZ_inv_row7 k
  · exact seedJacZ_inv_row8 k
  · exact seedJacZ_inv_row9 k
  · exact seedJacZ_inv_row10 k
  · exact seedJacZ_inv_row11 k
  · exact seedJacZ_inv_row12 k
  · exact seedJacZ_inv_row13 k
  · exact seedJacZ_inv_row14 k
  · exact seedJacZ_inv_row15 k
  · exact seedJacZ_inv_row16 k
  · exact seedJacZ_inv_row17 k
  · exact seedJacZ_inv_row18 k
  · exact seedJacZ_inv_row19 k
  · exact seedJacZ_inv_row20 k
  · exact seedJacZ_inv_row21 k
  · exact seedJacZ_inv_row22 k
  · exact seedJacZ_inv_row23 k
  · exact seedJacZ_inv_row24 k
  · exact seedJacZ_inv_row25 k
  · exact seedJacZ_inv_row26 k
  · exact seedJacZ_inv_row27 k
  · exact seedJacZ_inv_row28 k
  · exact seedJacZ_inv_row29 k
  · exact seedJacZ_inv_row30 k
  · exact seedJacZ_inv_row31 k
  · exact seedJacZ_inv_row32 k
  · exact seedJacZ_inv_row33 k
  · exact seedJacZ_inv_row34 k
  · exact seedJacZ_inv_row35 k
  · exact seedJacZ_inv_row36 k
  · exact seedJacZ_inv_row37 k
  · exact seedJacZ_inv_row38 k
  · exact seedJacZ_inv_row39 k

theorem seed_dPhi_mul_inv :
    (dPhi_sub_Z.map (Int.castRingHom (ZMod 109))) * invM109 = 1 := by
  have h : dPhi tinySeedZ = seedJacZ := funext (fun i ↦ funext (seed_dPhi_entries i))
  simpa only [dPhi_sub_Z, h] using seedJacZ_mul_inv

/-- Certificate A: full rank forty, proved over the integers. -/
theorem seed_dPhi_minor_ne_zero : dPhi_sub_Z.det ≠ 0 := by
  have hdet := congrArg Matrix.det seed_dPhi_mul_inv
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  change ((Int.castRingHom (ZMod 109)).mapMatrix dPhi_sub_Z).det * invM109.det = 1 at hdet
  rw [← RingHom.map_det] at hdet
  intro hzero
  simp only [hzero, map_zero, zero_mul] at hdet
  exact (by decide +kernel : (0 : ZMod 109) ≠ 1) hdet

theorem seed_dPhi_minor_ne_zero_charZero (K : Type*) [Field K] [CharZero K] :
    (dPhi_sub_Z.map (Int.castRingHom K)).det ≠ 0 := by
  change ((Int.castRingHom K).mapMatrix dPhi_sub_Z).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr seed_dPhi_minor_ne_zero

theorem seed_dPhi_minor_ne_zero_at_seed (K : Type*) [Field K] [CharZero K] :
    ((dPhi (fun j ↦ (tinySeedZ j : K))).submatrix id cols40).det ≠ 0 := by
  have hm := map_dPhi (Int.castRingHom K) tinySeedZ
  simp only [Int.coe_castRingHom] at hm
  rw [← hm, Matrix.submatrix_map]
  simpa only [dPhi_sub_Z, Int.coe_castRingHom] using seed_dPhi_minor_ne_zero_charZero K

/-- The same certificate applies in every field where the integer determinant survives. -/
theorem seed_dPhi_minor_ne_zero_field (K : Type*) [Field K]
    (h : (dPhi_sub_Z.det : K) ≠ 0) :
    (dPhi_sub_Z.map (Int.castRingHom K)).det ≠ 0 := by
  change ((Int.castRingHom K).mapMatrix dPhi_sub_Z).det ≠ 0
  rwa [← RingHom.map_det]

/-- Reduction at every modulus not dividing the certified integer determinant. -/
theorem seed_dPhi_minor_ne_zero_mod (n : ℕ) (h : ¬(n : ℤ) ∣ dPhi_sub_Z.det) :
    (dPhi_sub_Z.map (Int.castRingHom (ZMod n))).det ≠ 0 := by
  change ((Int.castRingHom (ZMod n)).mapMatrix dPhi_sub_Z).det ≠ 0
  rw [← RingHom.map_det]
  change (dPhi_sub_Z.det : ZMod n) ≠ 0
  intro hz
  exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd dPhi_sub_Z.det n).mp hz)

end JacobianCertificates

section NonvanishingCertificates

/-- Seven selected entries of B, in order 01,02,03,04,12,13,14. -/
def B7Pairs : Fin 7 → Fin 5 × Fin 5 :=
  ![(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4)]

/-- Coefficients in z₀,z₁,z₂,z₃,p₀,p₁,p₂. -/
def B7Mat : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![3, -1, 0, -1, 0, 0, 1], ![6, 1, -1, -1, 0, -1, 0], ![10, 2, -2, 2, 0, -1, 0], ![11, -1, 2, -2,
      1, 0, 0], ![3, 5, -2, 1, 1, 0, 0], ![2, 2, 1, 5, 0, -2, 0], ![6, 4, -2, 3, 2, 0, 0]]

private noncomputable def B7Lower : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0],
    ![-2, 1, 0, 0, 0, 0, 0],
    ![2, -16, 9, 0, 0, 0, 0],
    ![1, -24, 13, 1, 0, 0, 0],
    ![3, -2, 0, 0, 1, 0, 0],
    ![422, 36, -111, -70, 70, 94, 0],
    ![-1524, 292, 192, 173, -399, -242, 113]]

private noncomputable def B7Upper : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![3, -1, 0, -1, 0, 0, 1],
    ![0, 3, -1, 1, 0, -1, -2],
    ![0, 0, -2, 32, 0, 7, 2],
    ![0, 0, 0, 47, 1, 11, 1],
    ![0, 0, 0, 0, 1, 2, 3],
    ![0, 0, 0, 0, 0, -113, 422],
    ![0, 0, 0, 0, 0, 0, -1524]]

private theorem B7_triangular_certificate :
    B7Lower * B7Mat = B7Upper := by decide +kernel

private theorem B7Lower_det : B7Lower.det = 95598 := by
  rw [Matrix.det_of_isLowerTriangular]
  · norm_num [B7Lower, Fin.prod_univ_succ]
  · intro i j hij
    have hij' : i < j := hij
    fin_cases i <;> fin_cases j <;> simp_all [B7Lower]

private theorem B7Upper_det : B7Upper.det = -145691352 := by
  rw [Matrix.det_of_isUpperTriangular]
  · norm_num [B7Upper, Fin.prod_univ_succ]
  · intro i j hij
    have hij' : j < i := hij
    fin_cases i <;> fin_cases j <;> simp_all [B7Upper]

/-- Certificate B: the exact integer determinant, using a small triangular certificate. -/
theorem seed_B_pivot_det : B7Mat.det = -1524 := by
  have h := congrArg Matrix.det B7_triangular_certificate
  rw [Matrix.det_mul, B7Lower_det, B7Upper_det] at h
  omega

theorem seed_B_pivot_det_ne_zero : B7Mat.det ≠ 0 := by
  rw [seed_B_pivot_det]
  decide +kernel

section NowhereVanishing
variable {K : Type*} [Field K]

/-- Values of the seven basic quadrics at an affine point. -/
def quadValues (x : Fin 6 → K) : Fin 7 → K :=
  ![x 0 ^ 2 + x 3 ^ 2, x 1 ^ 2 + x 4 ^ 2, x 2 ^ 2, x 5 ^ 2,
    x 0 * x 3, x 1 * x 4, x 2 * x 5]

/-- The seven quadrics have only the origin as a common zero over any field. -/
theorem quadValues_zero (x : Fin 6 → K) (h : quadValues x = 0) : x = 0 := by
  have hv (i : Fin 7) : quadValues x i = 0 := congrFun h i
  have h03 : x 0 = 0 ∧ x 3 = 0 := by
    have hp : x 0 * x 3 = 0 := hv 4
    rcases mul_eq_zero.mp hp with h0 | h3
    · have hz := hv 0
      simp [quadValues, h0] at hz
      exact ⟨h0, hz⟩
    · have hz := hv 0
      simp [quadValues, h3] at hz
      exact ⟨hz, h3⟩
  have h14 : x 1 = 0 ∧ x 4 = 0 := by
    have hp : x 1 * x 4 = 0 := hv 5
    rcases mul_eq_zero.mp hp with h1 | h4
    · have hz := hv 1
      simp [quadValues, h1] at hz
      exact ⟨h1, hz⟩
    · have hz := hv 1
      simp [quadValues, h4] at hz
      exact ⟨hz, h4⟩
  have h2 : x 2 = 0 := by simpa [quadValues] using hv 2
  have h5 : x 5 = 0 := by simpa [quadValues] using hv 3
  funext i
  fin_cases i <;> simp_all

/-- Exact coefficient relation between selected B entries and the seven quadrics. -/
theorem seedB_eval_coeffs (x : Fin 6 → K) (e : Fin 7) :
    eval₂ (Int.castRingHom K) x (seedB (B7Pairs e).1 (B7Pairs e).2) =
      ((B7Mat.map (Int.castRingHom K)).mulVec (quadValues x)) e := by
  fin_cases e
  all_goals
    dsimp [B7Pairs]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    simp [seedB, seedM, calM, seedC_row, polyN, seedN, paramN, tinySeedZ,
      p, z, z0, z1, z2, z3, p0, p1, p2, Fin.sum_univ_succ,
      B7Mat, quadValues]
    ring

/-- Certificate B: no common nonzero zero, whenever the integer determinant survives. -/
theorem seedB_nowhere_vanishing (hdet : (B7Mat.det : K) ≠ 0) (x : Fin 6 → K)
    (h : ∀ i j, eval₂ (Int.castRingHom K) x (seedB i j) = 0) : x = 0 := by
  apply quadValues_zero x
  have hdet' : (B7Mat.map (Int.castRingHom K)).det ≠ 0 := by
    change ((Int.castRingHom K).mapMatrix B7Mat).det ≠ 0
    rwa [← RingHom.map_det]
  have hu : IsUnit (B7Mat.map (Int.castRingHom K)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet')
  apply Matrix.mulVec_injective_of_isUnit hu
  funext e
  rw [Matrix.mulVec_zero, Pi.zero_apply, ← seedB_eval_coeffs]
  exact h _ _

end NowhereVanishing

theorem seedB_nowhere_vanishing_charZero (K : Type*) [Field K] [CharZero K]
    (x : Fin 6 → K) (h : ∀ i j, eval₂ (Int.castRingHom K) x (seedB i j) = 0) :
    x = 0 :=
  seedB_nowhere_vanishing (Int.cast_ne_zero.mpr seed_B_pivot_det_ne_zero) x h

end NonvanishingCertificates

section BinaryCertificates
variable {R : Type*} [CommRing R]

/-- Evaluation on the fixed line L. -/
def linePoint (x y : R) : Fin 6 → R := ![0, 0, x, 0, 0, y]

/-- The five signed Pfaffians restricted to L. -/
def restrictedPf (x y : R) : Fin 5 → R :=
  ![(((-13) * (x ^ 4)) + ((-10) * (y ^ 4)) + ((-1) * x * (y ^ 3)) + ((-28) * (x ^ 2) * (y ^ 2)) + (2
      * y * (x ^ 3))), (((-18) * (x ^ 4)) + (20 * (y ^ 4)) + ((-1) * x * (y ^ 3)) + ((-1) * y * (x ^
      3)) + ((-2) * (x ^ 2) * (y ^ 2))), (((-16) * (y ^ 4)) + ((-2) * (x ^ 4)) + (x * (y ^ 3)) + (17
      * (x ^ 2) * (y ^ 2))), ((4 * (y ^ 4)) + (6 * (x ^ 4)) + ((-5) * x * (y ^ 3)) + ((-5) * y * (x
      ^ 3)) + ((-2) * (x ^ 2) * (y ^ 2))), ((2 * (y ^ 4)) + (5 * (x ^ 4)) + ((-4) * (x ^ 2) * (y ^
      2)) + (4 * y * (x ^ 3)) + (5 * x * (y ^ 3)))]

/-- Exact restriction, valid after any change of coefficient ring. -/
theorem seedPf5_on_line (x y : R) (i : Fin 5) :
    eval₂ (Int.castRingHom R) (linePoint x y) (seedPf5 i) = restrictedPf x y i := by
  fin_cases i
  all_goals
    dsimp [seedPf5, pf5]
    simp [seedB, seedM, calM, seedC_row, polyN, seedN, paramN, tinySeedZ,
      p, z, z0, z1, z2, z3, p0, p1, p2, Fin.sum_univ_succ, linePoint, restrictedPf]
    ring

/-- Integer Bézout multiplier for the empty intersection with L. -/
def M_SL : ℤ := 484300010

def slU (x y : R) : Fin 5 → R :=
  ![(((-7649530) * (x ^ 2)) + ((-1511100) * (y ^ 2)) + (283915 * x * y)), (((-19505205) * (x ^ 2)) +
      ((-755550) * (y ^ 2)) + (28625 * x * y)), ((-16881215) * (x ^ 2)), 0, 0]

def slV (x y : R) : Fin 5 → R :=
  ![(((-7392687) * (y ^ 2)) + ((-2370594) * (x ^ 2)) + ((-768107) * x * y)), ((343793 * (x ^ 2)) +
      (20518657 * (y ^ 2)) + (272245 * x * y)), (12314724 * (x ^ 2)), 0, 0]

theorem M_SL_ne_zero : M_SL ≠ 0 := by decide +kernel

/-- First exact homogeneous Bézout identity (degree six). -/
theorem seed_SL_bezout_x (x y : R) :
    ∑ i, slU x y i * restrictedPf x y i = (M_SL : R) * x ^ 6 := by
  simp [slU, restrictedPf, M_SL, Fin.sum_univ_succ]
  ring

/-- Second exact homogeneous Bézout identity (degree six). -/
theorem seed_SL_bezout_y (x y : R) :
    ∑ i, slV x y i * restrictedPf x y i = (M_SL : R) * y ^ 6 := by
  simp [slV, restrictedPf, M_SL, Fin.sum_univ_succ]
  ring

/-- The binary sextic obtained by restricting F to L. -/
def restrictedF (x y : R) : R := (((-4) * (y ^ 6)) + (2 * (x ^ 6)) + ((x ^ 2) * (y ^ 4)) + (3 * (x ^
    4) * (y ^ 2)))

theorem seedF_on_line (x y : R) :
    eval₂ (Int.castRingHom R) (linePoint x y) seedF = restrictedF x y := by
  simp [seedF, phiMap, FpMap, polyN, polyR, seedN, paramN, seedR, paramR,
    tinySeedZ, p, z, z0, z1, z2, z3, p0, p1, p2, d0, d1,
    Matrix.det_fin_three, Fin.sum_univ_succ, linePoint, restrictedF]
  ring

/-- The two formal partial derivatives of the binary sextic. -/
def restrictedFx (x y : R) : R := ((12 * (x ^ 5)) + (2 * x * (y ^ 4)) + (12 * (x ^ 3) * (y ^ 2)))

def restrictedFy (x y : R) : R := (((-24) * (y ^ 5)) + (4 * (x ^ 2) * (y ^ 3)) + (6 * y * (x ^ 4)))

/-- Integer Bézout multiplier for squarefreeness of the restricted sextic. -/
def M_FL : ℤ := 41448

def flU (x y : R) : Fin 2 → R :=
  ![((2952 * (y ^ 4)) + (3454 * (x ^ 4)) + ((-4044) * (x ^ 2) * (y ^ 2))), ((246 * x * (y ^ 3)) +
      (1180 * y * (x ^ 3)))]

def flV (x y : R) : Fin 2 → R :=
  ![((70 * x * (y ^ 3)) + (213 * y * (x ^ 3))), (((-1727) * (y ^ 4)) + ((-426) * (x ^ 4)) + ((-282)
      * (x ^ 2) * (y ^ 2)))]

theorem M_FL_ne_zero : M_FL ≠ 0 := by decide +kernel

/-- Exact derivative Bézout identity yielding the ninth power of X₂. -/
theorem seed_FL_bezout_x (x y : R) :
    flU x y 0 * restrictedFx x y + flU x y 1 * restrictedFy x y =
      (M_FL : R) * x ^ 9 := by
  simp [flU, restrictedFx, restrictedFy, M_FL]
  ring

/-- Exact derivative Bézout identity yielding the ninth power of Y₂. -/
theorem seed_FL_bezout_y (x y : R) :
    flV x y 0 * restrictedFx x y + flV x y 1 * restrictedFy x y =
      (M_FL : R) * y ^ 9 := by
  simp [flV, restrictedFx, restrictedFy, M_FL]
  ring

/-- The restricted binary form as an actual two-variable integer polynomial. -/
def binaryFL : MvPolynomial (Fin 2) ℤ := restrictedF (X 0) (X 1)

private theorem pderiv_two (i : Fin 2) :
    pderiv i (2 : MvPolynomial (Fin 2) ℤ) = 0 := (pderiv i).map_natCast 2

private theorem pderiv_three (i : Fin 2) :
    pderiv i (3 : MvPolynomial (Fin 2) ℤ) = 0 := (pderiv i).map_natCast 3

private theorem pderiv_four (i : Fin 2) :
    pderiv i (4 : MvPolynomial (Fin 2) ℤ) = 0 := (pderiv i).map_natCast 4

theorem binaryFL_dx (x y : R) :
    eval₂ (Int.castRingHom R) ![x, y] (pderiv 0 binaryFL) = restrictedFx x y := by
  simp [binaryFL, restrictedF, restrictedFx, pderiv_two, pderiv_three, pderiv_four]
  ring

theorem binaryFL_dy (x y : R) :
    eval₂ (Int.castRingHom R) ![x, y] (pderiv 1 binaryFL) = restrictedFy x y := by
  simp [binaryFL, restrictedF, restrictedFy, pderiv_two, pderiv_three, pderiv_four]
  ring

/-- The displayed Bézout witnesses as integer polynomials in X₂,Y₂. -/
def slUPoly : Fin 5 → MvPolynomial (Fin 2) ℤ := slU (X 0) (X 1)
def slVPoly : Fin 5 → MvPolynomial (Fin 2) ℤ := slV (X 0) (X 1)
def flUPoly : Fin 2 → MvPolynomial (Fin 2) ℤ := flU (X 0) (X 1)
def flVPoly : Fin 2 → MvPolynomial (Fin 2) ℤ := flV (X 0) (X 1)

end BinaryCertificates

/-- Certificate C: the Pfaffian surface has no projective point on L. -/
theorem seed_S_cap_L_empty (K : Type*) [Field K] [CharZero K] (x y : K)
    (h : ∀ i, eval₂ (Int.castRingHom K) (linePoint x y) (seedPf5 i) = 0) :
    x = 0 ∧ y = 0 := by
  have hp (i : Fin 5) : restrictedPf x y i = 0 := by
    rw [← seedPf5_on_line]
    exact h i
  have hx := seed_SL_bezout_x x y
  have hy := seed_SL_bezout_y x y
  simp only [hp, mul_zero, Finset.sum_const_zero] at hx hy
  have hM : (M_SL : K) ≠ 0 := Int.cast_ne_zero.mpr M_SL_ne_zero
  have hx' : x ^ 6 = 0 := (mul_eq_zero.mp hx.symm).resolve_left hM
  have hy' : y ^ 6 = 0 := (mul_eq_zero.mp hy.symm).resolve_left hM
  exact ⟨by simpa using hx', by simpa using hy'⟩

/-- Certificate D: the binary sextic has no projective critical point, the
homogeneous squarefreeness criterion. The identities remain valid over every
field where M_FL is nonzero. -/
theorem seed_FL_no_projective_critical_point (K : Type*) [Field K] [CharZero K] (x y : K)
    (hx : restrictedFx x y = 0) (hy : restrictedFy x y = 0) : x = 0 ∧ y = 0 := by
  have h1 := seed_FL_bezout_x x y
  have h2 := seed_FL_bezout_y x y
  simp only [hx, hy, mul_zero, add_zero] at h1 h2
  have hM : (M_FL : K) ≠ 0 := Int.cast_ne_zero.mpr M_FL_ne_zero
  have hx' : x ^ 9 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hM
  have hy' : y ^ 9 = 0 := (mul_eq_zero.mp h2.symm).resolve_left hM
  exact ⟨by simpa using hx', by simpa using hy'⟩

/-- The affine chart Y₂=1 of the binary sextic. -/
def seedFLpoly (K : Type*) [CommRing K] : Polynomial K :=
  2 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 4 + Polynomial.X ^ 2 - 4

/-- The homogeneous derivative witnesses also give univariate separability. -/
theorem seed_FL_separable (K : Type*) [Field K] [CharZero K] :
    (seedFLpoly K).Separable := by
  let a : Polynomial K := 213 * Polynomial.X ^ 3 + 70 * Polynomial.X
  let b : Polynomial K := -426 * Polynomial.X ^ 4 - 282 * Polynomial.X ^ 2 - 1727
  have hbez : (6 * b) * seedFLpoly K + (a - Polynomial.X * b) *
      (seedFLpoly K).derivative = Polynomial.C (41448 : K) := by
    simp [seedFLpoly, a, b, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.C_ofNat]
    ring
  refine ⟨Polynomial.C ((41448 : K)⁻¹) * (6 * b),
    Polynomial.C ((41448 : K)⁻¹) * (a - Polynomial.X * b), ?_⟩
  calc
    _ = Polynomial.C ((41448 : K)⁻¹) * ((6 * b) * seedFLpoly K +
        (a - Polynomial.X * b) * (seedFLpoly K).derivative) := by ring
    _ = 1 := by rw [hbez, ← Polynomial.C_mul]; norm_num

theorem seed_FL_squarefree (K : Type*) [Field K] [CharZero K] :
    Squarefree (seedFLpoly K) := (seed_FL_separable K).squarefree

theorem seed_FL_degree (K : Type*) [Field K] [CharZero K] :
    (seedFLpoly K).natDegree = 6 := by
  unfold seedFLpoly
  compute_degree <;> norm_num

/-- In any splitting field the restricted sextic has exactly six distinct roots. -/
theorem seed_FL_six_distinct_roots (K : Type*) [Field K] [CharZero K]
    (h : (seedFLpoly K).Splits) :
    (seedFLpoly K).roots.Nodup ∧ (seedFLpoly K).roots.card = 6 := by
  constructor
  · exact Polynomial.nodup_roots (seed_FL_separable K)
  · rw [← h.natDegree_eq_card_roots, seed_FL_degree]

/-- There is no root lost at infinity when using the chart Y₂=1. -/
theorem seed_FL_at_infinity (K : Type*) [Field K] [CharZero K] :
    restrictedF (1 : K) 0 ≠ 0 := by
  norm_num [restrictedF]

end QcrPfaffianSeed
