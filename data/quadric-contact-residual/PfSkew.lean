import HodgeComputer.Constructions.DoubleOctic.Homotopy

/-!
# Cubic Pfaffian and its quadratic adjugate

Expand along the last column. The five coefficients stay fixed when that
column moves, and their signed complementary minors also give the last
row of the adjugate. Everything here is polynomial over a commutative ring.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent
open Matrix
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]
variable (M : Matrix (Fin 6) (Fin 6) R) (v : Fin 5 → R) (t : R) (φ : R →+* S)

/-- Alternating matrix determined by the entries above the diagonal. -/
def skew : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j => if i < j then M i j else if j < i then -M j i else 0

def pf4 (i j k l : Fin 6) : R := M i j * M k l - M i k * M j l + M i l * M j k

/-- Signed Pfaffians in the leading block of order five. -/
def cof : Fin 5 → R :=
  ![pf4 M 1 2 3 4, -pf4 M 0 2 3 4, pf4 M 0 1 3 4, -pf4 M 0 1 2 4, pf4 M 0 1 2 3]

def pf : R := ∑ i : Fin 5, M i.castSucc 5 * cof M i

/-- Entry (i,j) above the diagonal has sign (-1)^(i+j). -/
def padj : Matrix (Fin 6) (Fin 6) R :=
  skew (Matrix.of ![
    ![0, -pf4 M 2 3 4 5, pf4 M 1 3 4 5, -pf4 M 1 2 4 5, pf4 M 1 2 3 5, -cof M 0],
    ![0, 0, -pf4 M 0 3 4 5, pf4 M 0 2 4 5, -pf4 M 0 2 3 5, -cof M 1],
    ![0, 0, 0, -pf4 M 0 1 4 5, pf4 M 0 1 3 5, -cof M 2],
    ![0, 0, 0, 0, -pf4 M 0 1 2 5, -cof M 3],
    ![0, 0, 0, 0, 0, -cof M 4],
    ![0, 0, 0, 0, 0, 0]])

/-- Add t times the wedge of v with the last coordinate vector. -/
def move : Matrix (Fin 6) (Fin 6) R :=
  M + t • skew (Matrix.of fun i j => if j = 5 then Fin.snoc (α := fun _ => R) v 0 i else 0)

theorem skew_idem : skew (skew M) = skew M := by
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · simp [skew, h]
  · subst j
    simp [skew]
  · simp [skew, h, not_lt_of_ge h.le]

theorem skew_transpose : (skew M)ᵀ = -skew M := by
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · simp [skew, h, not_lt_of_ge h.le]
  · subst j
    simp [skew]
  · simp [skew, h, not_lt_of_ge h.le]

set_option maxHeartbeats 5000000 in
theorem mul_padj (h : skew M = M) : M * padj M = pf M • (1 : Matrix (Fin 6) (Fin 6) R) := by
  refine (congrArg (· * padj M) h.symm).trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_five, skew,
      padj, pf, cof, pf4] <;> ring

theorem padj_mul (h : skew M = M) : padj M * M = pf M • (1 : Matrix (Fin 6) (Fin 6) R) := by
  have ht : Mᵀ = -M := by simpa only [h] using skew_transpose M
  have hp : (padj M)ᵀ = -padj M := skew_transpose _
  simpa only [transpose_mul, transpose_smul, transpose_one, ht, hp, neg_mul_neg] using
    congrArg Matrix.transpose (mul_padj M h)

private theorem skew_add (N : Matrix (Fin 6) (Fin 6) R) :
    skew (M + t • N) = skew M + t • skew N := by
  ext i j
  simp only [skew, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp [add_comm]

theorem skew_move (h : skew M = M) : skew (move M v t) = move M v t := by
  rw [move, skew_add, h, skew_idem]

@[simp] theorem move_zero : move M v 0 = M := by simp [move]

@[simp] theorem move_last (i : Fin 5) : move M v t i.castSucc 5 = M i.castSucc 5 + t * v i := by
  have h : i.castSucc < (5 : Fin 6) := i.isLt
  simp [move, skew, h]

@[simp] theorem cof_move : cof (move M v t) = cof M := by
  funext i
  fin_cases i <;> simp [cof, pf4, move, skew]

theorem pf_move : pf (move M v t) = pf M + t * ∑ i, v i * cof M i := by
  simp only [pf, cof_move, move_last, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem map_skew : (skew M).map φ = skew (M.map φ) := by
  ext i j
  simp only [skew, of_apply, map_apply, apply_ite φ, map_zero, map_neg]

theorem map_cof (i : Fin 5) : φ (cof M i) = cof (M.map φ) i := by
  fin_cases i <;> simp [cof, pf4]

theorem map_pf : φ (pf M) = pf (M.map φ) := by
  simp only [pf, map_sum, map_mul, map_cof, map_apply]

theorem map_padj : (padj M).map φ = padj (M.map φ) := by
  rw [padj, padj, map_skew]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pf4, map_cof]

theorem map_move : (move M v t).map φ = move (M.map φ) (φ ∘ v) (φ t) := by
  have h (i : Fin 6) : φ (Fin.snoc (α := fun _ => R) v 0 i) =
      Fin.snoc (α := fun _ => S) (φ ∘ v) 0 i := by
    cases i using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, map_zero, Function.comp_apply]
  ext i j
  simp only [move, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, skew, of_apply, map_apply,
    map_add, map_mul, apply_ite φ, map_zero, map_neg, h]

end
end PfaffianCurrent
