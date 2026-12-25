import Proposal.PfPlanes

/-! # The Schur retraction and its logarithmic derivatives -/
set_option autoImplicit false
namespace PfaffianCurrent.Compare
open Matrix Pivot Four
noncomputable section
variable {R : Type} [CommRing R]
variable (M : Six R) (h : skew M = M)

def schurRet (h : skew M = M) : Retract R (Fin 6 ⊕ Fin 6) (Fin 4 ⊕ Fin 4) where
  b := M 0 2
  A := odd M (M 0 2 • padj M)
  B := odd (A (minors M)) (B (minors M))
  H := even (J R) (U M)
  G := even (U M)ᵀ (J R)ᵀ
  S := odd 0 (S R)
  L := grade (Fin 6) R
  N := grade (Fin 4) R
  ga := by
    simp only [even, odd, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      utm M h, jtp M h]
  gh := by
    have hg : (U M)ᵀ * J R = M 0 2 • (1 : Mat R) := by
      simpa using congrArg Matrix.transpose (gf M)
    rw [one_even]
    simp only [even, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      hg, gf]
  split := by
    rw [one_even]
    simp only [even, odd, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      ← ms M h, ← sm M h, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero]
  la := by
    simp [grade, even, odd, fromBlocks_multiply, fromBlocks_neg]
  ng := by
    simp [grade, even, fromBlocks_multiply]

theorem a_square :
    (schurRet M h).A * (schurRet M h).A = ((schurRet M h).b * pf M) • 1 := by
  apply square_odd
  · rw [Matrix.mul_smul, mul_padj M h, smul_smul]; rfl
  · rw [Matrix.smul_mul, padj_mul M h, smul_smul]; rfl

theorem b_square :
    (schurRet M h).B * (schurRet M h).B = ((schurRet M h).b * pf M) • 1 := by
  apply square_odd
  · rw [Four.AB, reduce M h]; rfl
  · rw [Four.BA, reduce M h]; rfl

theorem chain : (schurRet M h).A * (schurRet M h).H =
    (schurRet M h).H * (schurRet M h).B := by
  simp only [schurRet, even, odd, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, mu M h, pj M h]

def left (w : R) : Mat R := Matrix.diagonal ![w+w,0,0,0]
def right (w : R) : Mat R := Matrix.diagonal ![-w,w,w,w]
def cov (D : Diff R) (w : R) (z : Vec R) : Vec R :=
  ![D (z 0), D (z 1) - (w+w)*z 1, D (z 2), D (z 3) - (w+w)*z 3, D (z 4), D (z 5) - (w+w)*z 5]

theorem nabla_small (D : Diff R) (w : R) (z : Vec R) :
    nabla D w (even (left w) (right w)) (odd (A z) (B z)) =
      odd (A (cov D w z)) (B (cov D w z)) := by
  rw [nabla, deriv_odd]
  simp only [odd, even, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, smul_zero,
    fromBlocks_smul, neg_zero]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cov, deriv, A, B, left, right, Matrix.vecMul_diagonal] <;> ring
