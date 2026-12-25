import Proposal.PfBlocks
import Proposal.PfCartSchur
import Proposal.PfFour

/-! # Removing the plane of the pivot from an alternating matrix of order six -/
set_option autoImplicit false
namespace PfaffianCurrent.Compare
open Matrix Pivot Four
noncomputable section
variable {R : Type} [CommRing R]

abbrev Rect (R : Type) := Matrix (Fin 6) (Fin 4) R
def J (R : Type) [CommRing R] : Rect R :=
  !![0,0,0,0; 1,0,0,0; 0,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]
def S (R : Type) [CommRing R] : Six R :=
  !![0,0,-1,0,0,0; 0,0,0,0,0,0; 1,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0]

variable (M : Six R)
def U : Rect R :=
  let b := M 0 2
  !![M 2 1,M 2 3,M 2 4,M 2 5; b,0,0,0; -M 0 1,-M 0 3,-M 0 4,-M 0 5;
    0,b,0,0; 0,0,b,0; 0,0,0,b]
def minors : Vec R :=
  ![minor M 1 3, minor M 4 5, minor M 1 4, minor M 3 5, minor M 1 5, minor M 3 4]

theorem reduce (h : skew M = M) : quadratic (minors M) = M 0 2 * pf M := by
  have ht : M 2 1 = - M 1 2 := by rw [← h]; simp [skew]
  simp [quadratic, minors, schur_pf M ht]

theorem gf : (J R)ᵀ * U M = M 0 2 • (1 : Mat R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six, J, U]

theorem mu (h : skew M = M) : M * U M = J R * A (minors M) := by
  rw [← h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_four, J, U, A, minors, minor, skew] <;> ring

set_option maxHeartbeats 2500000 in
theorem pj (h : skew M = M) : (M 0 2 • padj M) * J R = U M * B (minors M) := by
  rw [← h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_four, J, U, B, minors, minor,
      skew, padj, pf4, cof] <;> ring

theorem ms (h : skew M = M) :
    M 0 2 • (1 : Six R) - J R * (U M)ᵀ = M * S R := by
  rw [← h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.transpose_apply] <;>
    simp [J, U, S, skew]

theorem utm (h : skew M = M) : (U M)ᵀ * M = A (minors M) * (J R)ᵀ := by
  have ht : Mᵀ = -M := by simpa only [h] using skew_transpose M
  have ha : (A (minors M))ᵀ = - A (minors M) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  simpa only [transpose_mul, ht, ha, Matrix.mul_neg, Matrix.neg_mul, neg_inj] using
    congrArg Matrix.transpose (mu M h)

theorem jtp (h : skew M = M) :
    (J R)ᵀ * (M 0 2 • padj M) = B (minors M) * (U M)ᵀ := by
  have ht : (padj M)ᵀ = -padj M := skew_transpose _
  have ha : (B (minors M))ᵀ = - B (minors M) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  simpa only [transpose_mul, ht, ha, transpose_smul, smul_neg, Matrix.mul_neg,
    Matrix.neg_mul, neg_inj] using congrArg Matrix.transpose (pj M h)

theorem sm (h : skew M = M) : M 0 2 • (1 : Six R) - U M * (J R)ᵀ = S R * M := by
  have ht : Mᵀ = -M := by simpa only [h] using skew_transpose M
  have hs : (S R)ᵀ = - S R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  simpa only [transpose_mul, ht, hs, transpose_sub, transpose_smul, transpose_one,
    transpose_transpose, neg_mul_neg] using congrArg Matrix.transpose (ms M h)
