import Proposal.PfCartSample

/-!
# Fraction-free elimination

At each nonzero pivot check the exact divisions by the previous pivot.
When the check succeeds the final entry equals the signed determinant.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Pivot.Sample
open Matrix
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
variable {n : ℕ}

def reduced (A : Mat (n+1)) : Mat n :=
  Matrix.of fun i j => A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ

theorem det_reduced (A : Mat (n+1)) :
    A 0 0 ^ n * A.det = A 0 0 * (reduced A).det := by
  let B (s : Finset (Fin n)) : Mat (n+1) := Matrix.of fun i j =>
    Fin.cases (A 0 j) (fun i => if i ∈ s then A 0 0 * A i.succ j - A i.succ 0 * A 0 j
      else A i.succ j) i
  have eq (s : Finset (Fin n)) : (B s).det = A 0 0 ^ s.card * A.det := by
    induction s using Finset.induction_on with
    | empty =>
      have he : B ∅ = A := by
        ext i j
        cases i using Fin.cases <;> simp [B]
      simp [he]
    | @insert i s hi ih =>
      let C := (B s).updateRow i.succ (A 0 0 • B s i.succ)
      have hC : C.det = A 0 0 * (B s).det := by
        unfold C
        rw [det_updateRow_smul, updateRow_eq_self]
      have hB : B (insert i s) = C.updateRow i.succ
          (C i.succ + (-(A i.succ 0)) • C 0) := by
        ext k j
        cases k using Fin.cases
        · simp [B,C, Matrix.updateRow_apply,(Fin.succ_ne_zero i).symm]
        rename_i k
        by_cases hk : k = i
        · subst k
          simp [B, C, hi, sub_eq_add_neg, Matrix.updateRow_apply,(Fin.succ_ne_zero i).symm]
        · simp [B, C, hk]
      rw [hB, det_updateRow_add_smul_self _ (Fin.succ_ne_zero i), hC, ih,
        Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
  have h := eq Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h, det_succ_column_zero, Finset.sum_eq_single 0]
  · have hs : (B Finset.univ).submatrix (0 : Fin (n+1)).succAbove Fin.succ = reduced A := by
      ext i j
      simp [B, reduced]
    rw [hs]
    simp [B]
  · intro i _ hi
    cases i using Fin.cases
    · contradiction
    simp [B, mul_comm (A 0 0)]
  · simp

def step (A : Mat (n+1)) (d : ℤ) : Mat n :=
  Matrix.of fun i j => reduced A i j / d

def compute : {m : ℕ} → Mat (m+1) → ℤ → ℤ
  | 0, A, _ => A 0 0
  | _+1, A, d => compute (step A d) (A 0 0)

def exactDiv : {m : ℕ} → Mat (m+1) → ℤ → Bool
  | 0, _, _ => true
  | n+1, A, d => decide (A 0 0 ≠ 0) &&
    ((List.finRange (n+1)).all fun i => (List.finRange (n+1)).all fun j =>
      decide (reduced A i j = d * step A d i j)) &&
    exactDiv (step A d) (A 0 0)

theorem compute_eq (A : Mat (n+1)) (d : ℤ) (h : exactDiv A d) :
    A.det = d ^ n * compute A d := by
  induction n generalizing d with
  | zero => change A.det = d ^ 0 * A 0 0
            rw [pow_zero, one_mul]
            exact Matrix.det_unique (n := Fin 1) A
  | succ n ih =>
    rw [exactDiv] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_const] at h
    have hs : reduced A = d • step A d := Matrix.ext h.1.2
    apply mul_left_cancel₀ (pow_ne_zero (n+1) h.1.1)
    rw [det_reduced, hs, det_smul, Fintype.card_fin, ih _ _ h.2, compute]
    ring

end
end PfaffianCurrent.Pivot.Sample
