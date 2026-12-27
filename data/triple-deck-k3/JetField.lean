import Proposal.DelPezzo

/-!
# The vector field of first Taylor coefficients

This specializes the weighted shift argument in `cyclic-triple-fano`
to the coordinates x, z, t. The operator on the six path coefficients
is strictly upper triangular. Its trace gives the divergence in the
three moving variables because the higher jet columns shift exactly.
Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace TripleDeckDP
open Polynomial ResidueCalculus

variable {L : Type*} [Field L]

private def rowShift (K : Type*) [Field K] : Matrix I I K :=
  fun i j => if j.val = i.val + 1 then -1 else 0

private def transport (a s z : I → L) : Matrix I I L :=
  fun i => ![a i, s i, if i = 1 then -1 else 0, z i,
    if i = 3 then -1 else 0, if i = 4 then -1 else 0]

private theorem rowShift_apply (A B Z : L[X])
    (ha : A.natDegree ≤ 5) (hb : B.natDegree ≤ 4) (hz : Z.natDegree ≤ 3) (i j : I) :
    (rowShift L * jac A B Z) i j = -(columns A B Z j).coeff (i.val + 2) := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val + 1 < 6
  · let r : I := ⟨i.val+1, hi⟩
    rw [Finset.sum_eq_single r]
    · simp [rowShift, r, jac]
    · intro l _ hl
      have h : l.val ≠ i.val + 1 := fun e => hl (Fin.ext e)
      simp [rowShift, h]
    · simp
  · have hh : i.val = 5 := by omega
    have h (r : I) : r.val ≠ i.val + 1 := by omega
    have hdeg : (columns A B Z j).natDegree ≤ 6 := by
      fin_cases j <;> simp [columns] <;> compute_degree <;> omega
    simp [rowShift, h, coeff_eq_zero_of_natDegree_lt (show (columns A B Z j).natDegree < i.val+2 by omega)]

private theorem transport_eq (A B Z : L[X])
    (ha : A.natDegree ≤ 5) (hb : B.natDegree ≤ 4) (hz : Z.natDegree ≤ 3)
    (a s z : I → L)
    (da : ∀ i : I, (∑ j, jac A B Z i j * a j) + A.coeff (i.val+1) = 0)
    (ds : ∀ i : I, (∑ j, jac A B Z i j * s j) + B.coeff (i.val+1) = 0)
    (dz : ∀ i : I, (∑ j, jac A B Z i j * z j) + Z.coeff (i.val+1) = 0) :
    jac A B Z * transport a s z = rowShift L * jac A B Z := by
  ext i j
  rw [rowShift_apply A B Z ha hb hz i j, Matrix.mul_apply]
  fin_cases j
  · simp [transport, columns, coeff_mul_X]
    linear_combination da i
  · simp [transport, columns, coeff_mul_X]
    linear_combination ds i
  · simp [transport, jac, columns, mul_ite, pow_two, ← mul_assoc, coeff_mul_X] <;> ring
  · simp [transport, columns, coeff_mul_X]
    linear_combination dz i
  · simp [transport, jac, columns, mul_ite, pow_two, ← mul_assoc, coeff_mul_X] <;> ring
  · simp [transport, jac, columns, mul_ite, show (X : L[X])^3 = X^2*X by ring,
      ← mul_assoc, coeff_mul_X] <;> ring

theorem weighted_trace (A B Z : L[X])
    (ha : A.natDegree ≤ 5) (hb : B.natDegree ≤ 4) (hz : Z.natDegree ≤ 3)
    (hj : IsUnit (jac A B Z).det) (a s z : I → L)
    (da : ∀ i : I, (∑ j, jac A B Z i j * a j) + A.coeff (i.val+1) = 0)
    (ds : ∀ i : I, (∑ j, jac A B Z i j * s j) + B.coeff (i.val+1) = 0)
    (dz : ∀ i : I, (∑ j, jac A B Z i j * z j) + Z.coeff (i.val+1) = 0) :
    a 0 + s 1 + z 3 = 0 := by
  have h := congrArg (fun M => Matrix.trace ((jac A B Z)⁻¹ * M))
    (transport_eq A B Z ha hb hz a s z da ds dz)
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hj, Matrix.one_mul,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hj, Matrix.mul_one] at h
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, rowShift, transport] at h
  linear_combination h

def velocity (u : I → L) : Fin 3 → L := ![u 0, u 1, u 3]

theorem primitive (D : Fin 3 → Derivation ℤ L L) (k : Fin 5 → L) (y : L)
    (v : Fin 3 → L) (u : I → L)
    (hv : ∀ i j, D i (v j) = if j = i then 1 else 0)
    (hk : ∀ i j, D i (k j) = 0) (hy : ∀ i, D i y = 0)
    (hp : ∀ i (j : I), D i ((path k y v u).coeff (j.val+1)) = 0)
    (h1 : (path k y v u).coeff 1 = 0)
    (hj : IsUnit (J k y v u).det) :
    fieldDivergence D (velocity u) = 0 ∧
    (∑ i, velocity u i * D i (form k y (v 0) (v 1) (v 2) 0)) = -((v 0)^3 * v 1) := by
  constructor
  · have ht := weighted_trace (ga k y v u) (gs k y v u) (gz k y v u)
      (degreeA k y v u) (degreeS k y v u) (degreeZ k y v u) hj
      (fun j => D 0 (u j)) (fun j => D 1 (u j)) (fun j => D 2 (u j))
      (by
        intro i
        have h := motion_row (D 0) k y v u (hk _) (hy _) i
        simpa [J, hv, hp] using h.symm)
      (by
        intro i
        have h := motion_row (D 1) k y v u (hk _) (hy _) i
        simpa [J, hv, hp] using h.symm)
      (by
        intro i
        have h := motion_row (D 2) k y v u (hk _) (hy _) i
        simpa [J, hv, hp] using h.symm)
    simp [fieldDivergence, velocity, Fin.sum_univ_succ]
    linear_combination ht
  · rw [first] at h1
    have hd (i : Fin 3) := differentiate (D i) k y (v 0) (v 1) (v 2) 0 (hk i) (hy i)
    simp [velocity, Fin.sum_univ_succ, hd, hv]
    linear_combination h1

end TripleDeckDP
