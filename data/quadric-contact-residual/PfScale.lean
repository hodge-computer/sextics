import Proposal.PfJet

/-! # The degree shift after clearing the pivot -/
set_option autoImplicit false
namespace PfaffianCurrent.Compare
open Matrix Four Pivot DoubleOctic.Homotopy

noncomputable section
variable {R : Type} [CommRing R]

def rescale (D : Fin 8 → Diff R) (s : Fin 8 → R) : Fin 8 → Diff R :=
  fun i => s i • D i

variable (D : Fin 8 → Diff R) (s : Fin 8 → R)

theorem scale_jac (Y : Fin 8 → R) :
    (jac (rescale D s) Y).det = (∏ i, s i) * (jac D Y).det := by
  have h : jac (rescale D s) Y = jac D Y * Matrix.diagonal s := by
    ext i j
    simp [jac, rescale, mul_comm]
  rw [h, det_mul, det_diagonal, mul_comm]

private theorem scale_word (d : I → Diff R) (u : I → R) (M P : Six R) (q Q : R)
    (σ : Perm9) (hs : σ 0 = 0) (hu : u 0 = 1) :
    word (fun i => u i • d i) M P q Q σ = (∏ i, u i) * word d M P q Q σ := by
  have hd (i : I) (A : Six R) : dm (u i • d i) A = u i • dm (d i) A := by
    ext j k
    rfl
  rw [← Equiv.prod_comp σ u]
  simp only [Fin.prod_univ_succ, hs, hu, Finset.univ_eq_empty, Finset.prod_empty,
    word, hd, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_apply,
    smul_eq_mul]
  norm_num
  ring

theorem scale_theta (M P : Six R) (q Q : R) :
    theta (rescale D s) M P q Q = (∏ i, s i) * theta D M P q Q := by
  let u := Fin.cons (α := fun _ => R) 1 s
  have hu : u 0 = 1 := rfl
  have hp : ∏ i, u i = ∏ i, s i := by simp [u, Fin.prod_univ_succ]
  have hd : (Fin.cons 0 (rescale D s) : I → Diff R) =
      fun i => u i • (Fin.cons 0 D : I → Diff R) i := by
    funext i
    cases i using Fin.cases
    · simp
    · rfl
  unfold theta flux
  rw [hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split
  · rename_i hσ
    rw [scale_word _ _ _ _ _ _ _ hσ hu, scale_word _ _ _ _ _ _ _ hσ hu, hp,
      ← mul_sub, mul_left_comm]
  · rw [mul_zero]

def weights (a t : R) : Fin 8 → R :=
  ![1,t*a^6,1,-(t*a^6),1,t*a^6,1,a^7]

variable [CharP R 7] (M : Six R) (a t q Q : R)
  (ht : M 0 2 * t = -a) (hn : IsLeftRegular (M 0 2))
  (w : Fin 8 → R) (hb : ∀ i, D i (M 0 2) = (w i + w i)*M 0 2)

include ht hn hb in
theorem shifted (i : Fin 8) (z : R) :
    D i (t*a^6*z) = t*a^6*(D i z - (w i+w i)*z) := by
  have e : M 0 2 * (t*a^6) = -a^7 := by
    rw [← mul_assoc, ht]
    ring
  have h := congrArg (D i) e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hb, map_neg, Power.Closed.seventh, neg_zero] at h
  have hl : D i (t*a^6) = -(w i+w i) * (t*a^6) := by
    apply hn
    change M 0 2 * _ = M 0 2 * _
    linear_combination h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hl]
  ring

include ht hn hb in
theorem schur_jac :
    (jac D (schur M a t q Q)).det =
    -(t^3 * a^25) * (columns (residual M D w) (fun i => D i q) (fun i => D i Q)).det := by
  have h : jac D (schur M a t q Q) = Matrix.diagonal (weights a t) *
      (columns (residual M D w) (fun i => D i q) (fun i => D i Q))ᵀ := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.transpose_apply]
    fin_cases i <;>
      simp [jac, schur, weights, columns, residual, minors, cov,
        shifted D M a t ht hn w hb, Derivation.leibniz, show (7 : R) = 0 by exact CharP.cast_eq_zero R 7]
  rw [h, det_mul, det_transpose, det_diagonal]
  congr 1
  simp [Fin.prod_univ_succ, weights]
  ring
end
end PfaffianCurrent.Compare
