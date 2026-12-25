import Proposal.PfTheta
import Proposal.PfSkew

/-!
# Polynomial contraction and descent of the Pfaffian current
-/

set_option autoImplicit false
namespace PfaffianCurrent
open Matrix DoubleOctic.Homotopy Polynomial
noncomputable section

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

private def directions (D : Fin 8 → Diff R) : I → Diff R[X] :=
  Fin.cons (Derivation.restrictScalars ℤ (Polynomial.derivative' (R := R)))
    (fun i => extend (D i))

private theorem directions_zero (D : Fin 8 → Diff R) (p : R[X]) :
    directions D 0 p = derivative p := rfl

private theorem directions_succ (D : Fin 8 → Diff R) (i : Fin 8) :
    directions D i.succ = extend (D i) := Fin.cons_succ _ _ _

private theorem dir_commute (D : Fin 8 → Diff R) (hc : ∀ i j, Function.Commute (D i) (D j))
    (i j : I) : Function.Commute (directions D i) (directions D j) := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact Function.Commute.refl _
  · rename_i j
    intro p
    simp only [directions_zero, directions_succ]
    exact extend_derivative _ _
  · rename_i i
    intro p
    simp only [directions_zero, directions_succ]
    exact (extend_derivative _ _).symm
  · rename_i i j
    intro p
    simp only [directions_succ]
    exact extend_commute (D i) (D j) (hc i j) p

omit [DecidableEq ι] in
private theorem at_value (D : Fin 8 → Diff R) (M P : Matrix ι ι R[X]) (q r : R[X])
    (s : R) (hs : ∀ i, D i s = 0) :
    evalRingHom s (flux (directions D) M P q r 0) =
      theta D (M.map (evalRingHom s)) (P.map (evalRingHom s))
        (evalRingHom s q) (evalRingHom s r) := by
  apply map_flux
  intro i hi
  cases i using Fin.cases with
  | zero => exact absurd rfl hi
  | succ i =>
    intro p
    rw [directions_succ, Fin.cons_succ]
    exact eval_extend (D i) p s (hs i)

/-- Contract a moving factorization along any polynomial path at fixed potential.
The endpoint at zero has its first scalar factor identically zero. -/
theorem contract [Algebra ℚ R]
    (D : Fin 8 → Diff R) (hc : ∀ i j, Function.Commute (D i) (D j))
    (M P : Matrix ι ι R[X]) (q r f : R[X]) (F : R)
    (hM : M * P = f • (1 : Matrix ι ι R[X])) (hP : P * M = f • (1 : Matrix ι ι R[X]))
    (hF : f + q*r = C F) (hq : evalRingHom 0 q = 0) :
    ∃ w : Fin 8 → R,
      (∑ i, D i (w i)) = theta D (M.map (evalRingHom 1)) (P.map (evalRingHom 1))
        (evalRingHom 1 q) (evalRingHom 1 r) ∧
      ∑ i, D i F * w i = 0 := by
  let W := flux (directions D) M P q r
  refine ⟨fun i => -integrate (W i.succ), ?_, ?_⟩
  · have h : derivative (W 0) + ∑ i : Fin 8, extend (D i) (W i.succ) = 0 := by
      have e := flux_closed (directions D) M P q r (dir_commute D hc)
      rw [Fin.sum_univ_succ] at e
      simpa only [directions_zero, directions_succ, W] using! e
    have e := congrArg integrate h
    rw [map_add, integrate_derivative, map_zero, map_sum] at e
    simp only [integrate_extend, W, at_value D M P q r 1 (fun j => Derivation.map_one_eq_zero _),
      at_value D M P q r 0 (fun j => map_zero _), hq, theta_zero, sub_zero] at e
    simp only [map_neg, Finset.sum_neg_distrib, W]
    exact (eq_neg_of_add_eq_zero_left e).symm
  · have h := flux_tangent (directions D) M P q r f hM hP
    rw [hF, Fin.sum_univ_succ] at h
    have hz : directions D 0 (C F) = 0 := by
      rw [directions_zero, derivative_C]
    rw [hz, zero_mul, zero_add] at h
    have hh : (∑ i : Fin 8, C (D i F) * W i.succ) = 0 := by
      have hz' (i : Fin 8) : directions D i.succ (C F) = C (D i F) := by
        rw [directions_succ]
        exact extend_C (D i) F
      simp only [hz'] at h
      exact h
    have e := congrArg integrate hh
    simp only [map_sum, integrate_C_mul, map_zero] at e
    simp only [mul_neg, Finset.sum_neg_distrib, e, neg_zero]

end
end PfaffianCurrent

/-!
## Moving the last column at fixed potential
-/

namespace PfaffianCurrent
open Matrix Polynomial
noncomputable section

abbrev Six (R : Type*) := Matrix (Fin 6) (Fin 6) R

variable {R : Type*} [CommRing R] (M : Six R) (q r : R)

/-- Contract q by adding a multiple of the corresponding Pfaffian row.
The five coefficients of that row remain fixed during the motion. -/
theorem contract_pf [Algebra ℚ R] (hM : skew M = M)
    (D : Fin 8 → Diff R) (hc : ∀ i j, Function.Commute (D i) (D j))
    (u : Fin 5 → R) (hu : ∑ i, u i * cof M i = 1) :
    ∃ w : Fin 8 → R, (∑ i, D i (w i)) = theta D M (padj M) q r ∧
      ∑ i, D i (pf M + q*r) * w i = 0 := by
  let t := (1 - X) * C (q*r)
  let A := move (M.map C) (C ∘ u) t
  have ha : skew A = A := by
    apply skew_move
    rw [← map_skew, hM]
  have h : pf A + (X * C q) * C r = C (pf M + q*r) := by
    have e : ∑ i, (C ∘ u) i * cof (M.map C) i = 1 := by
      simpa only [Function.comp_apply, map_sum, map_mul, map_one, map_cof] using congrArg C hu
    rw [pf_move, e, mul_one, ← map_pf]
    simp only [t, map_mul, map_add]
    ring
  have e : A.map (evalRingHom 1) = M := by
    rw [map_move]
    have z : evalRingHom 1 t = 0 := by simp [t]
    rw [z, move_zero]
    ext i j
    simp
  have v := contract D hc A (padj A) (X * C q) (C r) (pf A) (pf M + q*r)
    (mul_padj A ha) (padj_mul A ha) h (by simp)
  rw [map_padj, e] at v
  simpa using v

end
end PfaffianCurrent
