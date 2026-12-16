import HodgeWitness
import HodgeComputer.Constructions.Explicit.Sextic

namespace Submission

open HodgeComputer HodgeSubmission HodgeWitness MvPolynomial HodgeTestbed

/- On the chart X₃ ≠ 0 subtract (N₃ / X₃) times the Euler field.
The residual is tangent to the two differences of squares. Work with
X₃ times the residual so all identities stay in the polynomial ring. -/
private theorem pair_zero {u v a b s t : AmbientPoly 5}
    (hu : u ≠ 0) (h : u * s = v * t) (hd : v * a + u * b = 0) :
    a * s + b * t = 0 := by
  apply mul_left_cancel₀ hu
  rw [mul_zero]
  linear_combination a * h + t * hd

private theorem pair_X :
    pderiv 0 D * (X 3 * N0 - X 0 * N3) + pderiv 1 D * (X 3 * N1 - X 1 * N3) = 0 := by
  apply pair_zero (u := X 0) (v := X 1) (X_ne_zero _)
  · apply MvPolynomial.funext
    intro x
    simp [N0, N1, N3]
    ring
  · apply MvPolynomial.funext
    intro x
    simp [D, pderiv_X]
    ring

private theorem pair_Y :
    pderiv 2 D * (X 3 * N2 - X 2 * N3) + pderiv 4 D * (X 3 * N4 - X 4 * N3) = 0 := by
  apply pair_zero (u := X 2) (v := X 4) (X_ne_zero _)
  · apply MvPolynomial.funext
    intro x
    simp [N2, N3, N4]
    ring
  · apply MvPolynomial.funext
    intro x
    simp [D, pderiv_X]
    ring

private theorem div_zero : divergenceNumerator D N = 0 := by
  have tail : X 3 * N5 = X 5 * N3 := by
    apply MvPolynomial.funext
    intro x
    simp [N3, N5]
    ring
  have hdiv : X 3 * divergence N = 10 * N3 := by
    simp only [divergence, Fin.sum_univ_six, add_assoc]
    apply MvPolynomial.funext
    intro x
    simp [N, N0, N1, N2, N3, N4, N5, pderiv_X]
    ring
  have he : X 0 * pderiv 0 D + X 1 * pderiv 1 D + X 2 * pderiv 2 D +
      X 3 * pderiv 3 D + X 4 * pderiv 4 D + X 5 * pderiv 5 D = 10 * D := by
    apply MvPolynomial.funext
    intro x
    simp [D, pderiv_X]
    ring
  apply mul_left_cancel₀ (X_ne_zero (R := ℂ) (3 : Fin 6))
  rw [mul_zero, divergenceNumerator, directional_fin6]
  change X 3 * (D * divergence N - (pderiv 0 D * N0 + pderiv 1 D * N1 +
    pderiv 2 D * N2 + pderiv 3 D * N3 + pderiv 4 D * N4 + pderiv 5 D * N5)) = 0
  linear_combination D * hdiv - N3 * he - pair_X - pair_Y - pderiv 5 D * tail

theorem witness : Verify F A d q D N Q := by
  refine Verify.of_sextic_evaluation (δ := 10) 0 ![0, 1, 1, 1, 1, 1] ![1, 0, 0, 0, 0, 0]
    (by decide) rfl (by norm_num [F]) (by norm_num [D]) ?_ ?_ ?_ ?_
  · refine ⟨(Polynomial.C (-3885133032494643946112 / 911849364795315540749229 : ℂ)) * Polynomial.X^(6 : ℕ) + (Polynomial.C (-54022649204988025936100 / 19148836660701626355733809 : ℂ)) * Polynomial.X^(4 : ℕ) + (Polynomial.C (-9001019672329272828604 / 2735548094385946622247687 : ℂ)) * Polynomial.X^(2 : ℕ) + (Polynomial.C (226069960164215706197401 / 57446509982104879067201427 : ℂ)), (Polynomial.C (-7947859617829054348 / 57446509982104879067201427 : ℂ)) * Polynomial.X^(4 : ℕ) + (Polynomial.C (-13025941903448747303 / 57446509982104879067201427 : ℂ)) * Polynomial.X^(2 : ℕ) + (Polynomial.C (-12107840977419586639 / 38297673321403252711467618 : ℂ)), ?_⟩
    apply Polynomial.funext
    intro u
    simp [lineEval, F, D]
    ring
  · intro t x
    simp [F, A, D, q, Fin.forall_fin_succ, N, N0, N1, N2, N3, N4, N5, Pi.smul_apply]
    and_intros <;> ring
  · intro x
    simp [directional_fin6, F, A, D, q, N, N0, N1, N2, N3, N4, N5, MvPolynomial.pderiv_X]
    ring
  · intro x
    rw [div_zero, map_zero]

theorem certificate : HasCertificate F q A := witness.hasCertificate

end Submission
