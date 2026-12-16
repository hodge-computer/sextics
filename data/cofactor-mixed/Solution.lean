import HodgeWitness
import HodgeComputer.Constructions.Explicit.Sextic

namespace Submission

open HodgeComputer HodgeSubmission HodgeWitness

theorem witness : Verify F A d q D N Q := by
  refine Verify.of_sextic_evaluation (δ := 6) 0 ![0, 1, 1, 1, 1, 1] ![1, 0, 0, 0, 0, 0]
    (by decide) rfl (by norm_num [F]) (by norm_num [D]) ?_ ?_ ?_ ?_
  · refine ⟨(Polynomial.C (-12 / 89 : ℂ)) * Polynomial.X^2 + (Polynomial.C (-12 / 89 : ℂ)) * Polynomial.X + (Polynomial.C (8 / 89 : ℂ)), (Polynomial.C (3 / 89 : ℂ)) * Polynomial.X^4 + (Polynomial.C (6 / 89 : ℂ)) * Polynomial.X^3 + (Polynomial.C (22 / 89 : ℂ)) * Polynomial.X^2 + (Polynomial.C (19 / 89 : ℂ)) * Polynomial.X + (Polynomial.C (-19 / 178 : ℂ)), ?_⟩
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
    simp [divergenceNumerator_fin6, D, N, N0, N1, N2, N3, N4, N5, MvPolynomial.pderiv_X]
    ring

theorem certificate : HasCertificate F q A := witness.hasCertificate

end Submission
