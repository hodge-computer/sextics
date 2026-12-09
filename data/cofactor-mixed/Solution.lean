import HodgeWitness
import HodgeComputer.Constructions.Explicit

noncomputable section

namespace Submission

open MvPolynomial HodgeTestbed HodgeComputer

private theorem e1 :
    (HodgeSubmission.q : AmbientPoly 5) * directional HodgeSubmission.F HodgeWitness.N =
      HodgeSubmission.A * HodgeWitness.D := by
  rw [directional_fin6]
  apply MvPolynomial.funext; intro x
  simp [HodgeSubmission.q, HodgeSubmission.F, HodgeSubmission.A, HodgeWitness.D,
    HodgeWitness.N, HodgeWitness.N0, HodgeWitness.N1, HodgeWitness.N2, HodgeWitness.N3,
    HodgeWitness.N4, HodgeWitness.N5, pderiv_X]
  ring

private theorem e2 :
    divergenceNumerator HodgeWitness.D HodgeWitness.N =
      HodgeSubmission.F ^ HodgeSubmission.q * HodgeWitness.Q := by
  rw [divergenceNumerator_fin6]
  apply MvPolynomial.funext; intro x
  simp [HodgeWitness.D, HodgeWitness.Q,
    HodgeWitness.N, HodgeWitness.N0, HodgeWitness.N1, HodgeWitness.N2, HodgeWitness.N3,
    HodgeWitness.N4, HodgeWitness.N5, pderiv_X]
  ring

private theorem hypersurface_homogeneous : HodgeSubmission.F.IsHomogeneous 6 :=
  isHomogeneous_of_eval_scale (fun t x => by simp [HodgeSubmission.F]; ring)

private theorem denominator_legal : IsRelPrime HodgeSubmission.F HodgeWitness.D := by
  apply relPrime_of_line_specialization (d := 6) (k := 0) ![0, 1, 1, 1, 1, 1] ![1, 0, 0, 0, 0, 0]
    hypersurface_homogeneous rfl (by norm_num [HodgeSubmission.F])
  refine ⟨(Polynomial.C (-12 / 89 : ℂ)) * Polynomial.X^2 + (Polynomial.C (-12 / 89 : ℂ)) * Polynomial.X + (Polynomial.C (8 / 89 : ℂ)), (Polynomial.C (3 / 89 : ℂ)) * Polynomial.X^4 + (Polynomial.C (6 / 89 : ℂ)) * Polynomial.X^3 + (Polynomial.C (22 / 89 : ℂ)) * Polynomial.X^2 + (Polynomial.C (19 / 89 : ℂ)) * Polynomial.X + (Polynomial.C (-19 / 178 : ℂ)), ?_⟩
  apply Polynomial.funext; intro t
  simp [lineEval, HodgeSubmission.F, HodgeWitness.D]
  ring

theorem witness :
    Verify HodgeSubmission.F HodgeSubmission.A HodgeSubmission.d HodgeSubmission.q
      HodgeWitness.D HodgeWitness.N HodgeWitness.Q :=
  Verify.of_normalized (δ := 6) (ν := 7)
    (ne_zero_of_eval_ne_zero (fun _ => 1) (by norm_num [HodgeSubmission.F]))
    hypersurface_homogeneous
    (by simpa [HodgeSubmission.d, HodgeSubmission.q] using
      Homogeneous.of_isHomogeneous (isHomogeneous_of_eval_scale (d := 6)
        (fun t x => by simp [HodgeSubmission.A]; ring)))
    (ne_zero_of_eval_ne_zero ![1,1,1,1,1,1] (by norm_num [HodgeWitness.D]))
    (isHomogeneous_of_eval_scale (fun t x => by simp [HodgeWitness.D]; ring))
    (fun i => by
      fin_cases i
      · exact isHomogeneous_of_eval_scale (fun t x => by simp [HodgeWitness.N, HodgeWitness.N0]; ring)
      · exact isHomogeneous_of_eval_scale (fun t x => by simp [HodgeWitness.N, HodgeWitness.N1])
      · exact isHomogeneous_of_eval_scale (fun t x => by simp [HodgeWitness.N, HodgeWitness.N2]; ring)
      · exact isHomogeneous_of_eval_scale (fun t x => by simp [HodgeWitness.N, HodgeWitness.N3]; ring)
      · exact isHomogeneous_of_eval_scale (fun t x => by simp [HodgeWitness.N, HodgeWitness.N4])
      · exact isHomogeneous_of_eval_scale (fun t x => by simp [HodgeWitness.N, HodgeWitness.N5]))
    (by norm_num [HodgeSubmission.d, HodgeSubmission.q])
    denominator_legal e1 e2

theorem certificate :
    HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  witness.hasCertificate

end Submission
