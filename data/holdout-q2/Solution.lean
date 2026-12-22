import HodgeTarget
import Proposal.Assembly
import HodgeComputer.CertificateOperations
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Holdout at pole two, by two cubic resultants -/

noncomputable section
namespace Submission
open MvPolynomial HodgeComputer Endpoint

private theorem root : ∃ k : ℂ, k^2+k+1=0 := by
  have hdeg : (Polynomial.X^2+Polynomial.X+1 : Polynomial ℂ).degree=2 := by
    compute_degree!
  obtain ⟨k,hk⟩ := Complex.exists_root (by rw [hdeg]; decide)
  exact ⟨k,by simpa only [Polynomial.IsRoot,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one] using hk⟩

private theorem decomposition (k : ℂ) (hk : k^2+k+1 = 0) :
    HodgeSubmission.A = target 1 ((2+k)/3) + target k ((1-k)/3) := by
  have h1 : (2+k)/3 + (1-k)/3 = 1 := by ring
  have h0 : (2+k)/3 + (1-k)/3*k^2 = 0 := by linear_combination ((2-k)/3)*hk
  have ha : HodgeSubmission.A = common * X 2^2 := by unfold HodgeSubmission.A common; ring
  rw [ha, target, target, delta, delta, map_one, one_pow, one_mul]
  have a := congrArg (C : ℂ →+* R) h1
  have b := congrArg (C : ℂ →+* R) h0
  rw [map_add,map_one] at a
  rw [map_add,map_mul,map_pow,map_zero] at b
  linear_combination -common*X 2^2*a + common*X 5^2*b

theorem certificate : HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨k,hk⟩ := root
  have h : k^3 = 1 := by linear_combination (k-1)*hk
  have ha : (C k : R)^3 = 1 := by rw [← map_pow,h,map_one]
  have hb : (C 1 : R)^3 = 1 := by rw [map_one,one_pow]
  rw [decomposition k hk]
  exact ((Endpoint.verify witness 1 _ hb).add (Endpoint.verify witness k _ ha)).hasCertificate

end Submission
