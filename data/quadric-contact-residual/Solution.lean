import HodgeTarget
import Proposal.PairedExchangeSupport

/-!
# Entry point for the `quadric-contact-residual` draft proof sketch

Binds the protected target `(HodgeSubmission.F, HodgeSubmission.q, HodgeSubmission.A)`
to the Chapter 3D, §3D.8 paired-exchange support pipeline assembled in
`Proposal.PairedExchangeSupport`.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

/-- Draft certificate-existence proof for `quadric-contact-residual` via the
paired-exchange support theorem of Chapter 3D, §3D.8.
Depends on four named open subgoals in `Proposal.PairedExchangeSupport`. -/
theorem certificate :
    HodgeComputer.HasCertificate
      HodgeSubmission.F
      HodgeSubmission.q
      HodgeSubmission.A := by
  rw [← QuadricContactResidual.targetF_eq,
      ← QuadricContactResidual.targetq_eq,
      ← QuadricContactResidual.targetA_eq]
  exact QuadricContactResidual.target_certificate

end Submission
