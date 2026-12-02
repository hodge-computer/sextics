import HodgeTarget
import Proposal.FptPillar1
import Proposal.FptNonempty

/-!
# Hodge Certificate for the Four-Plus-Two Residual Sextic

Combines the generic-to-target specialization and frame-kernel reduction (`Proposal.FptPillar1`)
with the nonemptiness of the generic 48-dimensional rational realization kernel
(`Proposal.FptNonempty.genericFrameKernel_ne_bot`) to establish the existence of a Hodge
certificate for `four-plus-two-residual` (`q = 1`).
-/

set_option autoImplicit false

/-- Existence of a Hodge certificate for the `four-plus-two-residual` sextic (`q = 1`). -/
theorem Submission.certificate :
    HodgeComputer.HasCertificate
      HodgeSubmission.F
      HodgeSubmission.q
      HodgeSubmission.A :=
  FptPillar1.hasCertificate_of_genericFrameKernel_ne_bot FptNonempty.genericFrameKernel_ne_bot
