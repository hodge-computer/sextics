import HodgeTarget
import Proposal.PfRelation
import Proposal.PfFrame
import Proposal.QcrPillar1

/-!
# Hodge certificate for the quadric-contact residual sextic

The Schur calculation detects a nonzero exact fourth-pole numerator.
Transport it to the orbit-coordinate generic sextic and reduce in the
tagged frame. Its nonzero leading Jacobian class gives a nonzero vector
in the arithmetic frame kernel. Arithmetic simplicity and specialization
then apply to the protected target.

Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

open PfaffianCurrent PfaffianCurrent.Separation.Presentation

theorem Submission.certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  QcrPillar1.hasCertificate_of_genericFrameKernel_ne_bot
    (Frame.kernel_ne_bot (generic_relation found))
