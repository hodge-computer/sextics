import Proposal.QcrArithmeticSimplicity
import Proposal.QcrSpecialization
import HodgeTarget
import HodgeComputer.Verify

/-! # Pillar 1: a nonzero generic frame kernel gives the protected certificate -/

set_option autoImplicit false
noncomputable section

namespace QcrPillar1

/-- Arithmetic simplicity and specialization turn any nonzero generic frame-kernel
relation into a certificate for the protected quadric-contact target. -/
theorem hasCertificate_of_genericFrameKernel_ne_bot
    (h : QcrSymbols.genericFrameKernel ≠ ⊥) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  apply QcrSpecialization.hasCertificate_of_target_in_genericFrameKernel
  rw [QcrArithmeticSimplicity.genericFrameKernel_eq_top_of_ne_bot h]
  trivial

end QcrPillar1
