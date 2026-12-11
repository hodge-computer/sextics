import HodgeTarget
import Proposal.QcrGysinBTSourceCoherentSeal
import Proposal.QcrGysinBTSourceCompA
import Proposal.QcrGysinBTSourceCompB
import Proposal.QcrGysinBTSourceCompCN
import Proposal.QcrGysinBTSourceCompCD

/-!
# Hodge Certificate for the Quadric-Contact Residual Sextic

Combines the coherent Bott–Tu Gysin reduction (`Proposal.QcrGysinBTSourceCoherentSeal`)
with the three sealed Mayer–Vietoris / support-transport comparisons
(`Proposal.QcrGysinBTSourceCompA`, `Proposal.QcrGysinBTSourceCompB`,
`Proposal.QcrGysinBTSourceCompCN`, and `Proposal.QcrGysinBTSourceCompCD`) to establish the
existence of a Hodge certificate for `quadric-contact-residual` (`q = 1`).
-/

set_option autoImplicit false

/-- Existence of a Hodge certificate for the `quadric-contact-residual` sextic (`q = 1`). -/
theorem Submission.certificate :
    HodgeComputer.HasCertificate
      HodgeSubmission.F
      HodgeSubmission.q
      HodgeSubmission.A :=
  QcrGysinBTSourceCoherentSeal.hasCertificate_of_ABC
    QcrGysinBTSourceCompA.sourceMVComparison_sealed
    QcrGysinBTSourceCompB.unionTransportComparison_sealed
    (QcrGysinBTSourceCompC.overlapTransportComparison_of
      QcrGysinBTSourceCompCN.normalClassStatement_sealed
      QcrGysinBTSourceCompCD.supportTransportStatement_sealed)
