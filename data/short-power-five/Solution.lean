import Proposal.PowerBridge
import Proposal.PowerTarget

/-!
# Eight powers with a free coordinate

The marked determinant starts the two-parameter Cartier argument. The
resulting relation propagates to the prescribed sextic and numerator.
Prepared with OpenAI Codex.
-/

namespace Submission

open Power.Sample

private theorem mark_ne (p : P (ZMod 7))
    (h : p.coeff (Finsupp.equivFunOnFinite.symm ![4, 1, 4, 1, 4, 4]) ≠ 0) :
    p.coeff Power.Cartier.mark ≠ 0 := h

/-- The required certificate for the original eight-power equation. -/
theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  Power.Target.certificate (Power.Contact.universal_of_value
    (mark_ne (jacobian Y V W).det detected))

end Submission
