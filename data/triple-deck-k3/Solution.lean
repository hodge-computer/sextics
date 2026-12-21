import Proposal.DeckBridge
import Proposal.DeckSeed

/-!
# The triple-deck K3 sector

The weighted pencil admits a rational primitive by deformation of a
six-factor presentation. Pull it back, reduce the pole along the sextic
and apply the legal denominator theorem.
Prepared with OpenAI Codex.
-/

namespace Submission

/-- The prescribed numerator on the original sextic at pole order two. -/
theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  DeckBridge.certificate DeckProof.exactness

end Submission
