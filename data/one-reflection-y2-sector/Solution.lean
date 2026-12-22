import HodgeTarget
import Proposal.Numerators
import Proposal.ApplyFrame

/-! The two embeddings of the double cover give the same rational trace. -/

namespace Submission
open Reflection408

theorem certificate : HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  apply assemble
  intro r hr
  have he : r^2 = R^2 := hr.trans root_eq.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rw [h]
    exact works R posFrame
  · rw [h]
    exact works (-R) negFrame

end Submission
