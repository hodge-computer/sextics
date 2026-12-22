import HodgeTarget
import Proposal.Proof
import Proposal.Assembly

namespace Submission

theorem certificate : HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  (Contact.verify Contact.witness).hasCertificate

end Submission
