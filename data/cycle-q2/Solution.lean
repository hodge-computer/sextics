import Proposal.Protected
import Proposal.Endgame

/-!
# The cyclic triple pole via a moving paired cubic

The two quadratic projections carry the cubic to a Weierstrass equation.
Integration on polynomial curves of variable level gives the primitive.
Extracting a second coefficient gives the required triple pole. Prepared
with OpenAI Codex, drawing on the cyclic cubic construction and the
central monomial variation in the discussion of this instance.
-/

theorem Submission.certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleJet.certificate CycleJet.F_homogeneous CycleJet.A_homogeneous CycleJet.F_prime
    CycleJet.protected_divergence

#print axioms Submission.certificate
