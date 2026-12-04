import HodgeTarget
import Proposal.Symmetry
import Proposal.ReflectionDescent
import Proposal.CanonicalTrace

/-!
# Draft proof sketch for `diagonal-permutation` (`q = 1`)

Chains the sorry-free three-stage reduction:
1. `CanonicalTrace.relative_primitive_of_canonical_trace` (degree-3 canonical trace reduction
   to the linear-in-`u` numerator `K_lin = K0 + K1 u`),
2. `ReflectionDescent.certificate_of_relative_primitive` (`(01)`-reflection cubic descent,
   6-variable birational Piola lift, common-denominator clearing, Eisenstein legality, and
   homogeneous extraction to `HasCertificate HodgeSubmission.F 1 B2`),
3. `Symmetry.hasCertificate_A_iff_B2` (`S_3` transposition reduction from `B2` to
   `HodgeSubmission.A = X0^3 Y0^3 - X1^3 Y1^3`),

from the single named open milestone `CanonicalTrace.canonical_trace_primitive_exists`.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨D, C, Q, hcan⟩ := DiagonalPermutation.CanonicalTrace.canonical_trace_primitive_exists
  obtain ⟨Q', hrel⟩ := DiagonalPermutation.CanonicalTrace.relative_primitive_of_canonical_trace hcan
  have hB2 := DiagonalPermutation.ReflectionDescent.certificate_of_relative_primitive hrel
  rw [DiagonalPermutation.Symmetry.q_eq_one]
  exact DiagonalPermutation.Symmetry.hasCertificate_A_iff_B2.mpr hB2

end Submission
