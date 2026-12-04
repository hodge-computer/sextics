import HodgeTarget
import Proposal.Quadrics
import Proposal.PiolaPullback
import Proposal.StructuralObstructions
import Proposal.ResidualTarget

/-!
# Draft Proof Sketch for `quadratic-cubic-pullback`

Assembles the exact `q = 1` certificate reduction for `HodgeSubmission.F` and
`HodgeSubmission.A` from:
- `Proposal.Quadrics`: exact presentation `F = ∑ Q_k³`, symmetries, `δ = det(dQ)`,
  and coprimality along `X = V(F)`;
- `Proposal.PiolaPullback`: sorry-free strict degree-6 Piola pullback certificate for `δ`
  and scalar-shift reduction;
- `Proposal.StructuralObstructions`: mixed-bidegree rank-6 net obstruction, Jacobian
  independence of `[A]` and `[δ]`, and canonical socle/trace decomposition
  `A - c · δ = ∑ Q_k H_k` with `c ≠ 0`;
- `Proposal.ResidualTarget`: canonical `m = 1` Piola `E1` witness `(D_ram, N_ram)`,
  lossless `↔` equivalence with homogeneous tangent corrections, sorry-free trace descent
  from `CoveringFieldPrimitive`, and the two open milestones
  `exists_covering_field_primitive` and `homogenize_regular_tangent_correction`.
-/

set_option autoImplicit false

namespace Submission

open QuadraticCubicPullback

theorem certificate :
    HodgeComputer.HasCertificate
      HodgeSubmission.F
      HodgeSubmission.q
      HodgeSubmission.A := by
  change HodgeComputer.HasCertificate HodgeSubmission.F 1 HodgeSubmission.A
  obtain ⟨prim⟩ := exists_covering_field_primitive
  obtain ⟨e, ⟨tc⟩⟩ := homogenize_regular_tangent_correction prim.descend_trace
  exact hasCertificate_of_residual_shift canonicalTraceConstant tc.hasCertificate_residual

end Submission
