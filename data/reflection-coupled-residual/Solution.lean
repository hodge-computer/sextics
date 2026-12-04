import HodgeTarget
import Proposal.GenusOnePipeline

/-!
Draft proof sketch for `reflection-coupled-residual` (`F` unchanged from
`reflection-coupled-fano`, `q = 1`, complementary character target `A = X0^3 * Y0^3`).

This file contains zero `sorry` of its own. It composes the proved algebraic
pipeline (`Proposal.TargetGeometry`, `Proposal.ReflectionQuotient`,
`Proposal.GenusOneReduction`, `Proposal.GenusOnePipeline`) with the three
explicitly isolated open milestones in `Proposal.GenusOnePipeline`:
1. `open_divided_conic_genus_one_cover`
2. `open_infinity_tail_cancellation`
3. `open_compact_holomorphic_primitive`

See `solution.md` for the full mathematical roadmap, exact inventory of proved
theorems and open subgoals, and contributor attributions.
-/

set_option autoImplicit false
noncomputable section

namespace Submission

open ReflectionCoupledResidual

theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨G⟩ := open_divided_conic_genus_one_cover
  obtain ⟨T⟩ := open_infinity_tail_cancellation G
  let H := holomorphicReduction_of_twoCoeff G.toGenusOneCoverFamily T
  obtain ⟨C⟩ := open_compact_holomorphic_primitive G.toGenusOneCoverFamily H
  exact certificate_of_genusOne_primitives G.toGenusOneCoverFamily H C

end Submission
