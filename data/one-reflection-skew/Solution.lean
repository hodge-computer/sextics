import HodgeTarget
import Proposal.HermiteConnection

/-!
# Draft proof sketch for `one-reflection-skew`

This is an **incomplete draft proof sketch** for the open instance `one-reflection-skew`:
`F = X0^6 + X0^3*X1*Y0*Y1 + (1/7)*X0*X1*Y0^3*Y1 - (1/7)*X0*X1*Y0*Y1^3 + X1^6 +
X1^3*X2*Y0*Y1 + X2^6 + Y0^6 + Y1^6 + Y2^6`, `q = 1`, `A = X0^3*Y0^3`.

Everything in the four helper modules `TargetSymmetry`, `FunctionFieldClearing`,
`PhysicalCover`, and `HermiteConnection` is completely proved with **zero `sorry`**.
The entire open problem is isolated into the single milestone
`OneReflectionSkew.exists_reduced_residual_primitive` below.
-/

set_option autoImplicit false
noncomputable section

namespace OneReflectionSkew

/-- **OPEN MILESTONE**: Existence of a rational primitive `(pV, pr, pv, pt)` in
`SkewFunctionField` cancelling the Hermite-reduced one-row residual
`reducedResidualHermiteTarget = (L(r, v) / (36 t^2)) * (M_a e_1) / z^5`
on `benediamond`'s physical cover (`Reply 6.4`).

By the zero-sorry helper theorems in `Proposal.HermiteConnection`, this milestone can be
discharged in any of three equivalent ways:
1. Directly supplying a multidirectional compact Gauss-Manin current `(fr, fv, ft)` in
   `(r, v, t)` via `exists_reduced_residual_hermite_of_compact_connection`;
2. Directly supplying a fibre-dependent rational primitive `(pV, pr, pv, pt)` in
   `SkewFunctionField`;
3. Supplying a rational primitive in any finite field extension `L / SkewFunctionField`
   (such as `fqlx`'s quartic twisted elliptic companion cover `K[β]/(R(β))`, descended via
   normalized trace) via `exists_reduced_residual_hermite_of_finite_extension`. -/
theorem exists_reduced_residual_primitive :
    ∃ pV pr pv pt : SkewFunctionField,
      DV pV + Dr pr + Dv pv + Dt pt = reducedResidualHermiteTarget := by
  sorry

end OneReflectionSkew

/-- Exact protected target theorem, assembled from the zero-sorry reduction pipeline
and the single open primitive milestone `OneReflectionSkew.exists_reduced_residual_primitive`. -/
theorem Submission.certificate :
    HodgeComputer.HasCertificate
      HodgeSubmission.F
      HodgeSubmission.q
      HodgeSubmission.A := by
  obtain ⟨pV, pr, pv, pt, hres⟩ := OneReflectionSkew.exists_reduced_residual_primitive
  exact OneReflectionSkew.hasCertificate_of_reduced_residual_hermite pV pr pv pt hres
