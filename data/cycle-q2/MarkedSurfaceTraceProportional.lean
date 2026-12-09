import Proposal.GeometricLiteralCotangentTrace

/-!
# Comparing a geometric surface trace with the explicit marked trace

Candidate helper for the finite-trace closure route.
UNCOMPILED: the scratch environment has no Lean executable or proposal dependencies.
No axioms or sorry are introduced.

A geometric trace still has to be constructed and proved nonzero. These lemmas
then remove any need to compute its scalar relative to the fixed Laurent trace.
-/

noncomputable section

namespace CycleQ2LiteralCotangentTrace

open CycleQ2LiteralCanonicalResidueGenerator CycleQ2CanonicalCoordinateH2

private abbrev fixedTraceGenerator : CanonicalH2 :=
  canonicalConnecting canonicalResidueGenerator

/-- Every linear surface functional is the forced scalar multiple of the
already normalized explicit trace. -/
theorem trace_eq_generator_mul
    (f : CanonicalH2 →ₗ[ℂ] ℂ) (x : CanonicalH2) :
    f x = f fixedTraceGenerator * algebraicTrace x := by
  conv_lhs => rw [eq_trace_smul_generator x]
  rw [map_smul]
  change algebraicTrace x * f fixedTraceGenerator =
    f fixedTraceGenerator * algebraicTrace x
  exact mul_comm _ _

/-- A nonzero geometric surface trace has nonzero value on the fixed generator. -/
theorem trace_generator_ne_zero
    (f : CanonicalH2 →ₗ[ℂ] ℂ) (hf : f ≠ 0) :
    f fixedTraceGenerator ≠ 0 := by
  intro h
  apply hf
  apply LinearMap.ext
  intro x
  change f x = 0
  rw [trace_eq_generator_mul, h, zero_mul]

/-- Vanishing is independent of the nonzero normalized surface trace. -/
theorem trace_zero_iff_explicit
    (f : CanonicalH2 →ₗ[ℂ] ℂ) (hf : f ≠ 0) (x : CanonicalH2) :
    f x = 0 ↔ algebraicTrace x = 0 := by
  rw [trace_eq_generator_mul, mul_eq_zero]
  simp [trace_generator_ne_zero f hf]

/-- This applies to the actual residue-adjunction image of a marked curve class.
It does not require the curve's canonical first cohomology to be one dimensional. -/
theorem trace_nonzero_on_adjunction
    {V : Type*} [AddCommGroup V] (adjunction : V →+ CanonicalH2)
    (f : CanonicalH2 →ₗ[ℂ] ℂ) (hf : f ≠ 0) (v : V)
    (h : algebraicTrace (adjunction v) ≠ 0) :
    f (adjunction v) ≠ 0 := by
  intro hz
  exact h ((trace_zero_iff_explicit f hf (adjunction v)).mp hz)

end CycleQ2LiteralCotangentTrace
