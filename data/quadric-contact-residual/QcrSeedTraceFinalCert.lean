import Proposal.QcrSeedTraceCert28
import Proposal.QcrCartierNonexact

/-!
Certificate closing lemmas for the index-28 seed trace. The explicit arithmetic
certificate needed to discharge their hypotheses has not yet been constructed.
-/

set_option autoImplicit false

noncomputable section

namespace QcrSeedTraceFinalCert

open QcrSeedSpecialization QcrSeedTraceBinding QcrSeedTraceFinal
open QcrSeedTraceComplete QcrSeedTraceTheorem QcrSeedTraceCert28
open QcrTraceFormInstance

/-- A cleared numerator and its trace suffice to identify the candidate. -/
theorem candidate_identity_of_cleared_trace
    (d : SeedFunctionField) (b : SeedGenericCurve) (hd : d ≠ 0)
    (hb : seedChartJacobian.det ^ 3 * b =
      algebraMap SeedFunctionField SeedGenericCurve d *
        seedClearedDifferentialNumerator ⟨28, by decide⟩)
    (ht : Algebra.trace SeedFunctionField SeedGenericCurve b =
      d * algebraMap (Polynomial SeedField) SeedFunctionField seedTraceCandidateNumerator) :
    algebraMap (Polynomial SeedField) SeedFunctionField seedTraceCandidateNumerator =
      seedProjectionParameter ^ 9 * seedTraceScalar ⟨28, by decide⟩ := by
  have h := congrArg (fun z : SeedGenericCurve ↦
    (↑(seedChartJacobianUnit⁻¹) : SeedGenericCurve) ^ 3 * z) hb
  rw [← mul_assoc, ← mul_pow, ← seedChartJacobianUnit_val, Units.inv_mul,
    one_pow, one_mul] at h
  rw [mul_left_comm, ← Algebra.smul_def] at h
  rw [h, map_smul, smul_eq_mul, ← seedTraceScalar_jacobian_ratio] at ht
  exact (mul_left_cancel₀ hd ht).symm

/-- The existing binding construction applied to the candidate identity. -/
theorem exists_concreteSeedBinding_of_candidate_identity
    (h : algebraMap (Polynomial SeedField) SeedFunctionField seedTraceCandidateNumerator =
      seedProjectionParameter ^ 9 * seedTraceScalar ⟨28, by decide⟩) :
    ∃ B : QcrTraceFormInstance.ConcreteSeedBinding QcrSeedTraceTheorem.concreteSpreadModel,
      B.seedTraceValue = 58 :=
  QcrSeedTraceTheorem.concreteSeedBinding_of_candidate_identity h

/-- A binding with the certified value gives uniform reduced nonvanishing. -/
theorem reducedTargetNonvanishing_of_binding
    (h : ∃ B : QcrTraceFormInstance.ConcreteSeedBinding
      QcrSeedTraceTheorem.concreteSpreadModel, B.seedTraceValue = 58) :
    QcrCartierNonexact.ReducedTargetNonvanishing QcrSeedTraceTheorem.concreteSpreadModel := by
  obtain ⟨B, hB⟩ := h
  exact concreteOmegaModP_ne_zero_of_seed B (by rw [hB]; decide +kernel)

end QcrSeedTraceFinalCert
