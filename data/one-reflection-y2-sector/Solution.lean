import HodgeComputer.Sextic
import HodgeTarget
import HodgeComputer.Constructions.FermatCover.GeneralizedCover
import Proposal.CurveSeed

/-!
Adapted for `one-reflection-y2-sector` from `fqlx`'s accepted Fermat-cover
proof (prepared with OpenAI ChatGPT assistance), using the parameterized
`FermatCover` library (`Coupling.paired`) and the paired conic seed in
`Proposal.CurveSeed`. Adaptation prepared with Claude Code assistance for
`DiamondJM`.
-/

noncomputable section

namespace Submission

open ResidueCalculus FermatCover FermatCover.Seed MvPolynomial

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero
attribute [local instance] physicalCoordinateRing_isDomain genericCommonCoverRing_isDomain
attribute [local instance] quotient_adjoinRoot_isDomain quotient_charZero
attribute [local instance] commonCoverFunctionField_finite

local instance : CharZero (CommonCoverFunctionField .paired) :=
  charZero_of_injective_ringHom (f := algebraMap ℂ (CommonCoverFunctionField .paired))
    (algebraMap ℂ (CommonCoverFunctionField .paired)).injective

def target : HodgeComputer.Sextic.Poly := X 0 ^ 3 * X 3 * X 4 * X 5
def companion : HodgeComputer.Sextic.Poly := X 0 ^ 3 * X 3 * X 4 ^ 3 * X 5
def quotientSource : MvPolynomial (Fin 5) (FermatCoefficientField ℂ) :=
  C ((genericBaseBeta ℂ) / (2 * (genericBaseAlpha ℂ) ^ 4)) * X 0 ^ 3 * X 4

theorem target_partial : integerPartial 0 target = 3 * X 0 ^ 2 * X 3 * X 4 * X 5 := by
  norm_num [integerPartial_apply, target, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff]
  ring

theorem companion_partial : integerPartial 0 companion = 3 * X 0 ^ 2 * X 3 * X 4 ^ 3 * X 5 := by
  norm_num [integerPartial_apply, companion, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff]
  ring

theorem quotient_partial :
    integerPartial 0 quotientSource =
      3 * C ((genericBaseBeta ℂ) / (2 * (genericBaseAlpha ℂ) ^ 4)) * X 0 ^ 2 * X 4 := by
  norm_num [integerPartial_apply, quotientSource, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff]
  ring

private abbrev ρq := quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ .paired)

theorem source_binding :
    (actualCoverJacobian .paired).det * quotientCoverFieldMap .paired (ρq quotientSource) =
      physicalCoverFieldMap .paired (physicalResidueMap .paired target) -
        physicalCoverFieldMap .paired (physicalResidueMap .paired companion) *
          ((coverT .paired ^ 2)⁻¹) := by
  rw [actualCoverJacobian_det]
  simp only [target, companion, quotientSource, map_mul, map_pow, map_ofNat,
    quotientCoverFieldMap_residue_X, quotientCoverFieldMap_residue_C,
    physicalCoverFieldMap_residue_X, map_div₀]
  change (2 * coverAlpha .paired ^ 5 * (coverT .paired ^ 2 - coverY .paired ^ 2) / coverT .paired) *
      ((coverBeta .paired / (2 * coverAlpha .paired ^ 4)) * coverX0 .paired ^ 3 *
        (coverY .paired * coverT .paired)) =
    coverX0 .paired ^ 3 * (coverAlpha .paired * coverT .paired) * coverY .paired *
        (coverBeta .paired * coverT .paired) -
      (coverX0 .paired ^ 3 * (coverAlpha .paired * coverT .paired) * coverY .paired ^ 3 *
        (coverBeta .paired * coverT .paired)) * ((coverT .paired ^ 2)⁻¹)
  field_simp [coverAlpha_ne_zero .paired, coverT_ne_zero .paired]

theorem partial_binding :
    (actualCoverJacobian .paired).det *
        quotientCoverFieldMap .paired (ρq (integerPartial 0 quotientSource)) =
      physicalCoverFieldMap .paired (physicalResidueMap .paired (integerPartial 0 target)) -
        physicalCoverFieldMap .paired (physicalResidueMap .paired (integerPartial 0 companion)) *
          ((coverT .paired ^ 2)⁻¹) := by
  rw [actualCoverJacobian_det, quotient_partial, target_partial, companion_partial]
  simp only [map_mul, map_pow, map_ofNat,
    quotientCoverFieldMap_residue_X, quotientCoverFieldMap_residue_C,
    physicalCoverFieldMap_residue_X, map_div₀]
  change (2 * coverAlpha .paired ^ 5 * (coverT .paired ^ 2 - coverY .paired ^ 2) / coverT .paired) *
      (3 * (coverBeta .paired / (2 * coverAlpha .paired ^ 4)) * coverX0 .paired ^ 2 *
        (coverY .paired * coverT .paired)) =
    3 * coverX0 .paired ^ 2 * (coverAlpha .paired * coverT .paired) * coverY .paired *
        (coverBeta .paired * coverT .paired) -
      (3 * coverX0 .paired ^ 2 * (coverAlpha .paired * coverT .paired) * coverY .paired ^ 3 *
        (coverBeta .paired * coverT .paired)) * ((coverT .paired ^ 2)⁻¹)
  field_simp [coverAlpha_ne_zero .paired, coverT_ne_zero .paired]

theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  change HodgeComputer.HasCertificate (physicalSextic .paired) 1 target
  obtain ⟨p⟩ := OneReflectionSeed.exists_paired_seed
  apply certificate_of_source_pair p target companion quotientSource ((coverT .paired ^ 2)⁻¹)
  · exact ((((isHomogeneous_X_pow (R := ℂ) (0 : Fin 6) 3).mul
      (isHomogeneous_X ℂ (3 : Fin 6))).mul
      (isHomogeneous_X ℂ (4 : Fin 6))).mul
      (isHomogeneous_X ℂ (5 : Fin 6)))
  · exact commonCover_trace_inverse_square .paired
  · exact source_binding
  · exact partial_binding

end Submission
