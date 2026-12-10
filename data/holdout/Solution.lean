import HodgeComputer.Sextic
import HodgeTarget
import HodgeComputer.Constructions.FermatCover.GeneralizedCover
import HodgeComputer.Constructions.FermatCover.SplitSeed

/-!
The exact protected holdout statement. The moving-conic construction solves
the quotient residue equation for the positive source selected by the
Fermat cover. The concrete cover transport, deck trace, legal clearing, and
finite homogeneous extraction then supply the required certificate.

Original construction by `fqlx` (with OpenAI ChatGPT assistance); target-generalized
assembly in `FermatCover.GeneralizedCover` with OpenAI Codex assistance for `benediamond`.
-/

noncomputable section

namespace Submission

open ResidueCalculus FermatCover FermatCover.Seed MvPolynomial

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero
attribute [local instance] physicalCoordinateRing_isDomain genericCommonCoverRing_isDomain
attribute [local instance] quotient_adjoinRoot_isDomain quotient_charZero
attribute [local instance] commonCoverFunctionField_finite

local instance : CharZero (CommonCoverFunctionField .split) :=
  charZero_of_injective_ringHom (f := algebraMap ℂ (CommonCoverFunctionField .split))
    (algebraMap ℂ (CommonCoverFunctionField .split)).injective

def target : HodgeComputer.Sextic.Poly := X 0 ^ 3 * X 3 ^ 3
def reflected : HodgeComputer.Sextic.Poly := X 0 ^ 3 * X 3 ^ 3 * X 4 ^ 4
def quotientSource : MvPolynomial (Fin 5) (FermatCoefficientField ℂ) :=
  C (1 / (2 * (genericBaseAlpha ℂ) ^ 2)) * X 0 ^ 3 * X 3

theorem target_partial : integerPartial 0 target = 3 * X 0 ^ 2 * X 3 ^ 3 := by
  norm_num [integerPartial_apply, target, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff]
  ring

theorem reflected_partial : integerPartial 0 reflected = 3 * X 0 ^ 2 * X 3 ^ 3 * X 4 ^ 4 := by
  norm_num [integerPartial_apply, reflected, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff]
  ring

theorem quotient_partial :
    integerPartial 0 quotientSource = 3 * C (1 / (2 * (genericBaseAlpha ℂ) ^ 2)) * X 0 ^ 2 * X 3 := by
  norm_num [integerPartial_apply, quotientSource, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff]
  ring

private abbrev ρq := quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ .split)

theorem source_binding :
    (actualCoverJacobian .split).det * quotientCoverFieldMap .split (ρq quotientSource) =
      physicalCoverFieldMap .split (physicalResidueMap .split target) -
        physicalCoverFieldMap .split (physicalResidueMap .split reflected) *
          ((coverT .split ^ 4)⁻¹) := by
  rw [actualCoverJacobian_det]
  simp only [target, reflected, quotientSource, map_mul, map_pow, map_one, map_ofNat,
    quotientCoverFieldMap_residue_X, quotientCoverFieldMap_residue_C,
    physicalCoverFieldMap_residue_X, map_div₀]
  change (2 * coverAlpha .split ^ 5 * (coverT .split ^ 2 - coverY .split ^ 2) / coverT .split) *
      ((1 / (2 * coverAlpha .split ^ 2)) * coverX0 .split ^ 3 *
        (coverY .split ^ 2 + coverT .split ^ 2)) =
    coverX0 .split ^ 3 * (coverAlpha .split * coverT .split) ^ 3 -
      (coverX0 .split ^ 3 * (coverAlpha .split * coverT .split) ^ 3 * coverY .split ^ 4) *
        ((coverT .split ^ 4)⁻¹)
  field_simp [coverAlpha_ne_zero .split, coverT_ne_zero .split]
  ring

theorem partial_binding :
    (actualCoverJacobian .split).det *
        quotientCoverFieldMap .split (ρq (integerPartial 0 quotientSource)) =
      physicalCoverFieldMap .split (physicalResidueMap .split (integerPartial 0 target)) -
        physicalCoverFieldMap .split (physicalResidueMap .split (integerPartial 0 reflected)) *
          ((coverT .split ^ 4)⁻¹) := by
  rw [actualCoverJacobian_det, quotient_partial, target_partial, reflected_partial]
  simp only [map_mul, map_pow, map_one, map_ofNat,
    quotientCoverFieldMap_residue_X, quotientCoverFieldMap_residue_C,
    physicalCoverFieldMap_residue_X, map_div₀]
  change (2 * coverAlpha .split ^ 5 * (coverT .split ^ 2 - coverY .split ^ 2) / coverT .split) *
      (3 * (1 / (2 * coverAlpha .split ^ 2)) * coverX0 .split ^ 2 *
        (coverY .split ^ 2 + coverT .split ^ 2)) =
    3 * coverX0 .split ^ 2 * (coverAlpha .split * coverT .split) ^ 3 -
      (3 * coverX0 .split ^ 2 * (coverAlpha .split * coverT .split) ^ 3 * coverY .split ^ 4) *
        ((coverT .split ^ 4)⁻¹)
  field_simp [coverAlpha_ne_zero .split, coverT_ne_zero .split]
  ring

theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  change HodgeComputer.HasCertificate (physicalSextic .split) 1 target
  obtain ⟨p⟩ := exists_split_seed
  apply certificate_of_source_pair p target reflected quotientSource ((coverT .split ^ 4)⁻¹)
  · exact (isHomogeneous_X_pow (R := ℂ) (0 : Fin 6) 3).mul (isHomogeneous_X_pow (R := ℂ) (3 : Fin 6) 3)
  · exact commonCover_trace_inverse_fourth .split
  · exact source_binding
  · exact partial_binding

end Submission
