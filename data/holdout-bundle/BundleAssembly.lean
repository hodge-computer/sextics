import HodgeComputer.Sextic
import HodgeComputer.CertificateOperations
import HodgeComputer.Constructions.FermatCover.GeneralizedCover
import HodgeComputer.Constructions.FermatCover.SplitSeed

/-!
The unchanged holdout-bundle target and certificate addition. The first
summand is supplied by `fqlx`'s accepted Fermat-cover construction (via
`FermatCover.certificate_of_source_pair`). Addition uses the shared
`HodgeComputer.HasCertificate.add` operation.

Prepared with OpenAI ChatGPT collaborating-agent assistance.
-/

noncomputable section
open HodgeComputer.Sextic

namespace HoldoutBundle

open HodgeComputer HodgeTestbed ResidueCalculus FermatCover FermatCover.Seed MvPolynomial
open scoped BigOperators

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero
attribute [local instance] physicalCoordinateRing_isDomain genericCommonCoverRing_isDomain
attribute [local instance] quotient_adjoinRoot_isDomain quotient_charZero
attribute [local instance] commonCoverFunctionField_finite

local instance : CharZero (CommonCoverFunctionField .split) :=
  charZero_of_injective_ringHom (f := algebraMap ℂ (CommonCoverFunctionField .split))
    (algebraMap ℂ (CommonCoverFunctionField .split)).injective

def holdoutSource : HodgeComputer.Sextic.Poly := X 0 ^ 3 * X 3 ^ 3

theorem holdoutSource_isHomogeneous : holdoutSource.IsHomogeneous 6 :=
  (isHomogeneous_X_pow (R := ℂ) (0 : Fin 6) 3).mul (isHomogeneous_X_pow (R := ℂ) (3 : Fin 6) 3)

def Astar : HodgeComputer.Sextic.Poly := X 0 ^ 3 * X 3 * X 4 ^ 2

def Abundle : HodgeComputer.Sextic.Poly := holdoutSource + Astar

theorem Astar_isHomogeneous : Astar.IsHomogeneous 6 :=
  ((isHomogeneous_X_pow (R := ℂ) (0 : Fin 6) 3).mul
    (isHomogeneous_X ℂ (3 : Fin 6))).mul
      (isHomogeneous_X_pow (R := ℂ) (4 : Fin 6) 2)

theorem Abundle_isHomogeneous : Abundle.IsHomogeneous 6 :=
  holdoutSource_isHomogeneous.add Astar_isHomogeneous

private def firstReflected : HodgeComputer.Sextic.Poly := X 0 ^ 3 * X 3 ^ 3 * X 4 ^ 4
private def firstQuotientSource : MvPolynomial (Fin 5) (FermatCoefficientField ℂ) :=
  C (1 / (2 * (genericBaseAlpha ℂ) ^ 2)) * X 0 ^ 3 * X 3

private theorem firstTarget_partial : integerPartial 0 holdoutSource = 3 * X 0 ^ 2 * X 3 ^ 3 := by
  norm_num [integerPartial_apply, holdoutSource, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff]
  ring

private theorem firstReflected_partial :
    integerPartial 0 firstReflected = 3 * X 0 ^ 2 * X 3 ^ 3 * X 4 ^ 4 := by
  norm_num [integerPartial_apply, firstReflected, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff]
  ring

private theorem firstQuotient_partial :
    integerPartial 0 firstQuotientSource =
      3 * C (1 / (2 * (genericBaseAlpha ℂ) ^ 2)) * X 0 ^ 2 * X 3 := by
  norm_num [integerPartial_apply, firstQuotientSource, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff]
  ring

theorem first_summand_certificate :
    HasCertificate (physicalSextic .split) 1 holdoutSource := by
  obtain ⟨p⟩ := exists_split_seed
  apply certificate_of_source_pair p holdoutSource firstReflected firstQuotientSource
    ((coverT .split ^ 4)⁻¹)
  · exact holdoutSource_isHomogeneous
  · exact commonCover_trace_inverse_fourth .split
  · rw [actualCoverJacobian_det]
    simp only [holdoutSource, firstReflected, firstQuotientSource, map_mul, map_pow, map_one,
      map_ofNat, quotientCoverFieldMap_residue_X, quotientCoverFieldMap_residue_C,
      physicalCoverFieldMap_residue_X, map_div₀]
    change (2 * coverAlpha .split ^ 5 * (coverT .split ^ 2 - coverY .split ^ 2) / coverT .split) *
        ((1 / (2 * coverAlpha .split ^ 2)) * coverX0 .split ^ 3 *
          (coverY .split ^ 2 + coverT .split ^ 2)) =
      coverX0 .split ^ 3 * (coverAlpha .split * coverT .split) ^ 3 -
        (coverX0 .split ^ 3 * (coverAlpha .split * coverT .split) ^ 3 * coverY .split ^ 4) *
          ((coverT .split ^ 4)⁻¹)
    field_simp [coverAlpha_ne_zero .split, coverT_ne_zero .split]
    ring
  · rw [actualCoverJacobian_det, firstQuotient_partial, firstTarget_partial, firstReflected_partial]
    simp only [map_mul, map_pow, map_one, map_ofNat, quotientCoverFieldMap_residue_X,
      quotientCoverFieldMap_residue_C, physicalCoverFieldMap_residue_X, map_div₀]
    change (2 * coverAlpha .split ^ 5 * (coverT .split ^ 2 - coverY .split ^ 2) / coverT .split) *
        (3 * (1 / (2 * coverAlpha .split ^ 2)) * coverX0 .split ^ 2 *
          (coverY .split ^ 2 + coverT .split ^ 2)) =
      3 * coverX0 .split ^ 2 * (coverAlpha .split * coverT .split) ^ 3 -
        (3 * coverX0 .split ^ 2 * (coverAlpha .split * coverT .split) ^ 3 * coverY .split ^ 4) *
          ((coverT .split ^ 4)⁻¹)
    field_simp [coverAlpha_ne_zero .split, coverT_ne_zero .split]
    ring

theorem bundle_certificate_of_star
    (hstar : HasCertificate (physicalSextic .split) 1 Astar) :
    HasCertificate (physicalSextic .split) 1 Abundle :=
  HasCertificate.add first_summand_certificate hstar

end HoldoutBundle
