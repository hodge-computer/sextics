import HodgeComputer.Sextic
import HodgeTarget
import HodgeComputer.Constructions.FermatCover.GeneralizedCover
import HodgeComputer.Constructions.FermatCover.SplitSeed

/- Target specialization of fqlx's accepted holdout proof, with Codex assistance
for benediamond. The shared construction and its attribution are retained. -/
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

def target : HodgeComputer.Sextic.Poly := (X 0)*(X 1)*(X 2)*(X 3)*(X 4)*(X 5)
def reflected : HodgeComputer.Sextic.Poly := (X 0)*(X 1)*(X 2)*(X 3)*(X 4)^3*(X 5)
def quotientSource : MvPolynomial (Fin 5) (FermatCoefficientField ℂ) :=
  C ((genericBaseBeta ℂ)^1/(2*(genericBaseAlpha ℂ)^4))*(X 0)*(X 1)*(X 2)*(X 4)

theorem target_partial : integerPartial 0 target = (X 1)*(X 2)*(X 3)*(X 4)*(X 5) := by
  norm_num [integerPartial_apply, target, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff] <;> ring
theorem reflected_partial : integerPartial 0 reflected = (X 1)*(X 2)*(X 3)*(X 4)^3*(X 5) := by
  norm_num [integerPartial_apply, reflected, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff] <;> ring
theorem quotient_partial : integerPartial 0 quotientSource = 1*C ((genericBaseBeta ℂ)^1/(2*(genericBaseAlpha ℂ)^4))*(X 1)*(X 2)*(X 4) := by
  norm_num [integerPartial_apply, quotientSource, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff] <;> ring

private abbrev ρq := quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ .split)

theorem source_binding : (actualCoverJacobian .split).det*quotientCoverFieldMap .split (ρq quotientSource) =
    physicalCoverFieldMap .split (physicalResidueMap .split target)-
      physicalCoverFieldMap .split (physicalResidueMap .split reflected)*(((coverT .split)^2)⁻¹) := by
  rw [actualCoverJacobian_det]
  simp only [target, reflected, quotientSource, map_mul, map_pow, map_neg, map_one, map_ofNat,
    quotientCoverFieldMap_residue_X, quotientCoverFieldMap_residue_C,
    physicalCoverFieldMap_residue_X, map_div₀]
  change (2*(coverAlpha .split)^5*((coverT .split)^2-(coverY .split)^2)/(coverT .split))*(((coverBeta .split)^1/(2*(coverAlpha .split)^4))*(coverX0 .split)*(coverX1 .split)*(coverX2 .split)*((coverY .split)*(coverT .split))) =
    (coverX0 .split)*(coverX1 .split)*(coverX2 .split)*((coverAlpha .split)*(coverT .split))*(coverY .split)*((coverBeta .split)*(coverT .split))-((coverX0 .split)*(coverX1 .split)*(coverX2 .split)*((coverAlpha .split)*(coverT .split))*(coverY .split)^3*((coverBeta .split)*(coverT .split)))*(((coverT .split)^2)⁻¹)
  field_simp [coverAlpha_ne_zero .split,coverT_ne_zero .split] <;> ring

theorem partial_binding : (actualCoverJacobian .split).det*quotientCoverFieldMap .split (ρq (integerPartial 0 quotientSource)) =
    physicalCoverFieldMap .split (physicalResidueMap .split (integerPartial 0 target))-
      physicalCoverFieldMap .split (physicalResidueMap .split (integerPartial 0 reflected))*(((coverT .split)^2)⁻¹) := by
  rw [actualCoverJacobian_det,quotient_partial,target_partial,reflected_partial]
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, map_zero,
    quotientCoverFieldMap_residue_X, quotientCoverFieldMap_residue_C,
    physicalCoverFieldMap_residue_X, map_div₀]
  change (2*(coverAlpha .split)^5*((coverT .split)^2-(coverY .split)^2)/(coverT .split))*(1*((coverBeta .split)^1/(2*(coverAlpha .split)^4))*(coverX1 .split)*(coverX2 .split)*((coverY .split)*(coverT .split))) =
    (coverX1 .split)*(coverX2 .split)*((coverAlpha .split)*(coverT .split))*(coverY .split)*((coverBeta .split)*(coverT .split))-((coverX1 .split)*(coverX2 .split)*((coverAlpha .split)*(coverT .split))*(coverY .split)^3*((coverBeta .split)*(coverT .split)))*(((coverT .split)^2)⁻¹)
  field_simp [coverAlpha_ne_zero .split,coverT_ne_zero .split] <;> ring

theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  change HodgeComputer.HasCertificate (physicalSextic .split) 1 target
  obtain ⟨p⟩ := exists_split_seed
  apply certificate_of_source_pair p target reflected quotientSource (((coverT .split)^2)⁻¹)
  · simpa only [target, pow_one] using ((((((isHomogeneous_X_pow (R := ℂ) (0 : Fin 6) 1).mul (isHomogeneous_X_pow (R := ℂ) (1 : Fin 6) 1)).mul (isHomogeneous_X_pow (R := ℂ) (2 : Fin 6) 1)).mul (isHomogeneous_X_pow (R := ℂ) (3 : Fin 6) 1)).mul (isHomogeneous_X_pow (R := ℂ) (4 : Fin 6) 1)).mul (isHomogeneous_X_pow (R := ℂ) (5 : Fin 6) 1))
  · exact commonCover_trace_inverse_square .split
  · exact source_binding
  · exact partial_binding

end Submission
