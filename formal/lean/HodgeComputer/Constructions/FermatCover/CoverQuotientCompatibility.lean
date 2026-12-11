import HodgeComputer.Constructions.FermatCover.CoverDifferentials
import HodgeComputer.Constructions.FermatCover.QuotientDerivatives
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials

/-!
Compatibility of the inverse-Jacobian derivations with the weighted quotient
residue field, and binding of the distinguished normal derivatives (`∂/∂X0` and
`∂²/∂X0²`) between the physical and quotient equations.

Adapted from `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT
assistance) and `DiamondJM`'s paired-coupling specialization (with Claude Code
assistance).
-/

noncomputable section

namespace FermatCover

open scoped BigOperators
open MvPolynomial ResidueCalculus

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero
attribute [local instance] physicalCoordinateRing_isDomain genericCommonCoverRing_isDomain
attribute [local instance] quotient_adjoinRoot_isDomain quotient_charZero

local instance coverQuotientCompatibility_intCommonAlgebra (c : Coupling) :
    Algebra ℤ (CommonCoverFunctionField c) := Ring.toIntAlgebra _
local instance coverQuotientCompatibility_intQuotientAlgebra (c : Coupling) :
    Algebra ℤ (GenericQuotientField c) := Ring.toIntAlgebra _

local instance coverQuotientCompatibility_commonCharZero (c : Coupling) :
    CharZero (CommonCoverFunctionField c) :=
  charZero_of_injective_ringHom (f := algebraMap ℂ (CommonCoverFunctionField c))
    (algebraMap ℂ (CommonCoverFunctionField c)).injective

theorem coverQuotientTangent_beta (c : Coupling) (j : Fin 4) :
    coverQuotientTangent c j.castSucc (coverBeta c) = 0 := by
  have h := coverQuotientTangent_coordinate c j.castSucc (Fin.last 4)
  have hj : (Fin.last 4 : Fin 5) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  rw [show coverQuotientCoordinate c (Fin.last 4) = coverBeta c by rfl, ite_eq_right hj] at h
  exact h

theorem coverQuotientTangent_alpha (c : Coupling) (j : Fin 4) :
    coverQuotientTangent c j.castSucc (coverAlpha c) = 0 := by
  rw [fermat_cover_passive_derivative (coverQuotientTangent c j.castSucc)
    (coverAlpha c) (coverBeta c) (cover_fermat_relation c) (coverAlpha_ne_zero c),
    coverQuotientTangent_beta]
  simp

theorem coverQuotientTangent_base (c : Coupling) (j : Fin 4) (r : FermatCoefficientField ℂ) :
    coverQuotientTangent c j.castSucc
      (algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c) r) = 0 := by
  apply fermatCoefficient_derivation_zero
    (coverQuotientTangent c j.castSucc)
    (algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c))
  · intro a
    rw [← IsScalarTower.algebraMap_apply]
    exact coverQuotientTangent_constant c j.castSucc a
  · exact coverQuotientTangent_alpha c j
  · exact coverQuotientTangent_beta c j

def coverQuotientResidueMap (c : Coupling) :
    MvPolynomial (Fin 5) (FermatCoefficientField ℂ) →+* CommonCoverFunctionField c :=
  (quotientCoverFieldMap c).comp (quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ c))

@[simp] theorem coverQuotientResidueMap_C (c : Coupling) (r : FermatCoefficientField ℂ) :
    coverQuotientResidueMap c (MvPolynomial.C r) =
      algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c) r := by
  simp only [coverQuotientResidueMap, RingHom.comp_apply, quotientResidueMap_C,
    quotientCoverFieldMap_coefficient]

@[simp] theorem coverQuotientResidueMap_X_zero (c : Coupling) :
    coverQuotientResidueMap c (MvPolynomial.X 0) = coverX0 c := by
  simp only [coverQuotientResidueMap, RingHom.comp_apply, quotientResidueMap_X_zero,
    quotientRoot, quotientCoverFieldMap_root]

@[simp] theorem coverQuotientResidueMap_X_succ (c : Coupling) (i : Fin 4) :
    coverQuotientResidueMap c (MvPolynomial.X i.succ) =
      coverQuotientCoordinate c i.castSucc := by
  simp only [coverQuotientResidueMap, RingHom.comp_apply,
    quotientResidueMap_X_succ, quotientParameter, quotientCoverFieldMap_parameter]
  fin_cases i <;> rfl

theorem coverQuotientResidueMap_equation (c : Coupling) :
    coverQuotientResidueMap c
      (weightedHypersurface (genericBaseAlpha ℂ) (genericSecond ℂ c)) = 0 := by
  have h := (quotientResidueMap_kernel (genericBaseAlpha ℂ) (genericSecond ℂ c)
    (weightedHypersurface (genericBaseAlpha ℂ) (genericSecond ℂ c))).mpr (dvd_refl _)
  simp only [coverQuotientResidueMap, RingHom.comp_apply, h, map_zero]

theorem coverQuotientResidueMap_normal_ne_zero (c : Coupling) :
    coverQuotientResidueMap c
      (integerPartial 0 (weightedHypersurface (genericBaseAlpha ℂ) (genericSecond ℂ c))) ≠ 0 :=
  (_root_.map_ne_zero (G₀ := GenericQuotientField c) (M₀' := CommonCoverFunctionField c)
    (quotientCoverFieldMap c)).2
    (quotient_normal_ne_zero (genericBaseAlpha ℂ) (genericSecond ℂ c))

theorem coverQuotientTangent_root (c : Coupling) (j : Fin 4) :
    coverQuotientTangent c j.castSucc (coverX0 c) =
      -coverQuotientResidueMap c
        (integerPartial j.succ (weightedHypersurface (genericBaseAlpha ℂ) (genericSecond ℂ c))) /
        coverQuotientResidueMap c
          (integerPartial 0 (weightedHypersurface (genericBaseAlpha ℂ) (genericSecond ℂ c))) := by
  have h := derivation_polynomial_ringHom_chain (coverQuotientTangent c j.castSucc)
    (coverQuotientResidueMap c) (by
      intro r
      rw [coverQuotientResidueMap_C]
      exact coverQuotientTangent_base c j r)
    (weightedHypersurface (genericBaseAlpha ℂ) (genericSecond ℂ c))
  rw [coverQuotientResidueMap_equation, map_zero, Fin.sum_univ_succ] at h
  simp only [coverQuotientResidueMap_X_zero, coverQuotientResidueMap_X_succ,
    coverQuotientTangent_coordinate, Fin.castSucc_inj] at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  apply (eq_div_iff (coverQuotientResidueMap_normal_ne_zero c)).mpr
  simp only [integerPartial_apply]
  linear_combination -h

theorem coverQuotientTangent_compatible (c : Coupling) (j : Fin 4)
    (r : GenericQuotientField c) :
    coverQuotientTangent c j.castSucc (quotientCoverFieldMap c r) =
      quotientCoverFieldMap c
        (quotientTangent (genericBaseAlpha ℂ) (genericSecond ℂ c) j r) := by
  apply derivation_intertwines_quotient_fraction
    (quotientProjection (genericBaseAlpha ℂ) (genericSecond ℂ c))
    (quotientProjection_surjective (genericBaseAlpha ℂ) (genericSecond ℂ c))
    (quotientCoverFieldMap c)
    (quotientTangent (genericBaseAlpha ℂ) (genericSecond ℂ c) j)
    (coverQuotientTangent c j.castSucc)
  · intro a
    change coverQuotientTangent c j.castSucc
      (quotientCoverFieldMap c (quotientResidueMap _ _ (MvPolynomial.C a))) =
      quotientCoverFieldMap c (quotientTangent _ _ j
        (quotientResidueMap _ _ (MvPolynomial.C a)))
    simp only [quotientResidueMap_C, quotientCoverFieldMap_coefficient,
      quotientTangent_algebraMap, map_zero, coverQuotientTangent_base]
  · intro i
    change coverQuotientTangent c j.castSucc (coverQuotientResidueMap c (MvPolynomial.X i)) =
      quotientCoverFieldMap c (quotientTangent _ _ j
        (quotientResidueMap _ _ (MvPolynomial.X i)))
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [coverQuotientResidueMap_X_zero, quotientResidueMap_X_zero,
        quotientTangent_root,
        map_div₀ (G₀ := GenericQuotientField c) (G₀' := CommonCoverFunctionField c)
          (quotientCoverFieldMap c),
        RingHom.map_neg, coverQuotientTangent_root]
      rfl
    · rw [coverQuotientResidueMap_X_succ, quotientResidueMap_X_succ,
        quotientTangent_parameter, coverQuotientTangent_coordinate]
      simp only [Fin.castSucc_inj]
      split_ifs <;> simp

section NormalBinding

variable {R : Type*} [CommRing R]

theorem cover_physical_normal_polynomial (c : Coupling) :
    integerPartial 0 (physicalSextic (R := R) c) =
      6 * X 0 ^ 5 + 3 * X 0 ^ 2 * X 1 * X 3 * X 4 := by
  cases c <;>
    (norm_num [integerPartial_apply, physicalSextic, MvPolynomial.pderiv_pow,
       MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff]; ring)

theorem cover_physical_second_normal_polynomial (c : Coupling) :
    integerPartial 0 (integerPartial 0 (physicalSextic (R := R) c)) =
      30 * X 0 ^ 4 + 6 * X 0 * X 1 * X 3 * X 4 := by
  rw [cover_physical_normal_polynomial]
  have hthree : MvPolynomial.pderiv (0 : Fin 6) (3 : MvPolynomial (Fin 6) R) = 0 :=
    Derivation.map_natCast _ 3
  have hsix : MvPolynomial.pderiv (0 : Fin 6) (6 : MvPolynomial (Fin 6) R) = 0 :=
    Derivation.map_natCast _ 6
  norm_num [integerPartial_apply, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff, hthree, hsix]
  ring

theorem cover_quotient_normal_polynomial (alpha beta : R) :
    integerPartial 0 (weightedHypersurface alpha beta) =
      6 * X 0 ^ 5 + 3 * C alpha * X 0 ^ 2 * X 1 * X 4 := by
  have hthree : MvPolynomial.pderiv (0 : Fin 5) (3 : MvPolynomial (Fin 5) R) = 0 :=
    Derivation.map_natCast _ 3
  norm_num [integerPartial_apply, weightedHypersurface, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff, hthree]
  ring

theorem cover_quotient_second_normal_polynomial (alpha beta : R) :
    integerPartial 0 (integerPartial 0 (weightedHypersurface alpha beta)) =
      30 * X 0 ^ 4 + 6 * C alpha * X 0 * X 1 * X 4 := by
  rw [cover_quotient_normal_polynomial]
  have hthree : MvPolynomial.pderiv (0 : Fin 5) (3 : MvPolynomial (Fin 5) R) = 0 :=
    Derivation.map_natCast _ 3
  have hsix : MvPolynomial.pderiv (0 : Fin 5) (6 : MvPolynomial (Fin 5) R) = 0 :=
    Derivation.map_natCast _ 6
  norm_num [integerPartial_apply, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply, Fin.ext_iff, hthree, hsix]
  ring

@[simp] theorem physicalCoverFieldMap_residue_X (c : Coupling) (i : Fin 6) :
    physicalCoverFieldMap c (physicalResidueMap c (X i)) =
      ![coverX0 c, coverX1 c, coverX2 c, coverAlpha c * coverT c, coverY c,
        coverBeta c * coverT c] i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [physicalResidueMap_X_zero, physicalCoverFieldMap_root]
    rfl
  · rw [physicalResidueMap_X_succ, physicalCoverFieldMap_parameter]
    rfl

@[simp] theorem quotientCoverFieldMap_residue_X (c : Coupling) (i : Fin 5) :
    quotientCoverFieldMap c (quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ c) (X i)) =
      ![coverX0 c, coverX1 c, coverX2 c, coverY c ^ 2 + coverT c ^ 2, coverY c * coverT c] i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [quotientResidueMap_X_zero]
    exact quotientCoverFieldMap_root c
  · rw [quotientResidueMap_X_succ]
    exact quotientCoverFieldMap_parameter c j

@[simp] theorem quotientCoverFieldMap_residue_C (c : Coupling) (r : FermatCoefficientField ℂ) :
    quotientCoverFieldMap c (quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ c) (C r)) =
      algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c) r := by
  rw [quotientResidueMap_C, quotientCoverFieldMap_coefficient]

theorem cover_physical_normal_value (c : Coupling) :
    physicalCoverFieldMap c (physicalResidueMap c (integerPartial 0 (physicalSextic c))) =
      6 * coverX0 c ^ 5 + 3 * coverX0 c ^ 2 * coverX1 c * (coverAlpha c * coverT c) * coverY c := by
  rw [cover_physical_normal_polynomial]
  simp only [map_add, map_mul, map_pow, map_ofNat, physicalCoverFieldMap_residue_X]
  rfl

theorem cover_physical_second_normal_value (c : Coupling) :
    physicalCoverFieldMap c
        (physicalResidueMap c (integerPartial 0 (integerPartial 0 (physicalSextic c)))) =
      30 * coverX0 c ^ 4 + 6 * coverX0 c * coverX1 c * (coverAlpha c * coverT c) * coverY c := by
  rw [cover_physical_second_normal_polynomial]
  simp only [map_add, map_mul, map_pow, map_ofNat, physicalCoverFieldMap_residue_X]
  rfl

theorem cover_quotient_normal_value (c : Coupling) :
    quotientCoverFieldMap c
        (quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ c)
          (integerPartial 0 (weightedHypersurface (genericBaseAlpha ℂ) (genericSecond ℂ c)))) =
      6 * coverX0 c ^ 5 + 3 * coverAlpha c * coverX0 c ^ 2 * coverX1 c * (coverY c * coverT c) := by
  rw [cover_quotient_normal_polynomial]
  simp only [map_add, map_mul, map_pow, map_ofNat,
    quotientCoverFieldMap_residue_X, quotientCoverFieldMap_residue_C]
  rfl

theorem cover_quotient_second_normal_value (c : Coupling) :
    quotientCoverFieldMap c
        (quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ c)
          (integerPartial 0 (integerPartial 0
            (weightedHypersurface (genericBaseAlpha ℂ) (genericSecond ℂ c))))) =
      30 * coverX0 c ^ 4 + 6 * coverAlpha c * coverX0 c * coverX1 c * (coverY c * coverT c) := by
  rw [cover_quotient_second_normal_polynomial]
  simp only [map_add, map_mul, map_pow, map_ofNat,
    quotientCoverFieldMap_residue_X, quotientCoverFieldMap_residue_C]
  rfl

/-- Both coordinate maps fix the distinguished normal coordinate `X0`. -/
theorem cover_normal_binding (c : Coupling) :
    quotientCoverFieldMap c
        (quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ c)
          (integerPartial 0 (weightedHypersurface (genericBaseAlpha ℂ) (genericSecond ℂ c)))) =
      physicalCoverFieldMap c (physicalResidueMap c (integerPartial 0 (physicalSextic c))) := by
  rw [cover_quotient_normal_value, cover_physical_normal_value]
  ring

theorem cover_second_normal_binding (c : Coupling) :
    quotientCoverFieldMap c
        (quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ c)
          (integerPartial 0 (integerPartial 0
            (weightedHypersurface (genericBaseAlpha ℂ) (genericSecond ℂ c))))) =
      physicalCoverFieldMap c
        (physicalResidueMap c (integerPartial 0 (integerPartial 0 (physicalSextic c)))) := by
  rw [cover_quotient_second_normal_value, cover_physical_second_normal_value]
  ring

theorem cover_physical_normal_ne_zero (c : Coupling) :
    physicalCoverFieldMap c (physicalResidueMap c (integerPartial 0 (physicalSextic c))) ≠ 0 :=
  (map_ne_zero (physicalCoverFieldMap c)).2 (physical_normal_ne_zero c)

end NormalBinding

end FermatCover
end
