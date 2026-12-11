import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeComputer.Constructions.ResidueCalculus.AlgebraicFields
import HodgeComputer.Constructions.FermatCover.CoverEmbeddings

/-!
The coupling-parameterized physical function field, weighted quotient function
field, and common-cover function field, together with finiteness of the common
cover over the physical field and the displayed cover coordinates.

Adapted from `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT
assistance) and `DiamondJM`'s paired-coupling specialization (with Claude Code
assistance).
-/

noncomputable section

namespace FermatCover

open Polynomial Algebra Cardinal ResidueCalculus

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero

abbrev PhysicalCoordinateRing (c : Coupling) := AdjoinRoot (physicalPolynomial (R := ℂ) c)
abbrev PhysicalFunctionField (c : Coupling) := FractionRing (PhysicalCoordinateRing c)
abbrev CommonCoverFunctionField (c : Coupling) := FractionRing (GenericCommonCoverRing ℂ c)

private theorem complex_I_six : (Complex.I : ℂ) ^ 6 = -1 := by
  rw [show 6 = 2 * 3 by decide, pow_mul, Complex.I_sq]
  norm_num

theorem physicalCoordinateRing_isDomain (c : Coupling) : IsDomain (PhysicalCoordinateRing c) :=
  AdjoinRoot.isDomain_of_prime
    (physicalPolynomial_irreducible c Complex.I complex_I_six).prime

theorem genericCommonCoverRing_isDomain (c : Coupling) : IsDomain (GenericCommonCoverRing ℂ c) := by
  apply commonCover_adjoinRoot_isDomain
    (genericBaseAlpha ℂ) (genericSecond ℂ c)
    (algebraMap ℂ (FermatCoefficientField ℂ) Complex.I)
  rw [← map_pow, complex_I_six, map_neg, map_one]

attribute [local instance] physicalCoordinateRing_isDomain genericCommonCoverRing_isDomain

def physicalCoordinateFieldMap (c : Coupling) :
    PhysicalCoordinateRing c →+* CommonCoverFunctionField c :=
  (algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)).comp
    (physicalGenericCoverMap ℂ c)

theorem physicalCoordinateFieldMap_injective (c : Coupling) :
    Function.Injective (physicalCoordinateFieldMap c) := by
  intro a b h
  apply physicalGenericCoverMap_injective (K := ℂ) c
  exact IsFractionRing.injective (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c) h

/-- The physical embedding extended to the actual residue function fields. -/
def physicalCoverFieldMap (c : Coupling) :
    PhysicalFunctionField c →+* CommonCoverFunctionField c :=
  IsFractionRing.lift (K := PhysicalFunctionField c) (g := physicalCoordinateFieldMap c)
    (physicalCoordinateFieldMap_injective c)

@[simp] theorem physicalCoverFieldMap_coordinateRing (c : Coupling)
    (r : PhysicalCoordinateRing c) :
    physicalCoverFieldMap c (algebraMap (PhysicalCoordinateRing c) (PhysicalFunctionField c) r) =
      algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
        (physicalGenericCoverMap ℂ c r) := by
  simp [physicalCoverFieldMap, physicalCoordinateFieldMap, RingHom.comp_apply]

@[simp] theorem physicalCoverFieldMap_coefficient (c : Coupling) (z : ℂ) :
    physicalCoverFieldMap c (algebraMap ℂ (PhysicalFunctionField c) z) =
      algebraMap ℂ (CommonCoverFunctionField c) z := by
  rw [IsScalarTower.algebraMap_apply ℂ (PhysicalCoordinateRing c) (PhysicalFunctionField c),
    physicalCoverFieldMap_coordinateRing, physicalGenericCoverMap_coefficient,
    ← IsScalarTower.algebraMap_apply]

/-- The physical-base algebra structure on the common cover function field. -/
noncomputable instance physicalCoverFieldAlgebra (c : Coupling) :
    Algebra (PhysicalFunctionField c) (CommonCoverFunctionField c) :=
  (physicalCoverFieldMap c).toAlgebra

instance physicalCoverField_scalarTower (c : Coupling) :
    IsScalarTower ℂ (PhysicalFunctionField c) (CommonCoverFunctionField c) :=
  IsScalarTower.of_algebraMap_eq (fun z => (physicalCoverFieldMap_coefficient c z).symm)

theorem fermatBaseRing_trdeg :
    trdeg ℂ (FermatBaseRing ℂ) = 1 := by
  let : Module.Finite (Polynomial ℂ) (FermatBaseRing ℂ) :=
    Polynomial.Monic.finite_adjoinRoot fermatCurvePolynomial_monic
  let : FaithfulSMul (Polynomial ℂ) (FermatBaseRing ℂ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fermat_base_of_injective
  have h := trdeg_add_eq ℂ (Polynomial ℂ) (A := FermatBaseRing ℂ)
  simpa only [trdeg_eq_zero, add_zero, Polynomial.trdeg_of_isDomain] using h.symm

theorem fermatCoefficientField_trdeg :
    trdeg ℂ (FermatCoefficientField ℂ) = 1 := by
  rw [fractionRing_trdeg, fermatBaseRing_trdeg]

theorem physicalFunctionField_trdeg (c : Coupling) : trdeg ℂ (PhysicalFunctionField c) = 5 := by
  apply monic_hypersurface_field_trdeg
    (physicalPolynomial (R := ℂ) c) (physicalPolynomial_monic c)
  exact ne_of_gt ((physicalPolynomial_monic c).degree_pos_of_not_isUnit
    (physicalPolynomial_irreducible c Complex.I complex_I_six).not_isUnit)

theorem commonCoverFunctionField_trdeg (c : Coupling) :
    trdeg ℂ (CommonCoverFunctionField c) = 5 := by
  have hdeg :
      (commonCoverPolynomial (genericBaseAlpha ℂ) (genericSecond ℂ c)).degree ≠ 0 := by
    apply ne_of_gt
    apply (commonCoverPolynomial_monic _ _).degree_pos_of_not_isUnit
    apply (commonCoverPolynomial_irreducible _ _
      (algebraMap ℂ (FermatCoefficientField ℂ) Complex.I) ?_).not_isUnit
    rw [← map_pow, complex_I_six, map_neg, map_one]
  rw [monic_hypersurface_relative_trdeg _ (commonCoverPolynomial_monic _ _) hdeg,
    fermatCoefficientField_trdeg]
  norm_num

theorem commonCoverFunctionField_essFiniteType (c : Coupling) :
    Algebra.EssFiniteType ℂ (CommonCoverFunctionField c) := by
  let : Algebra.EssFiniteType ℂ (FermatCoefficientField ℂ) :=
    fractionRing_essFiniteType ℂ (FermatBaseRing ℂ)
  exact monic_hypersurface_relative_essFiniteType
    (commonCoverPolynomial (genericBaseAlpha ℂ) (genericSecond ℂ c))

/-- The common residue field is finite over the physical residue field. -/
theorem commonCoverFunctionField_finite (c : Coupling) :
    Module.Finite (PhysicalFunctionField c) (CommonCoverFunctionField c) := by
  let : Algebra.EssFiniteType ℂ (CommonCoverFunctionField c) :=
    commonCoverFunctionField_essFiniteType c
  apply finite_of_same_finite_trdeg (K := ℂ)
  · rw [physicalFunctionField_trdeg]
    exact Cardinal.natCast_lt_aleph0
  · rw [physicalFunctionField_trdeg, commonCoverFunctionField_trdeg]

section QuotientCoverField

attribute [local instance] quotient_adjoinRoot_isDomain

abbrev GenericQuotientRing (c : Coupling) :=
  AdjoinRoot (quotientPolynomial (genericBaseAlpha ℂ) (genericSecond ℂ c))

abbrev GenericQuotientField (c : Coupling) := FractionRing (GenericQuotientRing c)

def quotientCoordinateFieldMap (c : Coupling) :
    GenericQuotientRing c →+* CommonCoverFunctionField c :=
  (algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)).comp
    (quotientCommonCoverMap (genericBaseAlpha ℂ) (genericSecond ℂ c))

theorem quotientCoordinateFieldMap_injective (c : Coupling) :
    Function.Injective (quotientCoordinateFieldMap c) := by
  intro a b h
  apply quotientCommonCoverMap_injective (genericBaseAlpha ℂ) (genericSecond ℂ c)
  exact IsFractionRing.injective (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c) h

/-- The exact quotient residue-field embedding. -/
def quotientCoverFieldMap (c : Coupling) :
    GenericQuotientField c →+* CommonCoverFunctionField c :=
  IsFractionRing.lift (K := GenericQuotientField c) (g := quotientCoordinateFieldMap c)
    (quotientCoordinateFieldMap_injective c)

@[simp] theorem quotientCoverFieldMap_coordinateRing (c : Coupling) (r : GenericQuotientRing c) :
    quotientCoverFieldMap c (algebraMap (GenericQuotientRing c) (GenericQuotientField c) r) =
      algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
        (quotientCommonCoverMap (genericBaseAlpha ℂ) (genericSecond ℂ c) r) := by
  simp [quotientCoverFieldMap, quotientCoordinateFieldMap, RingHom.comp_apply]

@[simp] theorem quotientCoverFieldMap_coefficient (c : Coupling) (r : FermatCoefficientField ℂ) :
    quotientCoverFieldMap c (algebraMap (FermatCoefficientField ℂ) (GenericQuotientField c) r) =
      algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c) r := by
  rw [IsScalarTower.algebraMap_apply (FermatCoefficientField ℂ)
    (GenericQuotientRing c) (GenericQuotientField c), quotientCoverFieldMap_coordinateRing]
  change algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
    (quotientCommonCoverMap _ _ (AdjoinRoot.of _ (MvPolynomial.C r))) = _
  simp only [quotientCommonCoverMap, AdjoinRoot.map_of,
    quotientCoverCoefficientMap, MvPolynomial.eval₂Hom_C]
  change algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
    (algebraMap (FermatCoefficientField ℂ) (GenericCommonCoverRing ℂ c) r) = _
  exact (IsScalarTower.algebraMap_apply (FermatCoefficientField ℂ)
    (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c) r).symm

/-- The displayed common-cover coordinates `(X1, X2, y, T)`; `X0` is the adjoined root. -/
def coverCoefficient (c : Coupling) (i : Fin 4) : CommonCoverFunctionField c :=
  algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
    (AdjoinRoot.of _ (MvPolynomial.X i))

def coverX0 (c : Coupling) : CommonCoverFunctionField c :=
  algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
    (AdjoinRoot.root (commonCoverPolynomial (genericBaseAlpha ℂ) (genericSecond ℂ c)))

abbrev coverX1 (c : Coupling) := coverCoefficient c 0
abbrev coverX2 (c : Coupling) := coverCoefficient c 1
abbrev coverY (c : Coupling) := coverCoefficient c 2
abbrev coverT (c : Coupling) := coverCoefficient c 3

def coverAlpha (c : Coupling) : CommonCoverFunctionField c :=
  algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c) (genericBaseAlpha ℂ)

def coverBeta (c : Coupling) : CommonCoverFunctionField c :=
  algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c) (genericBaseBeta ℂ)

def coverSecond (c : Coupling) : CommonCoverFunctionField c :=
  algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c) (genericSecond ℂ c)

theorem cover_fermat_relation (c : Coupling) : coverAlpha c ^ 6 + coverBeta c ^ 6 = 1 := by
  have hb : (genericBaseAlpha ℂ) ^ 6 + (genericBaseBeta ℂ) ^ 6 = 1 := by
    have h := congrArg (algebraMap (FermatBaseRing ℂ) (FermatCoefficientField ℂ))
      (fermat_base_relation (R := ℂ))
    simpa only [map_add, map_pow, map_one, genericBaseAlpha, genericBaseBeta] using h
  have h := congrArg (algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c)) hb
  simpa only [map_add, map_pow, map_one, coverAlpha, coverBeta] using h

end QuotientCoverField

end FermatCover
end
