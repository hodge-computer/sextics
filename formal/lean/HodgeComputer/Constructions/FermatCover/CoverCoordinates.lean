import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import HodgeComputer.Constructions.FermatCover.PhysicalDerivations

/-!
Differential identities for the sixth-root Fermat cover and exact coordinate
formulas and nonzero chart functions on the common residue field.

Adapted from `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT
assistance) and `DiamondJM`'s paired-coupling specialization (with Claude Code
assistance).
-/

noncomputable section

namespace FermatCover

open ResidueCalculus

section CoordinateDerivatives

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem derivation_sixth_power (D : Derivation ℤ K K) (a : K) :
    D (a ^ 6) = 6 * a ^ 5 * D a := by
  simp only [Derivation.leibniz_pow, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
  ring

/-- The differentiated Fermat relation, after cancelling the nonzero 6. -/
theorem fermat_cover_tangent_relation (D : Derivation ℤ K K) (a b : K)
    (hbase : a ^ 6 + b ^ 6 = 1) : a ^ 5 * D a + b ^ 5 * D b = 0 := by
  have h : D (a ^ 6 + b ^ 6) = 0 := by
    rw [hbase, Derivation.map_one_eq_zero]
  rw [map_add, derivation_sixth_power, derivation_sixth_power] at h
  have hsix : (6 : K) * (a ^ 5 * D a + b ^ 5 * D b) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hsix).resolve_left (by norm_num)

/-- Differentiate `t^6 = Y0^6 + Y2^6` in normalized coordinates `Y0 = a*t`, `Y2 = b*t`. -/
theorem fermat_cover_time_derivative (D : Derivation ℤ K K)
    (a b t e0 e2 : K) (hbase : a ^ 6 + b ^ 6 = 1)
    (h0 : D (a * t) = e0) (h2 : D (b * t) = e2) :
    D t = a ^ 5 * e0 + b ^ 5 * e2 := by
  have hc := fermat_cover_tangent_relation D a b hbase
  have ha : a * D t + t * D a = e0 := by
    simpa only [Derivation.leibniz, smul_eq_mul] using h0
  have hb : b * D t + t * D b = e2 := by
    simpa only [Derivation.leibniz, smul_eq_mul] using h2
  linear_combination a ^ 5 * ha + b ^ 5 * hb - (D t) * hbase - t * hc

/-- The `beta` derivative in physical coordinate directions. -/
theorem fermat_cover_beta_derivative (D : Derivation ℤ K K)
    (a b t e0 e2 : K) (hbase : a ^ 6 + b ^ 6 = 1) (ht : t ≠ 0)
    (h0 : D (a * t) = e0) (h2 : D (b * t) = e2) :
    D b = (-b * a ^ 5 * e0 + a ^ 6 * e2) / t := by
  apply (eq_div_iff ht).mpr
  have hb : b * D t + t * D b = e2 := by
    simpa only [Derivation.leibniz, smul_eq_mul] using h2
  rw [fermat_cover_time_derivative D a b t e0 e2 hbase h0 h2] at hb
  linear_combination hb - e2 * hbase

/-- The symmetric `alpha` derivative. -/
theorem fermat_cover_alpha_derivative (D : Derivation ℤ K K)
    (a b t e0 e2 : K) (hbase : a ^ 6 + b ^ 6 = 1) (ht : t ≠ 0)
    (h0 : D (a * t) = e0) (h2 : D (b * t) = e2) :
    D a = (b ^ 6 * e0 - a * b ^ 5 * e2) / t := by
  apply (eq_div_iff ht).mpr
  have ha : a * D t + t * D a = e0 := by
    simpa only [Derivation.leibniz, smul_eq_mul] using h0
  rw [fermat_cover_time_derivative D a b t e0 e2 hbase h0 h2] at ha
  linear_combination ha - e0 * hbase

/-- In the `beta` chart, the `alpha` derivative is determined by the Fermat relation. -/
theorem fermat_cover_passive_derivative (D : Derivation ℤ K K)
    (a b : K) (hbase : a ^ 6 + b ^ 6 = 1) (ha : a ≠ 0) :
    D a = -(b ^ 5 * D b) / a ^ 5 := by
  apply (eq_div_iff (pow_ne_zero 5 ha)).mpr
  linear_combination fermat_cover_tangent_relation D a b hbase

theorem fermat_cover_sum_derivative (D : Derivation ℤ K K)
    (a b t y e0 ey e2 : K) (hbase : a ^ 6 + b ^ 6 = 1)
    (h0 : D (a * t) = e0) (hy : D y = ey) (h2 : D (b * t) = e2) :
    D (y ^ 2 + t ^ 2) = 2 * y * ey + 2 * t * (a ^ 5 * e0 + b ^ 5 * e2) := by
  rw [map_add, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, smul_eq_mul, hy,
    fermat_cover_time_derivative D a b t e0 e2 hbase h0 h2]
  ring

theorem fermat_cover_product_derivative (D : Derivation ℤ K K)
    (a b t y e0 ey e2 : K) (hbase : a ^ 6 + b ^ 6 = 1)
    (h0 : D (a * t) = e0) (hy : D y = ey) (h2 : D (b * t) = e2) :
    D (y * t) = t * ey + y * (a ^ 5 * e0 + b ^ 5 * e2) := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul, hy,
    fermat_cover_time_derivative D a b t e0 e2 hbase h0 h2]
  ring

end CoordinateDerivatives

section CoverCoordinates

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero
attribute [local instance] physicalCoordinateRing_isDomain genericCommonCoverRing_isDomain

@[simp] theorem cover_of_C (c : Coupling) (r : FermatCoefficientField ℂ) :
    algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
      (AdjoinRoot.of _ (MvPolynomial.C r)) =
        algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c) r := by
  change algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
    (algebraMap (FermatCoefficientField ℂ) (GenericCommonCoverRing ℂ c) r) = _
  exact (IsScalarTower.algebraMap_apply (FermatCoefficientField ℂ)
    (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c) r).symm

private theorem commonCoverBaseChange_of_C
    {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a b r : R) :
    commonCoverBaseChange φ a b (AdjoinRoot.of _ (MvPolynomial.C r)) =
      AdjoinRoot.of _ (MvPolynomial.C (φ r)) :=
  commonCoverBaseChange_coefficient φ a b r

@[simp] theorem physicalCoverFieldMap_root (c : Coupling) :
    physicalCoverFieldMap c
      (algebraMap (PhysicalCoordinateRing c) (PhysicalFunctionField c) (physicalRoot c)) =
      coverX0 c := by
  rw [physicalCoverFieldMap_coordinateRing]
  simp [physicalRoot, coverX0]

@[simp] theorem physicalCoverFieldMap_parameter (c : Coupling) (i : Fin 5) :
    physicalCoverFieldMap c
      (algebraMap (PhysicalCoordinateRing c) (PhysicalFunctionField c) (physicalParameter c i)) =
      ![coverX1 c, coverX2 c, coverAlpha c * coverT c, coverY c, coverBeta c * coverT c] i := by
  rw [physicalCoverFieldMap_coordinateRing]
  change algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
    (commonCoverBaseChange (algebraMap (FermatBaseRing ℂ) (FermatCoefficientField ℂ))
      baseAlpha (baseSecond c)
      (physicalCommonCoverMap c (AdjoinRoot.of _ (MvPolynomial.X i)))) = _
  rw [physicalCommonCoverMap, AdjoinRoot.map_of]
  fin_cases i <;>
    norm_num [physicalCoverCoefficientMap, Fin.ext_iff,
      commonCoverBaseChange_of_C, coverCoefficient, coverAlpha, coverBeta,
      -MvPolynomial.eval₂Hom_C_eq_bind₁] <;>
    first
      | rfl
      | exact (map_mul (algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)) _ _).trans rfl

@[simp] theorem quotientCoverFieldMap_root (c : Coupling) :
    quotientCoverFieldMap c (algebraMap (GenericQuotientRing c) (GenericQuotientField c)
      (AdjoinRoot.root (quotientPolynomial (genericBaseAlpha ℂ) (genericSecond ℂ c)))) =
      coverX0 c := by
  rw [quotientCoverFieldMap_coordinateRing]
  simp [quotientCommonCoverMap, coverX0]

@[simp] theorem quotientCoverFieldMap_parameter (c : Coupling) (i : Fin 4) :
    quotientCoverFieldMap c (algebraMap (GenericQuotientRing c) (GenericQuotientField c)
      (AdjoinRoot.of _ (MvPolynomial.X i))) =
      ![coverX1 c, coverX2 c, coverY c ^ 2 + coverT c ^ 2, coverY c * coverT c] i := by
  rw [quotientCoverFieldMap_coordinateRing, quotientCommonCoverMap, AdjoinRoot.map_of]
  fin_cases i <;> simp [quotientCoverCoefficientMap, coverCoefficient]

theorem coverAlpha_ne_zero (c : Coupling) : coverAlpha c ≠ 0 := by
  have ha : genericBaseAlpha ℂ ≠ 0 := by
    have h := (IsFractionRing.injective (FermatBaseRing ℂ) (FermatCoefficientField ℂ)).ne
      (baseAlpha_ne_zero (R := ℂ))
    simpa only [genericBaseAlpha, map_zero] using h
  simpa only [coverAlpha] using
    ((map_ne_zero (algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c))).2 ha)

private theorem commonCover_degree_ne_zero (c : Coupling) :
    (commonCoverPolynomial (genericBaseAlpha ℂ) (genericSecond ℂ c)).degree ≠ 0 := by
  apply ne_of_gt
  apply (commonCoverPolynomial_monic _ _).degree_pos_of_not_isUnit
  apply (commonCoverPolynomial_irreducible _ _
    (algebraMap ℂ (FermatCoefficientField ℂ) Complex.I) ?_).not_isUnit
  rw [← map_pow, show (Complex.I : ℂ) ^ 6 = -1 by
    rw [show 6 = 2 * 3 by decide, pow_mul, Complex.I_sq]; norm_num,
    map_neg, map_one]

private theorem commonCoefficientMap_injective (c : Coupling) :
    Function.Injective
      ((algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)).comp
        (AdjoinRoot.of (commonCoverPolynomial (genericBaseAlpha ℂ) (genericSecond ℂ c)))) :=
  (IsFractionRing.injective (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)).comp
    (AdjoinRoot.of.injective_of_degree_ne_zero (commonCover_degree_ne_zero c))

theorem coverT_ne_zero (c : Coupling) : coverT c ≠ 0 := by
  have hX : (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) (FermatCoefficientField ℂ)) ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval (fun _ => (1 : FermatCoefficientField ℂ))) h
    simp at he
  have h := (commonCoefficientMap_injective c).ne hX
  simpa only [RingHom.comp_apply, map_zero, coverCoefficient] using h

theorem cover_square_difference_ne_zero (c : Coupling) : coverT c ^ 2 - coverY c ^ 2 ≠ 0 := by
  have hp : ((MvPolynomial.X (3 : Fin 4)) ^ 2 - (MvPolynomial.X 2) ^ 2 :
      MvPolynomial (Fin 4) (FermatCoefficientField ℂ)) ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval ![0, 0, 0, (1 : FermatCoefficientField ℂ)]) h
    simp at he
  have h := (commonCoefficientMap_injective c).ne hp
  simpa [coverCoefficient, RingHom.comp_apply] using h

end CoverCoordinates

end FermatCover
end
