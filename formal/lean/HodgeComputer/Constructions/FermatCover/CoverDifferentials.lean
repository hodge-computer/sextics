import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic
import HodgeComputer.Constructions.FermatCover.CoverCoordinates
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueCalculus.PolynomialFamilyBridge

/-!
The five-coordinate residue Jacobian from physical coordinates `(X1, X2, Y0, Y1, Y2)`
to quotient coordinates `(X1, X2, S, P, beta)`, Fermat-coefficient derivation vanishing,
and the extended physical and inverse-Jacobian quotient tangent derivations on the
common residue field.

Adapted from `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT
assistance) and `DiamondJM`'s paired-coupling specialization (with Claude Code
assistance).
-/

noncomputable section

namespace FermatCover

open scoped BigOperators
open ResidueCalculus

section JacobianScalars

variable {K : Type*} [Field K]

/-- Jacobian of `(y, T, beta) ↦ (Y0, Y1, Y2)` with `α⁶ + β⁶ = 1`. -/
theorem physical_cover_jacobian (a b t : K) (ha : a ≠ 0) (hab : a ^ 6 + b ^ 6 = 1) :
    Matrix.det !![0, a, -t * b ^ 5 / a ^ 5; 1, 0, 0; 0, b, t] = -t / a ^ 5 := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  linear_combination -t * hab

/-- The quotient coordinates occur in `S, P` order. -/
theorem quotient_cover_jacobian (y t : K) :
    Matrix.det !![2 * y, 2 * t, 0; t, y, 0; 0, 0, (1 : K)] = -2 * (t ^ 2 - y ^ 2) := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
  ring

def coverJacobianTail (a b y t : K) : Matrix (Fin 3) (Fin 3) K :=
  !![2 * t * a ^ 5, 2 * y, 2 * t * b ^ 5;
     y * a ^ 5, t, y * b ^ 5;
     -b * a ^ 5 / t, 0, a ^ 6 / t]

theorem coverJacobianTail_det (a b y t : K) (ht : t ≠ 0) (hab : a ^ 6 + b ^ 6 = 1) :
    (coverJacobianTail a b y t).det = 2 * a ^ 5 * (t ^ 2 - y ^ 2) / t := by
  simp only [coverJacobianTail, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  linear_combination 2 * a ^ 5 * (t ^ 2 - y ^ 2) * hab

def coverResidueJacobian (a b y t : K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.reindex (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5)
    (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5)
    (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) 0 0
      (coverJacobianTail a b y t))

theorem coverResidueJacobian_eq_matrix (a b y t : K) :
    coverResidueJacobian a b y t =
      !![1, 0, 0, 0, 0;
         0, 1, 0, 0, 0;
         0, 0, 2 * t * a ^ 5, 2 * y, 2 * t * b ^ 5;
         0, 0, y * a ^ 5, t, y * b ^ 5;
         0, 0, -b * a ^ 5 / t, 0, a ^ 6 / t] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem coverResidueJacobian_det (a b y t : K) (ht : t ≠ 0) (hab : a ^ 6 + b ^ 6 = 1) :
    (coverResidueJacobian a b y t).det = 2 * a ^ 5 * (t ^ 2 - y ^ 2) / t := by
  rw [coverResidueJacobian, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    coverJacobianTail_det a b y t ht hab]

theorem coverResidueJacobian_det_ne_zero [CharZero K] (a b y t : K)
    (ha : a ≠ 0) (ht : t ≠ 0) (hquad : t ^ 2 - y ^ 2 ≠ 0) (hab : a ^ 6 + b ^ 6 = 1) :
    (coverResidueJacobian a b y t).det ≠ 0 := by
  rw [coverResidueJacobian_det a b y t ht hab]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hquad) ht

end JacobianScalars

section FermatCoefficientDerivations

section Polynomial

variable {R L : Type*} [CommRing R] [Field L]

theorem derivation_zero_polynomial_image
    (E : Derivation ℤ L L) (φ : Polynomial R →+* L)
    (hC : ∀ r : R, E (φ (Polynomial.C r)) = 0)
    (hX : E (φ Polynomial.X) = 0) (p : Polynomial R) : E (φ p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, hC, hX, mul_zero, smul_zero, add_zero]

theorem fermatBase_derivation_zero
    (E : Derivation ℤ L L) (φ : FermatBaseRing R →+* L)
    (hC : ∀ r : R, E (φ (algebraMap R (FermatBaseRing R) r)) = 0)
    (hα : E (φ (baseAlpha (R := R))) = 0)
    (hβ : E (φ (baseBeta (R := R))) = 0) :
    ∀ r : FermatBaseRing R, E (φ r) = 0 := by
  have hcoeff (p : Polynomial R) : E (φ (AdjoinRoot.of _ p)) = 0 := by
    apply derivation_zero_polynomial_image E (φ.comp (AdjoinRoot.of _))
    · exact hC
    · exact hβ
  intro r
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  apply derivation_zero_polynomial_image E (φ.comp (AdjoinRoot.mk _))
  · intro q
    simpa only [RingHom.comp_apply, AdjoinRoot.mk_C] using hcoeff q
  · exact hα

end Polynomial

section Fraction

variable {K L : Type*} [Field K] [CharZero K] [Field L]

attribute [local instance] fermatCurve_adjoinRoot_isDomain

theorem fermatCoefficient_derivation_zero
    (E : Derivation ℤ L L) (φ : FermatCoefficientField K →+* L)
    (hC : ∀ r : K, E (φ (algebraMap K (FermatCoefficientField K) r)) = 0)
    (hα : E (φ (genericBaseAlpha K)) = 0)
    (hβ : E (φ (genericBaseBeta K)) = 0) :
    ∀ r : FermatCoefficientField K, E (φ r) = 0 := by
  have hring (r : FermatBaseRing K) :
      E (φ (algebraMap (FermatBaseRing K) (FermatCoefficientField K) r)) = 0 := by
    apply fermatBase_derivation_zero E
      (φ.comp (algebraMap (FermatBaseRing K) (FermatCoefficientField K)))
    · intro a
      simpa only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply] using hC a
    · exact hα
    · exact hβ
  intro r
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (FermatBaseRing K) r
  rw [map_div₀, Derivation.leibniz_div, hring a, hring b]
  simp

end Fraction

end FermatCoefficientDerivations

section CoverDifferentials

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero
attribute [local instance] physicalCoordinateRing_isDomain genericCommonCoverRing_isDomain
attribute [local instance] commonCoverFunctionField_finite

local instance coverDifferentials_intPhysicalAlgebra (c : Coupling) :
    Algebra ℤ (PhysicalFunctionField c) := Ring.toIntAlgebra _
local instance coverDifferentials_intCommonAlgebra (c : Coupling) :
    Algebra ℤ (CommonCoverFunctionField c) := Ring.toIntAlgebra _

local instance coverDifferentials_physicalCharZero (c : Coupling) :
    CharZero (PhysicalFunctionField c) :=
  charZero_of_injective_ringHom (f := algebraMap ℂ (PhysicalFunctionField c))
    (algebraMap ℂ (PhysicalFunctionField c)).injective

local instance coverDifferentials_commonCharZero (c : Coupling) :
    CharZero (CommonCoverFunctionField c) :=
  charZero_of_injective_ringHom (f := algebraMap ℂ (CommonCoverFunctionField c))
    (algebraMap ℂ (CommonCoverFunctionField c)).injective

def coverPhysicalTangent (c : Coupling) (i : Fin 5) :
    Derivation ℤ (CommonCoverFunctionField c) (CommonCoverFunctionField c) :=
  extendFiniteDerivation (L := CommonCoverFunctionField c) (physicalTangent c i)

theorem coverPhysicalTangent_compatible (c : Coupling) (i : Fin 5)
    (r : PhysicalFunctionField c) :
    coverPhysicalTangent c i (physicalCoverFieldMap c r) =
      physicalCoverFieldMap c (physicalTangent c i r) :=
  extendFiniteDerivation_apply (physicalTangent c i) r

theorem coverPhysicalTangents_commute (c : Coupling) (i j : Fin 5) :
    Function.Commute (coverPhysicalTangent c i) (coverPhysicalTangent c j) :=
  extendFiniteDerivation_commute (physicalTangent c i) (physicalTangent c j)
    (physicalTangents_commute c i j)

@[simp] theorem coverPhysicalTangent_constant (c : Coupling) (i : Fin 5) (z : ℂ) :
    coverPhysicalTangent c i (algebraMap ℂ (CommonCoverFunctionField c) z) = 0 := by
  rw [← physicalCoverFieldMap_coefficient, coverPhysicalTangent_compatible,
    physicalTangent_algebraMap, map_zero]

theorem coverPhysicalTangent_parameter (c : Coupling) (i j : Fin 5) :
    coverPhysicalTangent c i
      (![coverX1 c, coverX2 c, coverAlpha c * coverT c, coverY c, coverBeta c * coverT c] j) =
        if j = i then 1 else 0 := by
  rw [← physicalCoverFieldMap_parameter, coverPhysicalTangent_compatible,
    physicalTangent_parameter]
  split_ifs <;> simp

@[simp] theorem coverPhysicalTangent_x1 (c : Coupling) (i : Fin 5) :
    coverPhysicalTangent c i (coverX1 c) = if (0 : Fin 5) = i then 1 else 0 := by
  simpa only [Matrix.cons_val_zero] using coverPhysicalTangent_parameter c i 0

@[simp] theorem coverPhysicalTangent_x2 (c : Coupling) (i : Fin 5) :
    coverPhysicalTangent c i (coverX2 c) = if (1 : Fin 5) = i then 1 else 0 := by
  simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using coverPhysicalTangent_parameter c i 1

@[simp] theorem coverPhysicalTangent_Y0 (c : Coupling) (i : Fin 5) :
    coverPhysicalTangent c i (coverAlpha c * coverT c) = if (2 : Fin 5) = i then 1 else 0 := by
  simpa only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
    coverPhysicalTangent_parameter c i 2

@[simp] theorem coverPhysicalTangent_y (c : Coupling) (i : Fin 5) :
    coverPhysicalTangent c i (coverY c) = if (3 : Fin 5) = i then 1 else 0 := by
  simpa using coverPhysicalTangent_parameter c i 3

@[simp] theorem coverPhysicalTangent_Y2 (c : Coupling) (i : Fin 5) :
    coverPhysicalTangent c i (coverBeta c * coverT c) = if (4 : Fin 5) = i then 1 else 0 := by
  simpa using coverPhysicalTangent_parameter c i 4

theorem coverPhysicalTangent_T (c : Coupling) (i : Fin 5) :
    coverPhysicalTangent c i (coverT c) =
      coverAlpha c ^ 5 * (if (2 : Fin 5) = i then 1 else 0) +
        coverBeta c ^ 5 * (if (4 : Fin 5) = i then 1 else 0) :=
  fermat_cover_time_derivative (coverPhysicalTangent c i) _ _ _ _ _
    (cover_fermat_relation c) (coverPhysicalTangent_Y0 c i) (coverPhysicalTangent_Y2 c i)

theorem coverPhysicalTangent_beta (c : Coupling) (i : Fin 5) :
    coverPhysicalTangent c i (coverBeta c) =
      (-coverBeta c * coverAlpha c ^ 5 * (if (2 : Fin 5) = i then 1 else 0) +
        coverAlpha c ^ 6 * (if (4 : Fin 5) = i then 1 else 0)) / coverT c :=
  fermat_cover_beta_derivative (coverPhysicalTangent c i) _ _ _ _ _
    (cover_fermat_relation c) (coverT_ne_zero c)
    (coverPhysicalTangent_Y0 c i) (coverPhysicalTangent_Y2 c i)

theorem coverPhysicalTangent_sum (c : Coupling) (i : Fin 5) :
    coverPhysicalTangent c i (coverY c ^ 2 + coverT c ^ 2) =
      2 * coverY c * (if (3 : Fin 5) = i then 1 else 0) +
        2 * coverT c * (coverAlpha c ^ 5 * (if (2 : Fin 5) = i then 1 else 0) +
          coverBeta c ^ 5 * (if (4 : Fin 5) = i then 1 else 0)) :=
  fermat_cover_sum_derivative (coverPhysicalTangent c i) _ _ _ _ _ _ _
    (cover_fermat_relation c) (coverPhysicalTangent_Y0 c i)
    (coverPhysicalTangent_y c i) (coverPhysicalTangent_Y2 c i)

theorem coverPhysicalTangent_product (c : Coupling) (i : Fin 5) :
    coverPhysicalTangent c i (coverY c * coverT c) =
      coverT c * (if (3 : Fin 5) = i then 1 else 0) +
        coverY c * (coverAlpha c ^ 5 * (if (2 : Fin 5) = i then 1 else 0) +
          coverBeta c ^ 5 * (if (4 : Fin 5) = i then 1 else 0)) :=
  fermat_cover_product_derivative (coverPhysicalTangent c i) _ _ _ _ _ _ _
    (cover_fermat_relation c) (coverPhysicalTangent_Y0 c i)
    (coverPhysicalTangent_y c i) (coverPhysicalTangent_Y2 c i)

def coverQuotientCoordinate (c : Coupling) : Fin 5 → CommonCoverFunctionField c :=
  ![coverX1 c, coverX2 c, coverY c ^ 2 + coverT c ^ 2, coverY c * coverT c, coverBeta c]

def actualCoverJacobian (c : Coupling) : Matrix (Fin 5) (Fin 5) (CommonCoverFunctionField c) :=
  fun j i => coverPhysicalTangent c i (coverQuotientCoordinate c j)

theorem actualCoverJacobian_eq (c : Coupling) :
    actualCoverJacobian c =
      coverResidueJacobian (coverAlpha c) (coverBeta c) (coverY c) (coverT c) := by
  rw [coverResidueJacobian_eq_matrix]
  ext j i
  fin_cases j <;> fin_cases i <;>
    norm_num [actualCoverJacobian, coverQuotientCoordinate, coverPhysicalTangent_sum,
      coverPhysicalTangent_product, coverPhysicalTangent_beta, coverPhysicalTangent_T,
      Fin.ext_iff]

theorem actualCoverJacobian_det (c : Coupling) :
    (actualCoverJacobian c).det =
      2 * coverAlpha c ^ 5 * (coverT c ^ 2 - coverY c ^ 2) / coverT c := by
  rw [actualCoverJacobian_eq,
    coverResidueJacobian_det _ _ _ _ (coverT_ne_zero c) (cover_fermat_relation c)]

theorem actualCoverJacobian_det_ne_zero (c : Coupling) : (actualCoverJacobian c).det ≠ 0 := by
  rw [actualCoverJacobian_eq]
  exact coverResidueJacobian_det_ne_zero _ _ _ _ (coverAlpha_ne_zero c)
    (coverT_ne_zero c) (cover_square_difference_ne_zero c) (cover_fermat_relation c)

theorem actualCoverJacobian_mixed (c : Coupling) (i j k : Fin 5) :
    coverPhysicalTangent c k (actualCoverJacobian c j i) =
      coverPhysicalTangent c i (actualCoverJacobian c j k) :=
  coverPhysicalTangents_commute c k i (coverQuotientCoordinate c j)

def inverseCoverJacobian (c : Coupling) := (actualCoverJacobian c)⁻¹

theorem actualCoverJacobian_mul_inverse (c : Coupling) :
    actualCoverJacobian c * inverseCoverJacobian c = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (actualCoverJacobian_det_ne_zero c))

theorem inverseCoverJacobian_mul_actual (c : Coupling) :
    inverseCoverJacobian c * actualCoverJacobian c = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (actualCoverJacobian_det_ne_zero c))

def coverQuotientTangent (c : Coupling) (j : Fin 5) :
    Derivation ℤ (CommonCoverFunctionField c) (CommonCoverFunctionField c) :=
  derivationLinearCombination (coverPhysicalTangent c) (fun i => inverseCoverJacobian c i j)

theorem coverQuotientTangent_apply (c : Coupling) (j : Fin 5)
    (r : CommonCoverFunctionField c) :
    coverQuotientTangent c j r =
      ∑ i, inverseCoverJacobian c i j * coverPhysicalTangent c i r :=
  derivationLinearCombination_apply _ _ _

theorem coverQuotientTangent_coordinate (c : Coupling) (j k : Fin 5) :
    coverQuotientTangent c j (coverQuotientCoordinate c k) = if k = j then 1 else 0 := by
  rw [coverQuotientTangent_apply]
  change (∑ i, inverseCoverJacobian c i j * actualCoverJacobian c k i) = _
  have h := congrFun (congrFun (actualCoverJacobian_mul_inverse c) k) j
  simpa only [Matrix.mul_apply, Matrix.one_apply, mul_comm] using h

@[simp] theorem coverQuotientTangent_constant (c : Coupling) (j : Fin 5) (z : ℂ) :
    coverQuotientTangent c j (algebraMap ℂ (CommonCoverFunctionField c) z) = 0 := by
  rw [coverQuotientTangent_apply]
  simp

end CoverDifferentials

end FermatCover
end
