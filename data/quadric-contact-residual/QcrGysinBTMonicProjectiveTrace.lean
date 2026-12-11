import Proposal.QcrGysinBTGenFracTransform
import Proposal.QcrGysinBTProductEval

/-!
# QcrGysinBTMonicProjectiveTrace

Consolidated module combining: `QcrGysinBTMonicProjectiveTrace`, `QcrGysinBTMonicProjectiveTraceClose`, `QcrGysinBTMonicProjectiveTraceSeal`, `QcrGysinBTMonicProjectiveTraceFinal`.
-/

set_option autoImplicit false

section

/-!
# Monic six-denominator transformation and coefficient calculation

The first-power Koszul transformation and the finite bounded-numerator
coefficient calculation are independent of the projective realization.
The cancellation lemmas retain the two coordinate faces explicitly.

This module does not construct the homogeneous fraction class on the monic
projective cover or compare it with the standard cover. In particular,
`standardTopClass_evaluation` evaluates the defined standard-cover class; it
does not assert the missing comparison for monic denominators.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdData QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap

open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrPfaffianFamily (PfaffianField)
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] QcrGysinBTFourNormal.curveClass QcrGysinBTFourNormal.finiteCurveTrace

namespace QcrGysinBTMonicProjectiveTrace

open QcrGysinBTGenFracTransform QcrGysinBTMonicFractions

section SixDenominators

variable {L : Type*} [CommRing L]

/-- Ordered homogeneous denominators before the coordinate-power transformation. -/
def sixDenominators (G : Fin 4 → S₆ L) (a b : ℕ) : Fin 6 → S₆ L :=
  sixTuple (MvPolynomial.X 0 ^ a) (MvPolynomial.X 1 ^ b) G

/-- Ordered coordinate powers, with the same two distinguished denominators. -/
def coordinateDenominators (d : Fin 4 → ℕ) (a b : ℕ) : Fin 6 → S₆ L :=
  sixTuple (MvPolynomial.X 0 ^ a) (MvPolynomial.X 1 ^ b)
    (fun k ↦ Y k ^ (d k * (a + b - 1)))

variable {T : Type*} [AddCommGroup T] [Module (S₆ L) T]

/-- The six-denominator transformation on the first-power Koszul quotient.
Its domain is deliberately the Koszul quotient, rather than `GenFrac T G`. -/
def sixDenomTransform (G H : Fin 4 → S₆ L) (d : Fin 4 → ℕ) (a b : ℕ)
    (hH : ∀ k, H k ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1})
    (hG : ∀ k, G k = Y k ^ d k + H k) :
    (T ⧸ topKoszulBoundaries (T := T) (sixDenominators G a b)) →ₗ[S₆ L]
      GenFrac T (coordinateDenominators (L := L) d a b) :=
  matrixTopKoszulToFraction (T := T) (T_mat H d a b hH) (T_mat_mulVec G H d a b hH hG)

/-- The numerator multiplier is exactly the product of the four geometric quotients. -/
theorem sixDenomTransform_mk (G H : Fin 4 → S₆ L) (d : Fin 4 → ℕ) (a b : ℕ)
    (hH : ∀ k, H k ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1})
    (hG : ∀ k, G k = Y k ^ d k + H k) (ω : T) :
    sixDenomTransform G H d a b hH hG
        ((topKoszulBoundaries (T := T) (sixDenominators G a b)).mkQ ω) =
      genFrac ((∏ k, coordinateQuotient H d a b k) • ω)
        (coordinateDenominators (L := L) d a b) := by
  change genFrac ((T_mat H d a b hH).det • ω) (coordinateDenominators (L := L) d a b) = _
  rw [T_mat_det]

/-- Ring-valued numerators use ordinary multiplication, in the specified order. -/
theorem sixDenomTransform_polynomial (G H : Fin 4 → S₆ L) (d : Fin 4 → ℕ) (a b : ℕ)
    (hH : ∀ k, H k ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1})
    (hG : ∀ k, G k = Y k ^ d k + H k) (P : S₆ L) :
    sixDenomTransform G H d a b hH hG
        ((topKoszulBoundaries (T := S₆ L) (sixDenominators G a b)).mkQ P) =
      genFrac (P * ∏ k, coordinateQuotient H d a b k)
        (coordinateDenominators (L := L) d a b) := by
  simpa only [smul_eq_mul, mul_comm P] using sixDenomTransform_mk G H d a b hH hG P

/-- Fixed-power relation used by each elementary open swap. -/
theorem coordinate_swap_relation (G H : Fin 4 → S₆ L) (d : Fin 4 → ℕ) (a b : ℕ)
    (hH : ∀ k, H k ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1})
    (hG : ∀ k, G k = Y k ^ d k + H k) (k : Fin 4) :
    Y k ^ (d k * (a + b - 1)) =
      coordinateQuotient H d a b k * G k +
        (coordinatePowerCoeffs _ _ (H k) a b (hH k) 0 * MvPolynomial.X 0 ^ a +
          coordinatePowerCoeffs _ _ (H k) a b (hH k) 1 * MvPolynomial.X 1 ^ b) := by
  simpa only [coordinatePowerCoeffs_relation, hG, coordinateQuotient, pow_mul] using
    power_reduction (Y k ^ d k) (H k) (a + b - 1)

end SixDenominators

section Cancellation

variable {R : Type*} [CommRing R]

/-- A version valid in principal localizations, including the zero ring. The
four inverse witnesses are all that the cancellation uses. -/
theorem two_face_cancellation_of_inverses (x z g y q u v xi zi gi yi : R)
    (hxi : x * xi = 1) (hzi : z * zi = 1) (hgi : g * gi = 1) (hyi : y * yi = 1)
    (h : y = q * g + u * x + v * z) :
    xi * zi * gi = q * xi * zi * yi + u * zi * gi * yi + v * xi * gi * yi := by
  linear_combination (xi * zi * gi * yi) * h - (xi * zi * gi) * hyi +
    (q * xi * zi * yi) * hgi + (u * zi * gi * yi) * hxi + (v * xi * gi * yi) * hzi

variable {F : Type*} [Field F]

/-- The two error terms omit the first and second distinguished denominators,
respectively. No inversion of either distinguished coordinate occurs in its
corresponding error term. This is a rational identity, not yet a Čech boundary. -/
theorem two_face_cancellation (x z g y q u v : F)
    (hx : x ≠ 0) (hz : z ≠ 0) (hg : g ≠ 0) (hy : y ≠ 0)
    (h : y = q * g + u * x + v * z) :
    1 / (x * z * g) = q / (x * z * y) + u / (z * g * y) + v / (x * g * y) := by
  field_simp
  simpa only [mul_comm] using h

end Cancellation

section BoundedNumerators

variable {L : Type*} [CommRing L]

/-- Exponents of a separately bounded normal monomial. -/
abbrev BoundedExponent (d : Fin 4 → ℕ) := ∀ k, Fin (d k)

/-- A Laurent polynomial in the base parameter with bounded normal exponents. -/
abbrev BoundedNumerator (L : Type*) [CommRing L] (d : Fin 4 → ℕ) :=
  (ℤ × BoundedExponent d) →₀ L

/-- The top normal coefficient, still a finite Laurent polynomial in the base parameter. -/
def topMonicCoeff {d : Fin 4 → ℕ} (h : BoundedNumerator L d) : ℤ →₀ L :=
  h.sum fun m c ↦ if ∀ k, (m.2 k : ℕ) = d k - 1 then Finsupp.single m.1 c else 0

theorem topMonicCoeff_apply {d : Fin 4 → ℕ} (h : BoundedNumerator L d) (n : ℤ) :
    topMonicCoeff h n =
      ∑ m ∈ h.support, if (∀ k, (m.2 k : ℕ) = d k - 1) ∧ m.1 = n then h m else 0 := by
  classical
  simp only [topMonicCoeff, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases ht : ∀ k, (m.2 k : ℕ) = d k - 1 <;> simp [ht, Finsupp.single_apply]

/-- Homogeneous numerator of one Laurent monomial for the chosen coordinate poles. -/
def homogeneousMonomial (d : Fin 4 → ℕ) (a b : ℕ)
    (m : ℤ × BoundedExponent d) (c : L) : S₆ L :=
  MvPolynomial.C c *
    MvPolynomial.X 0 ^ (((a : ℤ) + (∑ k, d k : ℕ) - 6 - m.1 -
      (∑ k, (m.2 k : ℕ) : ℕ)).toNat) *
    MvPolynomial.X 1 ^ (((b : ℤ) + m.1).toNat) * ∏ k, Y k ^ (m.2 k : ℕ)

/-- Finite sum of the homogeneous numerators, using common coordinate poles. -/
def homogeneousNumerator {d : Fin 4 → ℕ} (h : BoundedNumerator L d) (a b : ℕ) : S₆ L :=
  h.sum fun m c ↦ homogeneousMonomial d a b m c

/-- The transformed monomial has residue coefficient one times its original
coefficient, exactly in the top normal degree and base exponent `-1`. -/
theorem homogeneousMonomial_coefficient (H : Fin 4 → S₆ L) (d : Fin 4 → ℕ)
    (a b : ℕ) (m : ℤ × BoundedExponent d) (c : L)
    (ha : 0 < a) (hb : 0 < b)
    (hdeg : ∀ k, (H k).degreeOf (Fin.natAdd 2 k) < d k)
    (hvars : ∀ k, (H k).vars ⊆ {0, 1, Fin.natAdd 2 k})
    (hA : 0 ≤ (a : ℤ) + (∑ k, d k : ℕ) - 6 - m.1 - (∑ k, (m.2 k : ℕ) : ℕ))
    (hB : 0 ≤ (b : ℤ) + m.1) :
    (homogeneousMonomial d a b m c * ∏ k, coordinateQuotient H d a b k).coeff
        (sixExponents (a - 1) (b - 1) (fun k ↦ d k * (a + b - 1) - 1)) =
      if (∀ k, (m.2 k : ℕ) = d k - 1) ∧ m.1 = -1 then c else 0 := by
  simpa only [homogeneousMonomial, Finset.prod_mul_distrib, mul_assoc] using
    monomial_coefficient H d (fun k ↦ (m.2 k : ℕ)) a b c m.1 ha hb
      (fun k ↦ (m.2 k).isLt) hdeg hvars hA hB

end BoundedNumerators

section BoundedCoefficient

variable {L : Type*} [CommRing L]

/-- Finite linearity extends the exact monomial calculation to every bounded
Laurent numerator, after choosing common coordinate poles. -/
theorem bounded_numerator_coefficient (H : Fin 4 → S₆ L) (d : Fin 4 → ℕ)
    (h : BoundedNumerator L d) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hdeg : ∀ k, (H k).degreeOf (Fin.natAdd 2 k) < d k)
    (hvars : ∀ k, (H k).vars ⊆ {0, 1, Fin.natAdd 2 k})
    (hA : ∀ m ∈ h.support,
      0 ≤ (a : ℤ) + (∑ k, d k : ℕ) - 6 - m.1 - (∑ k, (m.2 k : ℕ) : ℕ))
    (hB : ∀ m ∈ h.support, 0 ≤ (b : ℤ) + m.1) :
    (homogeneousNumerator h a b * ∏ k, coordinateQuotient H d a b k).coeff
        (sixExponents (a - 1) (b - 1) (fun k ↦ d k * (a + b - 1) - 1)) =
      topMonicCoeff h (-1) := by
  classical
  simp only [homogeneousNumerator, Finsupp.sum, Finset.sum_mul, MvPolynomial.coeff_sum,
    topMonicCoeff_apply]
  exact Finset.sum_congr rfl fun m hm ↦
    homogeneousMonomial_coefficient H d a b m (h m) ha hb hdeg hvars (hA m hm) (hB m hm)

end BoundedCoefficient

section CommonPoles

variable {L : Type*} [CommRing L] {d : Fin 4 → ℕ}

/-- One explicit common pole bound for the finite Laurent numerator. -/
def coordinatePole (h : BoundedNumerator L d) : ℕ :=
  7 + ∑ m ∈ h.support, (m.1.natAbs + ∑ k, (m.2 k : ℕ))

theorem coordinatePole_pos (h : BoundedNumerator L d) : 0 < coordinatePole h :=
  Nat.add_pos_left (by decide : 0 < 7) _

theorem coordinatePole_bounds (h : BoundedNumerator L d)
    (m : ℤ × BoundedExponent d) (hm : m ∈ h.support) :
    (0 ≤ (coordinatePole h : ℤ) + (∑ k, d k : ℕ) - 6 - m.1 -
      (∑ k, (m.2 k : ℕ) : ℕ)) ∧ (0 ≤ (coordinatePole h : ℤ) + m.1) := by
  have hmle := Finset.single_le_sum (fun j (_ : j ∈ h.support) ↦
    Nat.zero_le (j.1.natAbs + ∑ k, (j.2 k : ℕ))) hm
  have hn := Int.le_natAbs (a := m.1)
  have hneg := Int.le_natAbs (a := -m.1)
  simp only [Int.natAbs_neg] at hneg
  dsimp only [coordinatePole]
  omega

/-- The coefficient formula needs no existential pole choices: the explicit
common pole above works for every finite bounded Laurent numerator. -/
theorem bounded_numerator_coefficient_unconditional (H : Fin 4 → S₆ L) (d : Fin 4 → ℕ)
    (h : BoundedNumerator L d)
    (hdeg : ∀ k, (H k).degreeOf (Fin.natAdd 2 k) < d k)
    (hvars : ∀ k, (H k).vars ⊆ {0, 1, Fin.natAdd 2 k}) :
    (homogeneousNumerator h (coordinatePole h) (coordinatePole h) *
        ∏ k, coordinateQuotient H d (coordinatePole h) (coordinatePole h) k).coeff
        (sixExponents (coordinatePole h - 1) (coordinatePole h - 1)
          (fun k ↦ d k * (coordinatePole h + coordinatePole h - 1) - 1)) =
      topMonicCoeff h (-1) :=
  bounded_numerator_coefficient H d h (coordinatePole h) (coordinatePole h)
    (coordinatePole_pos h) (coordinatePole_pos h) hdeg hvars
    (fun m hm ↦ (coordinatePole_bounds h m hm).1)
    (fun m hm ↦ (coordinatePole_bounds h m hm).2)

end CommonPoles

section Homogeneity

variable {L : Type*} [CommRing L]

theorem sixExponents_degree (A B : ℕ) (e : Fin 4 → ℕ) :
    (sixExponents A B e).degree = A + B + ∑ k, e k := by
  simp [sixExponents]

/-- The homogeneous numerator has the denominator degree minus the weight six
of the Euler form. -/
theorem homogeneousMonomial_isHomogeneous (d : Fin 4 → ℕ) (a b : ℕ)
    (m : ℤ × BoundedExponent d) (c : L)
    (hA : 0 ≤ (a : ℤ) + (∑ k, d k : ℕ) - 6 - m.1 - (∑ k, (m.2 k : ℕ) : ℕ))
    (hB : 0 ≤ (b : ℤ) + m.1) :
    (homogeneousMonomial d a b m c).IsHomogeneous (a + b + ∑ k, d k - 6) := by
  unfold homogeneousMonomial
  rw [sixMonomial_eq]
  apply MvPolynomial.isHomogeneous_monomial
  rw [sixExponents_degree]
  omega

theorem homogeneousNumerator_isHomogeneous (d : Fin 4 → ℕ)
    (h : BoundedNumerator L d) (a b : ℕ)
    (hA : ∀ m ∈ h.support,
      0 ≤ (a : ℤ) + (∑ k, d k : ℕ) - 6 - m.1 - (∑ k, (m.2 k : ℕ) : ℕ))
    (hB : ∀ m ∈ h.support, 0 ≤ (b : ℤ) + m.1) :
    (homogeneousNumerator h a b).IsHomogeneous (a + b + ∑ k, d k - 6) := by
  apply MvPolynomial.IsHomogeneous.sum
  exact fun m hm ↦ homogeneousMonomial_isHomogeneous d a b m (h m) (hA m hm) (hB m hm)

end Homogeneity

section OrderedNormalization

universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
variable (s : X ⟶ Spec (CommRingCat.of K)) (p : ℕ) {m : ℕ}
variable (V : Fin m → X.Opens) (α₀ : Fin 6 → Fin m)
variable (η : deRhamSec s (opensInter V α₀) p)

/-- The ordered cochain is multiplied by `6!` before antisymmetrization. -/
def orderedTop : cechObj s V p 5 :=
  fun α ↦ if h : α = α₀ then h.symm ▸ ((Nat.factorial 6 : K) • η) else 0

/-- The alternating cochain with the prescribed ordered full-intersection value. -/
def alternatingTop : cechAltSubmodule s V p 5 :=
  ⟨cechAltProj s V p 5 (orderedTop s p V α₀ η),
    cechAltProj_isAlt s V p 5 (orderedTop s p V α₀ η)⟩

/-- The factorial in the ordered cochain cancels the projector's factorial.
The resulting normalization is exactly `+1`. -/
theorem alternatingTop_eval (hinj : Function.Injective α₀) :
    (alternatingTop s p V α₀ η).val α₀ = η := by
  change ((Nat.factorial 6 : K)⁻¹) •
    (∑ σ : Equiv.Perm (Fin 6), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes s (le_of_eq (opensInter_comp_perm V α₀ σ).symm) p
        (orderedTop s p V α₀ η (α₀ ∘ σ))) = η
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 6))]
  · simp only [map_one, Units.val_one, one_zsmul]
    have h := deRhamSecRes_cech_congr s V (orderedTop s p V α₀ η)
      (show α₀ ∘ (1 : Equiv.Perm (Fin 6)) = α₀ from rfl)
      (le_of_eq (opensInter_comp_perm V α₀ 1).symm) (le_refl _)
    rw [h, deRhamSecRes_id, LinearMap.id_apply,
      show orderedTop s p V α₀ η α₀ = (Nat.factorial 6 : K) • η from dite_eq_left rfl,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 6)), one_smul]
  · intro σ _ hσ
    have hne : α₀ ∘ σ ≠ α₀ := by
      intro h
      exact hσ (Equiv.ext (fun i ↦ hinj (congrFun h i)))
    simp only [orderedTop, dite_eq_right hne, map_zero, smul_zero]
  · simp

omit [CharZero K] in
private theorem orderedTop_closed (hη : deRhamDiff K _ p η = 0)
    (α : Fin 6 → Fin m) : deRhamDiff K _ p (orderedTop s p V α₀ η α) = 0 := by
  unfold orderedTop
  split_ifs with h
  · subst α
    exact (map_smul (deRhamDiff K _ p) _ η).trans (by rw [hη, smul_zero])
  · exact map_zero _

theorem alternatingTop_closed (hη : deRhamDiff K _ p η = 0) (α : Fin 6 → Fin m) :
    deRhamDiff K _ p ((alternatingTop s p V α₀ η).val α) = 0 := by
  change deRhamDiff K _ p (cechAltProj s V p 5 (orderedTop s p V α₀ η) α) = 0
  rw [cechAltProj_comm_deRhamDiff]
  have hz : (fun γ ↦ deRhamDiff K _ p (orderedTop s p V α₀ η γ)) =
      (0 : cechObj s V (p + 1) 5) := funext (orderedTop_closed s p V α₀ η hη)
  rw [hz]
  exact congrFun (map_zero (cechAltProj s V (p + 1) 5)) α

/-- The actual total alternating cochain, concentrated in bidegree `(p,5)`. -/
def topCochain (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (ω : deRhamSec s (U.inter α) p) : (cechAltComplex s U).obj (Int.ofNat (p + 5)) :=
  (cechAltBicomplex s U).totSingle rfl (alternatingTop s p U.open_ α ω)

theorem topCochain_closed (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (ω : deRhamSec s (U.inter α) p) (hω : deRhamDiff K _ p ω = 0) (hU : U.m ≤ 6) :
    (cechAltComplex s U).d (Int.ofNat (p + 5)) (topCochain s p U α ω) = 0 := by
  apply (cechAltBicomplex s U).totSingle_closed rfl (alternatingTop s p U.open_ α ω)
  · exact Subtype.ext (funext (alternatingTop_closed s p U.open_ α ω hω))
  · exact (cechAltSubmodule_subsingleton_of_ge s U.open_ p 6 hU).elim _ _

theorem topCochain_eval (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (ω : deRhamSec s (U.inter α) p) (hα : Function.Injective α) :
    altComponent s U p 5 α (topCochain s p U α ω) = ω := by
  change (((cechAltBicomplex s U).totSingle rfl
    (alternatingTop s p U.open_ α ω)) p 5 ⟨rfl⟩).val α = ω
  exact (congrArg (fun c : cechAltSubmodule s U.open_ p 5 ↦ c.val α)
    ((cechAltBicomplex s U).totSingle_self rfl (alternatingTop s p U.open_ α ω))).trans
      (alternatingTop_eval s p U.open_ α ω hα)

end OrderedNormalization

/-- The constructor agrees definitionally with the frozen normalization on the
standard residue-one form. -/
theorem topCochain_normalizedStdCocycle :
    topCochain sP5 5 stdCover stdFullIndex normalizedStdForm = normalizedStdCocycle := rfl

section StandardTopClass

/-- Canonical de Rham class of a closed ordered top form on the standard cover. -/
def standardTopClass
    (η : deRhamSec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) 7)
    (hη : deRhamDiff GenericField _ 7 η = 0) : H_dR sAmbientP5L hAmbientP5L 12 :=
  H_dR_equiv sAmbientP5L hAmbientP5L projectiveProductCover 12
    ((cechAltIncl sAmbientP5L projectiveProductCover).mapH 12
      ((cechAltComplex sAmbientP5L projectiveProductCover).mkH 12
        (topCochain sAmbientP5L 7 projectiveProductCover id η)
        (topCochain_closed sAmbientP5L 7 projectiveProductCover id η hη (by decide))))

/-- Evaluation of a genuinely defined standard-cover class. With the ordered
normalization above, its unit is exactly `1`, with no residual factorial. -/
theorem standardTopClass_evaluation
    (η : deRhamSec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) 7)
    (hη : deRhamDiff GenericField _ 7 η = 0) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
        (standardTopClass η hη) =
      embedP (laurentResidue (K := GenericField) (QcrGysinBTProductEval.productExpansion η)) :=
  (QcrGysinBTProductEvalClose.productEvaluation
    (topCochain sAmbientP5L 7 projectiveProductCover id η)
    (topCochain_closed sAmbientP5L 7 projectiveProductCover id η hη (by decide))).trans
      (congrArg (fun ω ↦ embedP (laurentResidue (K := GenericField)
        (QcrGysinBTProductEval.productExpansion ω)))
        (topCochain_eval sAmbientP5L 7 projectiveProductCover id η Function.injective_id))

end StandardTopClass

end QcrGysinBTMonicProjectiveTrace

end

end

section

/-!
# Closed seven-open bridge cochains

The factorial-normalized alternating cochain has four prescribed ordered faces.
Its sole full-overlap Čech relation is `A - B - U - V = 0`, with the exact
replacement permutation sign. Restriction to any covering six-open face gives
its normalized top cochain and the same canonical de Rham class.

This module supplies the bridge mechanism for given affine opens and closed
face forms. It does not construct the homogeneous monic opens on `ambientP5L`
or the fraction forms on their intersections. The concrete stage classes,
four-step comparison, and monic fraction evaluation remain unproved here.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdData QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap

open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrPfaffianFamily (PfaffianField)
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] QcrGysinBTFourNormal.curveClass QcrGysinBTFourNormal.finiteCurveTrace

namespace QcrGysinBTMonicProjectiveTraceClose

open QcrGysinBTMonicProjectiveTrace

section BridgeFaces

universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
variable (s : X ⟶ Spec (CommRingCat.of K)) (V : Fin 7 → X.Opens) (p : ℕ)

/-- Ordered six-fold intersection omitting the indicated bridge chart. -/
abbrev bridgeFace (j : Fin 7) : Fin 6 → Fin 7 := j.succAbove

/-- The old generator replaced at the `k`th elementary swap. -/
abbrev bridgeSwapFace (k : Fin 4) : Fin 7 := (Fin.natAdd 2 k).castSucc

/-- Move the appended chart back to the old generator's ordered position. -/
def bridgeReplacementPermutation (k : Fin 4) : Equiv.Perm (Fin 6) :=
  ![Equiv.swap 4 5 * Equiv.swap 3 4 * Equiv.swap 2 3,
    Equiv.swap 4 5 * Equiv.swap 3 4, Equiv.swap 4 5, 1] k

/-- The new stage index preserves all old positions except the replaced generator. -/
def bridgeReplacementIndex (k : Fin 4) (i : Fin 6) : Fin 7 :=
  if i = Fin.natAdd 2 k then 6 else i.castSucc

/-- The order-preserving face and the explicit permutation give the new stage order. -/
theorem bridgeReplacementPermutation_index (k : Fin 4) :
    bridgeFace (bridgeSwapFace k) ∘ bridgeReplacementPermutation k =
      bridgeReplacementIndex k := by
  funext i
  fin_cases k <;> fin_cases i <;> decide

/-- The exact permutation units for the four swaps are `-1, +1, -1, +1`. -/
theorem bridgeReplacementPermutation_sign (k : Fin 4) :
    (Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ) = (-1 : ℤ) ^ (k.val + 3) := by
  fin_cases k <;> norm_num [bridgeReplacementPermutation, map_mul, Equiv.Perm.sign_swap]

/-- The Čech face sign times the new stage permutation sign is always `-1`. -/
theorem bridgeReplacement_cech_sign (k : Fin 4) :
    (-1 : ℤ) ^ (bridgeSwapFace k).val *
      (Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ) = -1 := by
  rw [bridgeReplacementPermutation_sign]
  fin_cases k <;> norm_num

/-- The seven independent ordered faces, with the frozen factorial normalization. -/
def bridgeFaces (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p) :
    cechAltSubmodule s V p 5 :=
  ∑ j, alternatingTop s p V (bridgeFace j) (η j)

private theorem alternatingTop_other_face (i j : Fin 7) (hij : i ≠ j)
    (η : deRhamSec s (opensInter V (bridgeFace i)) p) :
    (alternatingTop s p V (bridgeFace i) η).val (bridgeFace j) = 0 := by
  change ((Nat.factorial 6 : K)⁻¹) •
    (∑ σ : Equiv.Perm (Fin 6), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes s (le_of_eq (opensInter_comp_perm V (bridgeFace j) σ).symm) p
        (orderedTop s p V (bridgeFace i) η (bridgeFace j ∘ σ))) = 0
  have hne (σ : Equiv.Perm (Fin 6)) : bridgeFace j ∘ σ ≠ bridgeFace i := by
    intro he
    have hr := congrArg Set.range he
    simp only [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, bridgeFace,
      Fin.range_succAbove] at hr
    have hi : i ∈ ({j}ᶜ : Set (Fin 7)) := hij
    rw [hr] at hi
    exact hi rfl
  simp only [orderedTop, dite_eq_right (hne _), map_zero, smul_zero, Finset.sum_const_zero]

/-- Each face has exactly its prescribed ordered value. -/
theorem bridgeFaces_eval
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p) (j : Fin 7) :
    (bridgeFaces s V p η).val (bridgeFace j) = η j := by
  change (∑ i, alternatingTop s p V (bridgeFace i) (η i)).val (bridgeFace j) = _
  simp only [Submodule.coe_sum]
  change (∑ i, (alternatingTop s p V (bridgeFace i) (η i)).val (bridgeFace j)) = _
  rw [Finset.sum_eq_single j]
  · exact alternatingTop_eval s p V (bridgeFace j) (η j) Fin.succAbove_right_injective
  · intro i _ hij
    exact alternatingTop_other_face s V p i j hij (η i)
  · simp

/-- The de Rham differential vanishes when all seven face forms are closed. -/
theorem bridgeFaces_deRham_closed
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (hη : ∀ j, deRhamDiff K _ p (η j) = 0) (α : Fin 6 → Fin 7) :
    deRhamDiff K _ p ((bridgeFaces s V p η).val α) = 0 := by
  change deRhamDiff K _ p
    (∑ j, (alternatingTop s p V (bridgeFace j) (η j)).val α) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ alternatingTop_closed s p V (bridgeFace j) (η j) (hη j) α

/-- Restriction of a face form to the full seven-fold overlap. -/
def bridgeFaceRes (j : Fin 7) :
    deRhamSec s (opensInter V (bridgeFace j)) p →ₗ[K]
      deRhamSec s (opensInter V (id : Fin 7 → Fin 7)) p :=
  deRhamSecRes s (opensInter_le_face V id j) p

/-- Closedness requires only the signed identity on the unique full overlap. -/
theorem bridgeFaces_cech_closed
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (hη : ∑ j, (-1 : ℤ) ^ j.val • bridgeFaceRes s V p j (η j) = 0) :
    cechDiff s V p 5 (bridgeFaces s V p η).val = 0 := by
  have hAlt : IsAltCech s V (cechDiff s V p 5 (bridgeFaces s V p η).val) := by
    have he := LinearMap.congr_fun (cechAltProj_comm_cechDiff s V p 5)
      (bridgeFaces s V p η).val
    simp only [LinearMap.comp_apply,
      cechAltProj_of_isAlt s V p 5 _ (bridgeFaces s V p η).property] at he
    exact he ▸ cechAltProj_isAlt s V p 6 _
  apply IsAltCech.ext_top s V hAlt (cechAltSubmodule s V p 6).zero_mem
  change (∑ j : Fin 7, (-1 : ℤ) ^ j.val •
    deRhamSecRes s (opensInter_le_face V id j) p
      ((bridgeFaces s V p η).val (bridgeFace j))) = 0
  simpa only [bridgeFaces_eval, bridgeFaceRes] using hη

private theorem fourFace_sum {M : Fin 7 → Type*} [∀ j, AddCommGroup (M j)]
    {T : Type*} [AddCommGroup T] (f : ∀ j, M j →+ T) (k : Fin 4)
    (A : M 6) (B : M (bridgeSwapFace k)) (U : M 0) (W : M 1) :
    (∑ j : Fin 7, (-1 : ℤ) ^ j.val • f j
      (Function.update (Function.update (Function.update
        (Function.update (fun j ↦ (0 : M j)) 6 A) (bridgeSwapFace k)
          ((Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ) • B)) 0 (-U)) 1 W j)) =
      f 6 A - f (bridgeSwapFace k) B - f 0 U - f 1 W := by
  fin_cases k <;>
    simp [Function.update, bridgeReplacementPermutation_sign, Fin.sum_univ_succ] <;> abel

/-- Four-face bridge data. The omitted `x` face is negative, and the omitted `z`
face is positive; the new stage face carries its exact permutation unit. -/
def fourFaceForms (k : Fin 4)
    (A : deRhamSec s (opensInter V (bridgeFace 6)) p)
    (B : deRhamSec s (opensInter V (bridgeFace (bridgeSwapFace k))) p)
    (U : deRhamSec s (opensInter V (bridgeFace 0)) p)
    (W : deRhamSec s (opensInter V (bridgeFace 1)) p) :
    ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p :=
  Function.update (Function.update (Function.update
    (Function.update (fun j ↦ (0 : deRhamSec s (opensInter V (bridgeFace j)) p)) 6 A)
      (bridgeSwapFace k) ((Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ) • B))
        0 (-U)) 1 W

section FourFaceValues

variable (k : Fin 4)
variable (A : deRhamSec s (opensInter V (bridgeFace 6)) p)
variable (B : deRhamSec s (opensInter V (bridgeFace (bridgeSwapFace k))) p)
variable (U : deRhamSec s (opensInter V (bridgeFace 0)) p)
variable (W : deRhamSec s (opensInter V (bridgeFace 1)) p)

omit [CharZero K] in
/-- The face omitting the appended chart is the old stage form. -/
theorem fourFaceForms_old : fourFaceForms s V p k A B U W 6 = A := by
  fin_cases k <;> rfl

omit [CharZero K] in
/-- The face omitting the old generator has the exact replacement permutation unit. -/
theorem fourFaceForms_new :
    fourFaceForms s V p k A B U W (bridgeSwapFace k) =
      (Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ) • B := by
  fin_cases k <;> rfl

omit [CharZero K] in
/-- The omitted first coordinate face is negative. -/
theorem fourFaceForms_x : fourFaceForms s V p k A B U W 0 = -U := rfl

omit [CharZero K] in
/-- The omitted second coordinate face is positive. -/
theorem fourFaceForms_z : fourFaceForms s V p k A B U W 1 = W := rfl

end FourFaceValues

omit [CharZero K] in
/-- No other ordered face occurs in the four-face bridge data. -/
theorem fourFaceForms_support (k : Fin 4)
    (A : deRhamSec s (opensInter V (bridgeFace 6)) p)
    (B : deRhamSec s (opensInter V (bridgeFace (bridgeSwapFace k))) p)
    (U : deRhamSec s (opensInter V (bridgeFace 0)) p)
    (W : deRhamSec s (opensInter V (bridgeFace 1)) p)
    (j : Fin 7) (h6 : j ≠ 6) (hk : j ≠ bridgeSwapFace k) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    fourFaceForms s V p k A B U W j = 0 := by
  simp only [fourFaceForms, Function.update_of_ne h1, Function.update_of_ne h0,
    Function.update_of_ne hk, Function.update_of_ne h6]

omit [CharZero K] in
/-- The bridge's full-overlap differential is literally `A - B - U - V`. -/
theorem fourFaceForms_cech_identity (k : Fin 4)
    (A : deRhamSec s (opensInter V (bridgeFace 6)) p)
    (B : deRhamSec s (opensInter V (bridgeFace (bridgeSwapFace k))) p)
    (U : deRhamSec s (opensInter V (bridgeFace 0)) p)
    (W : deRhamSec s (opensInter V (bridgeFace 1)) p) :
    (∑ j : Fin 7, (-1 : ℤ) ^ j.val •
      bridgeFaceRes s V p j (fourFaceForms s V p k A B U W j)) =
    bridgeFaceRes s V p 6 A - bridgeFaceRes s V p (bridgeSwapFace k) B -
      bridgeFaceRes s V p 0 U - bridgeFaceRes s V p 1 W := by
  exact fourFace_sum (fun j ↦ (bridgeFaceRes s V p j).toAddMonoidHom) k A B U W

private theorem face_update_closed {M N : Fin 7 → Type*} [∀ j, Zero (N j)]
    (f : ∀ j, M j → N j) (a : ∀ j, M j) (ha : ∀ j, f j (a j) = 0)
    (i : Fin 7) (v : M i) (hv : f i v = 0) :
    ∀ j, f j (Function.update a i v j) = 0 := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa only [Function.update_self] using hv
  · simpa only [Function.update_of_ne hji] using ha j

omit [CharZero K] in
/-- Closedness of the four forms suffices for de Rham closedness of all face data. -/
theorem fourFaceForms_deRham_closed (k : Fin 4)
    (A : deRhamSec s (opensInter V (bridgeFace 6)) p)
    (B : deRhamSec s (opensInter V (bridgeFace (bridgeSwapFace k))) p)
    (U : deRhamSec s (opensInter V (bridgeFace 0)) p)
    (W : deRhamSec s (opensInter V (bridgeFace 1)) p)
    (hA : deRhamDiff K _ p A = 0) (hB : deRhamDiff K _ p B = 0)
    (hU : deRhamDiff K _ p U = 0) (hW : deRhamDiff K _ p W = 0) :
    ∀ j, deRhamDiff K _ p (fourFaceForms s V p k A B U W j) = 0 := by
  have hnu : deRhamDiff K _ p (-U) = 0 := by rw [map_neg, hU, neg_zero]
  have hsb : deRhamDiff K _ p
      ((Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ) • B) = 0 := by
    rw [map_zsmul, hB, smul_zero]
  let δ : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p →
      deRhamSec s (opensInter V (bridgeFace j)) (p + 1) :=
    fun _ ω ↦ deRhamDiff K _ p ω
  unfold fourFaceForms
  refine face_update_closed δ _ ?_ 1 W hW
  refine face_update_closed δ _ ?_ 0 (-U) hnu
  refine face_update_closed δ _ ?_ (bridgeSwapFace k) _ hsb
  refine face_update_closed δ _ ?_ 6 A hA
  exact fun _ ↦ map_zero _

/-- The affine seven-open family on which the bridge cochain lives. -/
abbrev sevenCover (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤) :
    FinAffineCover X := ⟨7, V, hAffine, hCover⟩

/-- One total cochain, concentrated in bidegree `(p,5)`. -/
def bridgeCocycle (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p) :
    (cechAltComplex s (sevenCover V hAffine hCover)).obj (Int.ofNat (p + 5)) :=
  (cechAltBicomplex s (sevenCover V hAffine hCover)).totSingle rfl (bridgeFaces s V p η)

/-- The face identity and de Rham closedness make the single bridge cochain closed. -/
theorem bridgeCocycle_closed
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (hdR : ∀ j, deRhamDiff K _ p (η j) = 0)
    (hCech : ∑ j, (-1 : ℤ) ^ j.val • bridgeFaceRes s V p j (η j) = 0) :
    (cechAltComplex s (sevenCover V hAffine hCover)).d (Int.ofNat (p + 5))
      (bridgeCocycle s V p hAffine hCover η) = 0 := by
  apply (cechAltBicomplex s (sevenCover V hAffine hCover)).totSingle_closed rfl
  · exact Subtype.ext (funext (bridgeFaces_deRham_closed s V p η hdR))
  · exact Subtype.ext (bridgeFaces_cech_closed s V p η hCech)

/-- The total bridge cochain retains its prescribed ordered face values. -/
theorem bridgeCocycle_eval
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p) (j : Fin 7) :
    altComponent s (sevenCover V hAffine hCover) p 5 (bridgeFace j)
      (bridgeCocycle s V p hAffine hCover η) = η j := by
  change (((cechAltBicomplex s (sevenCover V hAffine hCover)).totSingle rfl
    (bridgeFaces s V p η)) p 5 ⟨rfl⟩).val (bridgeFace j) = η j
  exact (congrArg (fun c : cechAltSubmodule s V p 5 ↦ c.val (bridgeFace j))
    ((cechAltBicomplex s (sevenCover V hAffine hCover)).totSingle_self rfl
      (bridgeFaces s V p η))).trans (bridgeFaces_eval s V p η j)

/-- The four-face specialization is one closed total cocycle, using precisely
`A - B - U - V = 0` on the full overlap. -/
theorem fourFaceBridge_closed
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤) (k : Fin 4)
    (A : deRhamSec s (opensInter V (bridgeFace 6)) p)
    (B : deRhamSec s (opensInter V (bridgeFace (bridgeSwapFace k))) p)
    (U : deRhamSec s (opensInter V (bridgeFace 0)) p)
    (W : deRhamSec s (opensInter V (bridgeFace 1)) p)
    (hA : deRhamDiff K _ p A = 0) (hB : deRhamDiff K _ p B = 0)
    (hU : deRhamDiff K _ p U = 0) (hW : deRhamDiff K _ p W = 0)
    (hCancel : bridgeFaceRes s V p 6 A - bridgeFaceRes s V p (bridgeSwapFace k) B -
      bridgeFaceRes s V p 0 U - bridgeFaceRes s V p 1 W = 0) :
    (cechAltComplex s (sevenCover V hAffine hCover)).d (Int.ofNat (p + 5))
      (bridgeCocycle s V p hAffine hCover (fourFaceForms s V p k A B U W)) = 0 :=
  bridgeCocycle_closed s V p hAffine hCover _
    (fourFaceForms_deRham_closed s V p k A B U W hA hB hU hW)
    ((fourFaceForms_cech_identity s V p k A B U W).trans hCancel)

/-- Reindexing by a face inclusion gives precisely the normalized six-open cochain. -/
theorem bridgeFaces_reindex
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p) (j : Fin 7) :
    (fun α : Fin 6 → Fin 6 ↦ (bridgeFaces s V p η).val (bridgeFace j ∘ α)) =
      (alternatingTop s p (V ∘ bridgeFace j) id (η j)).val := by
  apply IsAltCech.ext_top s (V ∘ bridgeFace j)
  · refine ⟨?_, ?_⟩
    · intro α hα
      exact (bridgeFaces s V p η).property.1 (bridgeFace j ∘ α)
        (fun h ↦ hα (fun a b hab ↦ h (congrArg (bridgeFace j) hab)))
    · intro α σ
      exact (bridgeFaces s V p η).property.2 (bridgeFace j ∘ α) σ
  · exact (alternatingTop s p (V ∘ bridgeFace j) id (η j)).property
  · exact (bridgeFaces_eval s V p η j).trans
      (alternatingTop_eval s p (V ∘ bridgeFace j) id (η j) Function.injective_id).symm

/-- A face subfamily is a six-open affine cover whenever it covers the scheme. -/
abbrev sixFaceCover (hAffine : ∀ j, IsAffineOpen (V j)) (j : Fin 7)
    (hCover : ⨆ i, V (bridgeFace j i) = ⊤) : FinAffineCover X :=
  ⟨6, V ∘ bridgeFace j, fun i ↦ hAffine (bridgeFace j i), hCover⟩

/-- Restriction of the single bridge cochain to a face cover, at chain level. -/
theorem bridgeCocycle_restrict
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (j : Fin 7) (hFace : ⨆ i, V (bridgeFace j i) = ⊤) :
    (refinementMap s (sevenCover V hAffine hCover) (sixFaceCover V hAffine j hFace)
      (bridgeFace j) (fun _ ↦ le_rfl)).f (Int.ofNat (p + 5))
      ((cechAltIncl s (sevenCover V hAffine hCover)).f (Int.ofNat (p + 5))
        (bridgeCocycle s V p hAffine hCover η)) =
    (cechAltIncl s (sixFaceCover V hAffine j hFace)).f (Int.ofNat (p + 5))
      (topCochain s p (sixFaceCover V hAffine j hFace) id (η j)) := by
  funext r q h α
  erw [refinementMap_apply]
  change deRhamSecRes s (le_refl (opensInter V (bridgeFace j ∘ α))) r
      ((((cechAltBicomplex s (sevenCover V hAffine hCover)).totSingle rfl
        (bridgeFaces s V p η)) r q h).val (bridgeFace j ∘ α)) =
    (((cechAltBicomplex s (sixFaceCover V hAffine j hFace)).totSingle rfl
      (alternatingTop s p (V ∘ bridgeFace j) id (η j))) r q h).val α
  by_cases hr : r = p
  · subst r
    have hq : q = 5 := by have := h.down; omega
    subst q
    erw [KBicomplex.totSingle_self, KBicomplex.totSingle_self]
    change deRhamSecRes s (le_refl _) p
      ((bridgeFaces s V p η).val (bridgeFace j ∘ α)) = _
    rw [deRhamSecRes_id, LinearMap.id_apply]
    exact congrFun (bridgeFaces_reindex s V p η j) α
  · erw [KBicomplex.totSingle_ne_p _ _ _ _ hr,
      KBicomplex.totSingle_ne_p _ _ _ _ hr]
    exact map_zero _

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap

omit [CharZero K] in
/-- Cover refinement does not change the canonical de Rham class. -/
theorem canonicalClass_refinement [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (U W : FinAffineCover X) (ρ : Fin W.m → Fin U.m)
    (hρ : ∀ i, W.open_ i ≤ U.open_ (ρ i)) (n : ℤ)
    (z : (cechDeRhamComplex s U).H n) :
    H_dR_equiv s hX W n ((refinementMap s U W ρ hρ).mapH n z) =
      H_dR_equiv s hX U n z := by
  rw [refinementMap_mapH_eq_coverIso]
  exact congrArg (fun e : (cechDeRhamComplex s U).H n ≃ₗ[K] H_dR s hX n ↦ e z)
    (H_dR_equiv_comp_coverIso s hX U W n)

/-- The class of the single closed bridge cochain in canonical de Rham cohomology. -/
def bridgeClass [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (hdR : ∀ j, deRhamDiff K _ p (η j) = 0)
    (hCech : ∑ j, (-1 : ℤ) ^ j.val • bridgeFaceRes s V p j (η j) = 0) :
    H_dR s hX (Int.ofNat (p + 5)) :=
  H_dR_equiv s hX (sevenCover V hAffine hCover) (Int.ofNat (p + 5))
    ((cechAltIncl s (sevenCover V hAffine hCover)).mapH (Int.ofNat (p + 5))
      ((cechAltComplex s (sevenCover V hAffine hCover)).mkH (Int.ofNat (p + 5))
        (bridgeCocycle s V p hAffine hCover η)
        (bridgeCocycle_closed s V p hAffine hCover η hdR hCech)))

/-- The normalized top class represented by one six-open face subcover. -/
def sixFaceClass [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (hAffine : ∀ j, IsAffineOpen (V j)) (j : Fin 7)
    (hFace : ⨆ i, V (bridgeFace j i) = ⊤)
    (η : deRhamSec s (opensInter V (bridgeFace j)) p)
    (hη : deRhamDiff K _ p η = 0) : H_dR s hX (Int.ofNat (p + 5)) :=
  H_dR_equiv s hX (sixFaceCover V hAffine j hFace) (Int.ofNat (p + 5))
    ((cechAltIncl s (sixFaceCover V hAffine j hFace)).mapH (Int.ofNat (p + 5))
      ((cechAltComplex s (sixFaceCover V hAffine j hFace)).mkH (Int.ofNat (p + 5))
        (topCochain s p (sixFaceCover V hAffine j hFace) id η)
        (topCochain_closed s p (sixFaceCover V hAffine j hFace) id η hη (Nat.le_refl 6))))

/-- Restriction to a face subcover identifies its top class with the bridge class. -/
theorem bridgeClass_eq_sixFaceClass [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (hdR : ∀ j, deRhamDiff K _ p (η j) = 0)
    (hCech : ∑ j, (-1 : ℤ) ^ j.val • bridgeFaceRes s V p j (η j) = 0)
    (j : Fin 7) (hFace : ⨆ i, V (bridgeFace j i) = ⊤) :
    bridgeClass s V p hX hAffine hCover η hdR hCech =
      sixFaceClass s V p hX hAffine j hFace (η j) (hdR j) := by
  have hn := canonicalClass_refinement s hX (sevenCover V hAffine hCover)
    (sixFaceCover V hAffine j hFace) (bridgeFace j) (fun _ ↦ le_rfl) (Int.ofNat (p + 5))
    ((cechAltIncl s (sevenCover V hAffine hCover)).mapH (Int.ofNat (p + 5))
      ((cechAltComplex s (sevenCover V hAffine hCover)).mkH (Int.ofNat (p + 5))
        (bridgeCocycle s V p hAffine hCover η)
        (bridgeCocycle_closed s V p hAffine hCover η hdR hCech)))
  simp only [KChainMap.mapH_mkH, bridgeCocycle_restrict] at hn
  simpa only [bridgeClass, sixFaceClass, KChainMap.mapH_mkH] using hn.symm

/-- Two six-open face subcovers of one closed bridge represent the same
canonical de Rham class. -/
theorem sixFaceClasses_eq_of_bridge [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (hdR : ∀ j, deRhamDiff K _ p (η j) = 0)
    (hCech : ∑ j, (-1 : ℤ) ^ j.val • bridgeFaceRes s V p j (η j) = 0)
    (i j : Fin 7) (hi : ⨆ a, V (bridgeFace i a) = ⊤)
    (hj : ⨆ a, V (bridgeFace j a) = ⊤) :
    sixFaceClass s V p hX hAffine i hi (η i) (hdR i) =
      sixFaceClass s V p hX hAffine j hj (η j) (hdR j) :=
  (bridgeClass_eq_sixFaceClass s V p hX hAffine hCover η hdR hCech i hi).symm.trans
    (bridgeClass_eq_sixFaceClass s V p hX hAffine hCover η hdR hCech j hj)

end BridgeFaces

end QcrGysinBTMonicProjectiveTraceClose

end

end

section

/-!
# Concrete prerequisites for the monic projective trace

This module constructs the mixed covers over the coefficient field, polynomial
coordinates and regular fraction forms on the actual product charts, vanishing
of eighth forms on their affine subopens, and homogeneous error coefficients
for the elementary cancellation.

The global monic open is the union of its normalized chart opens. Its global
affineness, the mixed affine covers on the product, the four-face comparison,
and the monic fraction evaluation are not proved here.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdData QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap

open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrPfaffianFamily (PfaffianField)
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] QcrGysinBTFourNormal.curveClass QcrGysinBTFourNormal.finiteCurveTrace

namespace QcrGysinBTMonicProjectiveTraceSeal

open QcrGysinBTGenFracTransform QcrGysinBTMonicProjectiveTrace
open QcrHypersurfaceResidue

/-- Hypotheses for the four homogeneous monic equations, including their
separate-variable bounds. -/
structure MonicData (G : Fin 4 → S₆ PfaffianField) where
  d : Fin 4 → ℕ
  H : Fin 4 → S₆ PfaffianField
  degree_pos : ∀ k, 0 < d k
  homogeneous : ∀ k, (G k).IsHomogeneous (d k)
  monic : ∀ k, G k = Y k ^ d k + H k
  remainder_mem : ∀ k, H k ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
  remainder_degree : ∀ k, (H k).degreeOf (Fin.natAdd 2 k) < d k
  remainder_vars : ∀ k, (H k).vars ⊆ {0, 1, Fin.natAdd 2 k}

/-- Ordered generators at stage `r`, before taking projective basic opens. -/
def stageGenerators (G : Fin 4 → S₆ PfaffianField) (r : Fin 5) : Fin 6 → S₆ PfaffianField :=
  sixTuple (MvPolynomial.X 0) (MvPolynomial.X 1)
    (fun k ↦ if k.val < r.val then Y k else G k)

/-- Degrees of the ordered stage generators. -/
def stageDegrees (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (r : Fin 5) : Fin 6 → ℕ :=
  Sum.elim ![1, 1] (fun k ↦ if k.val < r.val then 1 else hG.d k) ∘
    (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm

/-- Every stage generator has its recorded degree. -/
theorem stageGenerators_homogeneous (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5) (i : Fin 6) :
    (stageGenerators G r i).IsHomogeneous (stageDegrees G hG r i) := by
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).surjective i
  cases i with
  | inl i =>
      fin_cases i <;> exact MvPolynomial.isHomogeneous_X _ _
  | inr k =>
      simpa only [stageGenerators, stageDegrees, sixTuple, Function.comp_apply,
        Equiv.symm_apply_apply, Sum.elim_inr, apply_ite] using
        (show (if k.val < r.val then Y k else G k).IsHomogeneous
          (if k.val < r.val then 1 else hG.d k) from
          by split_ifs <;> first | exact MvPolynomial.isHomogeneous_X _ _ | exact hG.homogeneous k)

/-- Every denominator defines an affine projective basic open. -/
theorem stageDegrees_pos (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5) (i : Fin 6) : 0 < stageDegrees G hG r i := by
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).surjective i
  cases i with
  | inl i => fin_cases i <;> exact Nat.zero_lt_one
  | inr k =>
      simp only [stageDegrees, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      split_ifs <;> first | exact Nat.zero_lt_one | exact hG.degree_pos k

/-- Distinguished monic open on projective space over the coefficient field. -/
def fieldMonicBasicOpen (F : S₆ PfaffianField) : (ProjSpace PfaffianField 5).Opens :=
  Proj.basicOpen (ProjGrad PfaffianField 5) F

theorem fieldMonicBasicOpen_isAffine {F : S₆ PfaffianField} {d : ℕ}
    (hd : 0 < d) (hF : F.IsHomogeneous d) : IsAffineOpen (fieldMonicBasicOpen F) :=
  Proj.isAffineOpen_basicOpen (ProjGrad PfaffianField 5) F hF hd

/-- The five stages interpolate between the monic and coordinate generators. -/
def fieldStageOpens (G : Fin 4 → S₆ PfaffianField) (r : Fin 5) :
    Fin 6 → (ProjSpace PfaffianField 5).Opens :=
  fun i ↦ fieldMonicBasicOpen (stageGenerators G r i)

theorem fieldStageOpens_isAffine (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5) (i : Fin 6) : IsAffineOpen (fieldStageOpens G r i) :=
  fieldMonicBasicOpen_isAffine (stageDegrees_pos G hG r i) (stageGenerators_homogeneous G hG r i)

/-- The final ordered family is precisely the standard coordinate family. -/
theorem stageGenerators_four (G : Fin 4 → S₆ PfaffianField) :
    stageGenerators G 4 = MvPolynomial.X := by
  funext i
  fin_cases i <;> rfl

/-- The ideal generated by the two coordinate hyperplanes is contained in a
prime containing both coordinates. -/
private theorem remainder_mem_prime (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (I : Ideal (S₆ PfaffianField)) (hx : MvPolynomial.X 0 ∈ I)
    (hz : MvPolynomial.X 1 ∈ I) (k : Fin 4) : hG.H k ∈ I := by
  exact (Ideal.span_le.mpr (Set.pair_subset hx hz)) (hG.remainder_mem k)

/-- The mixed monic-coordinate family covers projective space over the
coefficient field at every stage. -/
theorem fieldStageOpens_covers (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5) : ⨆ i, fieldStageOpens G r i = ⊤ := by
  apply top_le_iff.mp
  intro p _
  by_contra hp
  have hall : ∀ i, stageGenerators G r i ∈ p.asHomogeneousIdeal := by
    simpa only [TopologicalSpace.Opens.mem_iSup, fieldStageOpens, fieldMonicBasicOpen,
      Proj.mem_basicOpen, not_exists, Classical.not_not] using hp
  have hx : MvPolynomial.X 0 ∈ p.asHomogeneousIdeal.toIdeal := hall 0
  have hz : MvPolynomial.X 1 ∈ p.asHomogeneousIdeal.toIdeal := hall 1
  have hnormal (k : Fin 4) : Y k ∈ p.asHomogeneousIdeal.toIdeal := by
    have hk : stageGenerators G r (Fin.natAdd 2 k) ∈ p.asHomogeneousIdeal.toIdeal :=
      hall (Fin.natAdd 2 k)
    have hindex : stageGenerators G r (Fin.natAdd 2 k) =
        if k.val < r.val then Y k else G k := by
      fin_cases k <;> rfl
    rw [hindex] at hk
    by_cases hkr : k.val < r.val
    · simpa only [ite_eq_left hkr] using hk
    · have hg : G k ∈ p.asHomogeneousIdeal.toIdeal := by simpa only [ite_eq_right hkr] using hk
      have hpow : Y k ^ hG.d k ∈ p.asHomogeneousIdeal.toIdeal := by
        rw [hG.monic k] at hg
        exact (p.asHomogeneousIdeal.toIdeal.add_mem_iff_left
          (remainder_mem_prime G hG _ hx hz k)).mp hg
      exact p.isPrime.mem_of_pow_mem _ hpow
  have hcoord : ∀ i : Fin 6, MvPolynomial.X i ∈ p.asHomogeneousIdeal := by
    intro i
    fin_cases i
    · exact hx
    · exact hz
    · exact hnormal 0
    · exact hnormal 1
    · exact hnormal 2
    · exact hnormal 3
  have hstd : p ∈ ⨆ i : Fin 6, projOpen PfaffianField 5 i := by
    rw [iSup_projOpen_eq_top]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hstd
  exact hi (hcoord i)

/-- The mixed affine cover over the coefficient field. -/
def fieldStageCover (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (r : Fin 5) :
    FinAffineCover (ProjSpace PfaffianField 5) where
  m := 6
  open_ := fieldStageOpens G r
  isAffine := fieldStageOpens_isAffine G hG r
  covers := fieldStageOpens_covers G hG r

/-- Stage four retains the order of the standard projective cover. -/
theorem fieldStageCover_four (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) :
    fieldStageCover G hG 4 = projStdCover PfaffianField 5 := by
  unfold fieldStageCover projStdCover
  congr 1
  exact congrArg (fun f : Fin 6 → S₆ PfaffianField ↦ fun i ↦ fieldMonicBasicOpen (f i))
    (stageGenerators_four G)

/-! The following dimension argument uses the frozen product splitting. -/

private theorem productIntersection_eq {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    projectiveProductCover.inter α = projectivePr5 ⁻¹ᵁ (stdCover.inter α) := by
  ext x
  simp [FinAffineCover.inter, opensInter, projectiveProductCover, stdCover, TopologicalSpace.Opens.coe_iInf]

/-- The absolute eighth exterior power vanishes on every standard
product-chart intersection. -/
theorem productIntersection_eight_subsingleton {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    Subsingleton (deRhamSec sAmbientP5L (projectiveProductCover.inter α) 8) :=
  ⟨fun x y ↦ (QcrGysinBTProductEval.productForms_eq_zero α 8 (by decide) x).trans
    (QcrGysinBTProductEval.productForms_eq_zero α 8 (by decide) y).symm⟩

/-- Vanishing of differential forms passes from an affine open to any affine
subopen by formally étale base change. -/
theorem deRhamSec_subsingleton_of_le {K : Type} [Field K] {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ≤ V) (p : ℕ)
    [Subsingleton (deRhamSec s V p)] : Subsingleton (deRhamSec s U p) := by
  let f := secRes s hUV
  let _ : Algebra (Sec s V) (Sec s U) := f.toRingHom.toAlgebra
  have _ : IsScalarTower K (Sec s V) (Sec s U) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (f.commutes k).symm
  have he : f.toRingHom.Etale := by
    have heq : (𝟙 X : X ⟶ X).appLE V U hUV = X.presheaf.map (homOfLE hUV).op := rfl
    have hf := Scheme.Hom.etale_appLE (𝟙 X) hV hU hUV
    rw [heq] at hf
    exact hf
  let _ : Algebra.Etale (Sec s V) (Sec s U) := he
  exact (deRhamModuleBaseChange K (Sec s V) (Sec s U) p).symm.injective.subsingleton

/-- Eighth forms vanish on any affine open contained in one of the six
standard product charts. This covers all affine intersections needed by a
seven-open bridge that retain a coordinate chart. -/
theorem productChart_eight_subsingleton {U : ambientP5L.Opens}
    (hU : IsAffineOpen U) (j : Fin 6) (hUj : U ≤ projectiveProductCover.open_ j) :
    Subsingleton (deRhamSec sAmbientP5L U 8) := by
  have hchart : projectiveProductCover.inter (fun _ : Fin 1 ↦ j) =
      projectiveProductCover.open_ j := by simp only [FinAffineCover.inter, opensInter, iInf_const]
  have hzero := productIntersection_eight_subsingleton (fun _ : Fin 1 ↦ j)
  rw [hchart] at hzero
  exact deRhamSec_subsingleton_of_le sAmbientP5L hU (projectiveProductCover.isAffine j) hUj 8

/-- Every seven-form on such an affine open is closed for dimensional reasons. -/
theorem productChart_seven_closed {U : ambientP5L.Opens}
    (hU : IsAffineOpen U) (j : Fin 6) (hUj : U ≤ projectiveProductCover.open_ j)
    (η : deRhamSec sAmbientP5L U 7) : deRhamDiff GenericField _ 7 η = 0 :=
  (productChart_eight_subsingleton hU j hUj).elim _ _

/-- The monic remainder is homogeneous in the same degree as its equation. -/
theorem MonicData.remainder_homogeneous {G : Fin 4 → S₆ PfaffianField}
    (hG : MonicData G) (k : Fin 4) : (hG.H k).IsHomogeneous (hG.d k) := by
  have hy : (Y k ^ hG.d k : S₆ PfaffianField).IsHomogeneous (hG.d k) := by
    simpa only [one_mul, Y] using (MvPolynomial.isHomogeneous_X PfaffianField (Fin.natAdd 2 k)).pow (hG.d k)
  simpa only [hG.monic, add_sub_cancel_left] using (hG.homogeneous k).sub hy

/-- The finite geometric quotient has the exact homogeneous degree required
by the replacement denominator. -/
theorem coordinateQuotient_homogeneous {G : Fin 4 → S₆ PfaffianField}
    (hG : MonicData G) (a b : ℕ) (k : Fin 4) :
    (coordinateQuotient hG.H hG.d a b k).IsHomogeneous (hG.d k * (a + b - 1 - 1)) := by
  apply geometricQuotient_homogeneous
  · simpa only [one_mul, Y] using (MvPolynomial.isHomogeneous_X PfaffianField (Fin.natAdd 2 k)).pow (hG.d k)
  · exact hG.remainder_homogeneous k

/-- Projection to a total homogeneous degree commutes with multiplication by
a homogeneous factor, with the corresponding degree shift. -/
private theorem homogeneousComponent_mul_right (P Q : S₆ PfaffianField) (n m : ℕ)
    (hQ : Q.IsHomogeneous m) (hmn : m ≤ n) :
    MvPolynomial.homogeneousComponent n (P * Q) =
      MvPolynomial.homogeneousComponent (n - m) P * Q := by
  have hcomp (R : S₆ PfaffianField) (j : ℕ) :
      (DirectSum.decompose (ProjGrad PfaffianField 5) R j : S₆ PfaffianField) =
        MvPolynomial.homogeneousComponent j R :=
    MvPolynomial.decomposition.decompose'_apply R j
  simpa only [hcomp] using
    (DirectSum.coe_decompose_mul_of_right_mem_of_le (ProjGrad PfaffianField 5) hQ hmn
      (a := P))

/-- Homogeneous components of the frozen, arbitrarily chosen ideal coefficients.
The first index corresponds to the coordinate omitted by that error face. -/
def homogeneousPowerCoeffs {G : Fin 4 → S₆ PfaffianField} (hG : MonicData G)
    (a b : ℕ) (k : Fin 4) (i : Fin 2) : S₆ PfaffianField :=
  MvPolynomial.homogeneousComponent (hG.d k * (a + b - 1) - (![a, b] i))
    (coordinatePowerCoeffs (MvPolynomial.X 0) (MvPolynomial.X 1)
      (hG.H k) a b (hG.remainder_mem k) i)

theorem homogeneousPowerCoeffs_homogeneous {G : Fin 4 → S₆ PfaffianField}
    (hG : MonicData G) (a b : ℕ) (k : Fin 4) (i : Fin 2) :
    (homogeneousPowerCoeffs hG a b k i).IsHomogeneous
      (hG.d k * (a + b - 1) - (![a, b] i)) :=
  MvPolynomial.homogeneousComponent_isHomogeneous _ _

/-- Taking the total homogeneous component preserves the coordinate-power
remainder identity, while giving both coefficients their required weights. -/
theorem homogeneousPowerCoeffs_relation {G : Fin 4 → S₆ PfaffianField}
    (hG : MonicData G) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (k : Fin 4) :
    homogeneousPowerCoeffs hG a b k 0 * MvPolynomial.X 0 ^ a +
      homogeneousPowerCoeffs hG a b k 1 * MvPolynomial.X 1 ^ b =
        (-hG.H k) ^ (a + b - 1) := by
  have hNa : a ≤ hG.d k * (a + b - 1) :=
    (show a ≤ a + b - 1 by omega).trans (Nat.le_mul_of_pos_left _ (hG.degree_pos k))
  have hNb : b ≤ hG.d k * (a + b - 1) :=
    (show b ≤ a + b - 1 by omega).trans (Nat.le_mul_of_pos_left _ (hG.degree_pos k))
  have hp : ((-hG.H k) ^ (a + b - 1)).IsHomogeneous (hG.d k * (a + b - 1)) :=
    (hG.remainder_homogeneous k).neg.pow _
  have h := congrArg (MvPolynomial.homogeneousComponent (hG.d k * (a + b - 1)))
    (coordinatePowerCoeffs_relation (MvPolynomial.X 0) (MvPolynomial.X 1)
      (hG.H k) a b (hG.remainder_mem k))
  rw [map_add, homogeneousComponent_mul_right _ _ _ a (by
    simpa only [one_mul] using (MvPolynomial.isHomogeneous_X PfaffianField (0 : Fin 6)).pow a) hNa,
    homogeneousComponent_mul_right _ _ _ b (by
    simpa only [one_mul] using (MvPolynomial.isHomogeneous_X PfaffianField (1 : Fin 6)).pow b) hNb,
    MvPolynomial.homogeneousComponent_eq_self hp] at h
  exact h

/-- Actual polynomial coordinate ring of a standard product chart, with its
structure over the generic field. -/
def productChartPolynomialEquiv (j : Fin 6) :
    MvPolynomial (Fin 5) PfaffianField ≃ₐ[GenericField]
      Sec sAmbientP5L (projectiveProductCover.open_ j) :=
  ((MvPolynomial.algebraTensorAlgEquiv (σ := Fin 5) GenericField PfaffianField).restrictScalars
      GenericField).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : PfaffianField ≃ₐ[GenericField] PfaffianField)
      ((projAwayEquivPoly GenericField 5 j).symm.trans
        (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
          (mem_ProjGrad_X GenericField 5 j) Nat.zero_lt_one))).trans
    ((Algebra.TensorProduct.congr coefficientSectionsEquiv.symm (AlgEquiv.refl)).trans
      (affineProductSectionsEquiv projectiveProductData (stdCover.isAffine j))))

/-- Dehomogenize a coefficient-field polynomial on a genuine product chart. -/
def productChartPolynomial (j : Fin 6) : S₆ PfaffianField →+*
    Sec sAmbientP5L (projectiveProductCover.open_ j) :=
  (productChartPolynomialEquiv j).toRingHom.comp (dehomogPoly PfaffianField 5 j).toRingHom

/-- The normalized local distinguished open `D(F / Z_j^degree(F))`. -/
def productChartBasicOpen (j : Fin 6) (F : S₆ PfaffianField) : ambientP5L.Opens :=
  ambientP5L.basicOpen (secToΓ sAmbientP5L (projectiveProductCover.open_ j)
    (productChartPolynomial j F))

theorem productChartBasicOpen_le (j : Fin 6) (F : S₆ PfaffianField) :
    productChartBasicOpen j F ≤ projectiveProductCover.open_ j :=
  ambientP5L.basicOpen_le _

theorem productChartBasicOpen_isAffine (j : Fin 6) (F : S₆ PfaffianField) :
    IsAffineOpen (productChartBasicOpen j F) :=
  (projectiveProductCover.isAffine j).basicOpen _

/-- Polynomial coordinates restricted to the local distinguished open. -/
def productChartLocalPolynomial (j : Fin 6) (F : S₆ PfaffianField) :
    MvPolynomial (Fin 5) PfaffianField →ₐ[GenericField]
      Sec sAmbientP5L (productChartBasicOpen j F) :=
  (secRes sAmbientP5L (productChartBasicOpen_le j F)).comp
    (productChartPolynomialEquiv j).toAlgHom

/-- The coefficient-field map on that open. -/
def productChartLocalCoefficients (j : Fin 6) (F : S₆ PfaffianField) :
    PfaffianField →ₐ[GenericField] Sec sAmbientP5L (productChartBasicOpen j F) :=
  (productChartLocalPolynomial j F).comp
    { toRingHom := MvPolynomial.C
      commutes' := fun _ ↦ rfl }

/-- The Euler volume after normalizing the `j`th coordinate to one. -/
def productChartVolume (j : Fin 6) (F : S₆ PfaffianField) :
    deRhamSec sAmbientP5L (productChartBasicOpen j F) 5 :=
  (-1 : ℤ) ^ j.val • exteriorPower.ιMulti _ 5 (fun i ↦
    KaehlerDifferential.D GenericField _ (productChartLocalPolynomial j F (MvPolynomial.X i)))

/-- The normalized denominator is a unit on its actual distinguished open. -/
theorem productChartDenominator_isUnit (j : Fin 6) (F : S₆ PfaffianField) :
    IsUnit (secRes sAmbientP5L (productChartBasicOpen_le j F) (productChartPolynomial j F)) :=
  ambientP5L.toRingedSpace.isUnit_res_basicOpen _

/-- A genuine regular homogeneous-fraction seven-form on the part of `D(F)`
inside the `j`th standard product chart. Homogeneity is needed for gluing these
local forms, but not for their regularity on this open. -/
def productChartFraction (j : Fin 6) (F P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) :
    deRhamSec sAmbientP5L (productChartBasicOpen j F) 7 :=
  (secRes sAmbientP5L (productChartBasicOpen_le j F) (productChartPolynomial j P) *
    Ring.inverse (secRes sAmbientP5L (productChartBasicOpen_le j F)
      (productChartPolynomial j F))) •
    deRhamWedge GenericField _ 2 5
      (deRhamMap (productChartLocalCoefficients j F) 2 β) (productChartVolume j F)

/-- The local regular fraction form is closed because its eighth forms vanish. -/
theorem productChartFraction_closed (j : Fin 6) (F P : S₆ PfaffianField)
    (β : deRhamModule GenericField PfaffianField 2) :
    deRhamDiff GenericField _ 7 (productChartFraction j F P β) = 0 :=
  productChart_seven_closed (productChartBasicOpen_isAffine j F) j
    (productChartBasicOpen_le j F) _

/-- The homogeneous coefficients satisfy the same elementary denominator
replacement relation as the frozen arbitrary ideal coefficients. -/
theorem homogeneous_coordinate_swap_relation {G : Fin 4 → S₆ PfaffianField}
    (hG : MonicData G) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (k : Fin 4) :
    Y k ^ (hG.d k * (a + b - 1)) = coordinateQuotient hG.H hG.d a b k * G k +
      (homogeneousPowerCoeffs hG a b k 0 * MvPolynomial.X 0 ^ a +
        homogeneousPowerCoeffs hG a b k 1 * MvPolynomial.X 1 ^ b) := by
  rw [homogeneousPowerCoeffs_relation hG a b ha hb k]
  simpa only [coordinateQuotient, hG.monic, pow_mul] using
    power_reduction (Y k ^ hG.d k) (hG.H k) (a + b - 1)

/-- The cancellation applies to regular forms over section rings, including
empty intersections, without using a field inverse. -/
theorem two_face_form_cancellation {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x z g y q u v : R) (hx : IsUnit x) (hz : IsUnit z) (hg : IsUnit g) (hy : IsUnit y)
    (h : y = q * g + u * x + v * z) (ω : M) :
    (Ring.inverse x * Ring.inverse z * Ring.inverse g) • ω =
      (q * Ring.inverse x * Ring.inverse z * Ring.inverse y) • ω +
      (u * Ring.inverse z * Ring.inverse g * Ring.inverse y) • ω +
      (v * Ring.inverse x * Ring.inverse g * Ring.inverse y) • ω := by
  rw [← add_smul, ← add_smul]
  exact congrArg (fun c : R ↦ c • ω)
    (two_face_cancellation_of_inverses x z g y q u v _ _ _ _
      (Ring.mul_inverse_cancel x hx) (Ring.mul_inverse_cancel z hz)
      (Ring.mul_inverse_cancel g hg) (Ring.mul_inverse_cancel y hy) h)

/-- The elementary monic cancellation after any polynomial evaluation into a
section ring. Multiplication by a common numerator or the other three normal
denominators can be included in the form `ω`. -/
theorem monic_fraction_cancellation_of_units {G : Fin 4 → S₆ PfaffianField}
    (hG : MonicData G) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (k : Fin 4)
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : S₆ PfaffianField →+* R)
    (hx : IsUnit (φ (MvPolynomial.X 0 ^ a)))
    (hz : IsUnit (φ (MvPolynomial.X 1 ^ b))) (hg : IsUnit (φ (G k)))
    (hy : IsUnit (φ (Y k ^ (hG.d k * (a + b - 1))))) (ω : M) :
    (Ring.inverse (φ (MvPolynomial.X 0 ^ a)) * Ring.inverse (φ (MvPolynomial.X 1 ^ b)) *
        Ring.inverse (φ (G k))) • ω =
      (φ (coordinateQuotient hG.H hG.d a b k) * Ring.inverse (φ (MvPolynomial.X 0 ^ a)) *
        Ring.inverse (φ (MvPolynomial.X 1 ^ b)) *
        Ring.inverse (φ (Y k ^ (hG.d k * (a + b - 1))))) • ω +
      (φ (homogeneousPowerCoeffs hG a b k 0) * Ring.inverse (φ (MvPolynomial.X 1 ^ b)) *
        Ring.inverse (φ (G k)) * Ring.inverse (φ (Y k ^ (hG.d k * (a + b - 1))))) • ω +
      (φ (homogeneousPowerCoeffs hG a b k 1) * Ring.inverse (φ (MvPolynomial.X 0 ^ a)) *
        Ring.inverse (φ (G k)) * Ring.inverse (φ (Y k ^ (hG.d k * (a + b - 1))))) • ω := by
  apply two_face_form_cancellation _ _ _ _ _ _ _ hx hz hg hy
  simpa only [map_add, map_mul, add_assoc] using
    congrArg φ (homogeneous_coordinate_swap_relation hG a b ha hb k)

/-- Union of the normalized distinguished opens on the actual product.
For homogeneous equations this is the candidate global `D(F)`; chart agreement
and its global affineness are not asserted by this definition. -/
def monicBasicOpen (F : S₆ PfaffianField) : ambientP5L.Opens :=
  ⨆ j : Fin 6, productChartBasicOpen j F

theorem productChartBasicOpen_le_monicBasicOpen (j : Fin 6) (F : S₆ PfaffianField) :
    productChartBasicOpen j F ≤ monicBasicOpen F :=
  le_iSup (fun j : Fin 6 ↦ productChartBasicOpen j F) j

end QcrGysinBTMonicProjectiveTraceSeal

end

end

section

/-!
# Product base change and mixed affine bridge covers

The actual fiber product is identified with projective five-space over the
Pfaffian field by proving the fiber-product universal property on six affine
charts. The monic stage covers are transported through that isomorphism,
including their exact ordered standard-cover endpoint. The seven-open bridge
families have affine faces, covering old and new subfamilies, and closed
seven-forms on every six-fold face intersection.

The homogeneous fraction chart-agreement identity, the concrete four-face
cancellation, the stage fraction classes, and their evaluation are not proved
in this module.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdData QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap

open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrPfaffianFamily (PfaffianField)
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] QcrGysinBTFourNormal.curveClass QcrGysinBTFourNormal.finiteCurveTrace

namespace QcrGysinBTMonicProjectiveTraceFinal

open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTMonicProjectiveTrace
open QcrGysinBTGenFracTransform
open QcrHypersurfaceResidue QcrPfaffianFamily CategoryTheory.Limits

/-- Extension of coefficients, preserving the homogeneous grading. -/
abbrev coefficientGraded : ProjGrad GenericField 5 →+*ᵍ ProjGrad PfaffianField 5 where
  toRingHom := MvPolynomial.map genericToPfaffian
  map_mem hp := hp.map genericToPfaffian

private theorem coefficientGraded_irrelevant :
    HomogeneousIdeal.irrelevant (ProjGrad PfaffianField 5) ≤
      (HomogeneousIdeal.irrelevant (ProjGrad GenericField 5)).map coefficientGraded := by
  refine (HomogeneousIdeal.irrelevant_le _).mpr ?_
  intro n hn p hp
  have hspan : p ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin 6))) := by
    apply MvPolynomial.mem_ideal_span_X_image.mpr
    intro m hm
    by_contra hi
    have hm0 : m = 0 := Finsupp.ext fun i ↦ by simpa using not_exists.mp hi i
    have hd := (show p.IsHomogeneous n from hp).degree_eq_sum_deg_support hm
    simp only [hm0, Finsupp.support_zero, Finset.sum_empty] at hd
    exact (Nat.ne_of_gt hn) hd
  refine (Ideal.span_le.mpr ?_) hspan
  rintro _ ⟨j, _, rfl⟩
  exact (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from
    MvPolynomial.map_X _ _ ) ▸
      Ideal.mem_map_of_mem coefficientGraded.toRingHom
        (HomogeneousIdeal.mem_irrelevant_of_mem (ProjGrad GenericField 5)
          Nat.zero_lt_one (mem_ProjGrad_X GenericField 5 j))

/-- The map of projective spaces induced by extension of the coefficient field. -/
def fieldToGeneric : ProjSpace PfaffianField 5 ⟶ ProjSpace GenericField 5 :=
  Proj.map coefficientGraded coefficientGraded_irrelevant

/-- Coefficient extension preserves each ordered standard coordinate open. -/
theorem fieldToGeneric_preimage_projOpen (j : Fin 6) :
    fieldToGeneric ⁻¹ᵁ projOpen GenericField 5 j = projOpen PfaffianField 5 j := by
  exact congrArg (Proj.basicOpen (ProjGrad PfaffianField 5)) (MvPolynomial.map_X _ j)

/-- The six homogeneous-localization charts, in coordinate order. -/
abbrev coordinateChartCover (K : Type) [Field K] : (ProjSpace K 5).OpenCover where
  I₀ := Fin 6
  X j := Spec (CommRingCat.of (HomogeneousLocalization.Away (ProjGrad K 5) (MvPolynomial.X j)))
  f j := Proj.awayι (ProjGrad K 5) (MvPolynomial.X j) (mem_ProjGrad_X K 5 j)
    Nat.zero_lt_one
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun j ↦ Proj.instIsOpenImmersionAwayι (ProjGrad K 5) _ _ _⟩
    intro x
    have hx : x ∈ ⨆ j, projOpen K 5 j := by rw [iSup_projOpen_eq_top]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    refine ⟨j, ?_⟩
    change x ∈ (Proj.awayι (ProjGrad K 5) (MvPolynomial.X j)
      (mem_ProjGrad_X K 5 j) Nat.zero_lt_one).opensRange
    rw [Proj.opensRange_awayι]
    exact hj

private def awayEquivOfEq {A : Type} [CommRing A]
    {σ : Type} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {x y : A} (h : x = y) :
    HomogeneousLocalization.Away 𝒜 x ≃+* HomogeneousLocalization.Away 𝒜 y := by
  subst h
  exact RingEquiv.refl _

private theorem awayι_comp_map_of_eq {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {m : ℕ} (hm : 0 < m) {x : A} {y : B}
    (hx : x ∈ 𝒜 m) (hy : y ∈ ℬ m) (hxy : φ x = y) :
    Proj.awayι ℬ y hy hm ≫ Proj.map φ hφ =
      Spec.map (CommRingCat.ofHom ((awayEquivOfEq (𝒜 := ℬ) hxy).toRingHom.comp
        (HomogeneousLocalization.Away.map φ x))) ≫ Proj.awayι 𝒜 x hx hm := by
  subst y
  simpa [awayEquivOfEq] using Proj.awayι_comp_map φ hφ hm x hx

private theorem away_cast_map_mk {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) {d : ℕ} {f : A} {y : B}
    (hf : f ∈ 𝒜 d) (hy : y ∈ ℬ d) (hfy : φ f = y)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) :
    awayEquivOfEq (𝒜 := ℬ) hfy
      (HomogeneousLocalization.Away.map φ f (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)) =
    HomogeneousLocalization.Away.mk ℬ hy n (φ a) (φ.map_mem ha) := by
  subst y
  exact HomogeneousLocalization.Away.map_mk φ f hf n a ha

/-- Coefficient extension on the degree-zero localization of a coordinate chart. -/
def coefficientAwayMap (j : Fin 6) :
    HomogeneousLocalization.Away (ProjGrad GenericField 5) (MvPolynomial.X j) →+*
      HomogeneousLocalization.Away (ProjGrad PfaffianField 5) (MvPolynomial.X j) :=
  (awayEquivOfEq (𝒜 := ProjGrad PfaffianField 5)
    (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from
      MvPolynomial.map_X _ _)).toRingHom.comp
        (HomogeneousLocalization.Away.map coefficientGraded (MvPolynomial.X j))

private theorem fieldToGeneric_comp_structure :
    fieldToGeneric ≫ sProjSpace GenericField 5 = sProjSpace PfaffianField 5 ≫ sP := by
  apply (coordinateChartCover PfaffianField).hom_ext
  dsimp only [coordinateChartCover]
  intro j
  have hm := awayι_comp_map_of_eq coefficientGraded coefficientGraded_irrelevant
    Nat.zero_lt_one (mem_ProjGrad_X GenericField 5 j) (mem_ProjGrad_X PfaffianField 5 j)
    (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from MvPolynomial.map_X _ _)
  change Proj.awayι (ProjGrad PfaffianField 5) (MvPolynomial.X j)
      (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one ≫
      (Proj.map coefficientGraded coefficientGraded_irrelevant ≫ sProjSpace GenericField 5) = _
  rw [← Category.assoc, hm, Category.assoc]
  unfold sProjSpace sProj sP
  simp only [Category.assoc, Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  convert away_cast_map_mk coefficientGraded (mem_ProjGrad_X GenericField 5 j)
    (mem_ProjGrad_X PfaffianField 5 j)
    (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from MvPolynomial.map_X _ _)
    0 (MvPolynomial.C c) (MvPolynomial.isHomogeneous_C (Fin 6) c) using 1
  · rfl
  · apply HomogeneousLocalization.val_injective
    change Localization.mk (MvPolynomial.C (genericToPfaffian c)) 1 =
      Localization.mk ((MvPolynomial.map genericToPfaffian) (MvPolynomial.C c)) 1
    rw [MvPolynomial.map_C]

/-- The comparison morphism from projective space over the coefficient field
into the actual fiber product. -/
def fieldToAmbient : ProjSpace PfaffianField 5 ⟶ ambientP5L :=
  pullback.lift (sProjSpace PfaffianField 5) fieldToGeneric
    fieldToGeneric_comp_structure.symm

/-- The comparison respects the projective projection. -/
theorem fieldToAmbient_projectivePr5 : fieldToAmbient ≫ projectivePr5 = fieldToGeneric :=
  pullback.lift_snd _ _ _

/-- The comparison respects the coefficient projection. -/
theorem fieldToAmbient_projectivePrP :
    fieldToAmbient ≫ projectivePrP = sProjSpace PfaffianField 5 :=
  pullback.lift_fst _ _ _

/-- The six chart inverse images have the exact original coordinate order. -/
theorem fieldToAmbient_preimage_productChart (j : Fin 6) :
    fieldToAmbient ⁻¹ᵁ projectiveProductCover.open_ j = projOpen PfaffianField 5 j := by
  change fieldToAmbient ⁻¹ᵁ (projectivePr5 ⁻¹ᵁ projOpen GenericField 5 j) = _
  rw [← Scheme.Hom.comp_preimage, fieldToAmbient_projectivePr5]
  exact fieldToGeneric_preimage_projOpen j

private theorem dehomog_map (j : Fin 6) (p : S₆ GenericField) :
    dehomogPoly PfaffianField 5 j (MvPolynomial.map genericToPfaffian p) =
      MvPolynomial.map genericToPfaffian (dehomogPoly GenericField 5 j p) := by
  suffices (dehomogPoly PfaffianField 5 j).toRingHom.comp (MvPolynomial.map genericToPfaffian) =
      (MvPolynomial.map genericToPfaffian).comp (dehomogPoly GenericField 5 j).toRingHom from
    RingHom.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [dehomogPoly]
  · intro i
    simp [dehomogPoly, chartVar]
    split_ifs <;> simp

/-- Under dehomogenized polynomial coordinates the chart map is ordinary
extension of coefficients. -/
theorem coefficientAwayMap_polynomial (j : Fin 6) :
    (projAwayEquivPoly PfaffianField 5 j).toRingHom.comp (coefficientAwayMap j) =
      (MvPolynomial.map genericToPfaffian).comp (projAwayEquivPoly GenericField 5 j).toRingHom := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (ProjGrad GenericField 5) (mem_ProjGrad_X GenericField 5 j) z
  have he := away_cast_map_mk coefficientGraded (mem_ProjGrad_X GenericField 5 j)
    (mem_ProjGrad_X PfaffianField 5 j)
    (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from MvPolynomial.map_X _ _)
    n p hp
  exact (congrArg (projAwayEquivPoly PfaffianField 5 j) he).trans
    ((projAwayEquivPoly_mk PfaffianField 5 j n (coefficientGraded p) (coefficientGraded.map_mem hp)).trans
      ((dehomog_map j p).trans
        (congrArg (MvPolynomial.map genericToPfaffian)
          (projAwayEquivPoly_mk GenericField 5 j n p hp).symm)))

attribute [local instance] MvPolynomial.algebraMvPolynomial in
private theorem coefficientAwayMap_isPushout (j : Fin 6) :
    IsPushout (CommRingCat.ofHom genericToPfaffian)
      (CommRingCat.ofHom (algebraMap GenericField
        (ProjSecAway (projZeroEquiv GenericField 5) (MvPolynomial.X j))))
      (CommRingCat.ofHom (algebraMap PfaffianField
        (ProjSecAway (projZeroEquiv PfaffianField 5) (MvPolynomial.X j))))
      (CommRingCat.ofHom (coefficientAwayMap j)) := by
  have hp := CommRingCat.isPushout_of_isPushout GenericField PfaffianField
    (MvPolynomial (Fin 5) GenericField) (MvPolynomial (Fin 5) PfaffianField)
  refine hp.of_iso (Iso.refl _) (Iso.refl _)
    (projAwayEquivPoly GenericField 5 j).symm.toRingEquiv.toCommRingCatIso
    (projAwayEquivPoly PfaffianField 5 j).symm.toRingEquiv.toCommRingCatIso ?_ ?_ ?_ ?_
  · rfl
  · apply CommRingCat.hom_ext
    exact RingHom.ext (projAwayEquivPoly GenericField 5 j).symm.commutes
  · apply CommRingCat.hom_ext
    exact RingHom.ext (projAwayEquivPoly PfaffianField 5 j).symm.commutes
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    apply (projAwayEquivPoly PfaffianField 5 j).injective
    have he := RingHom.congr_fun (coefficientAwayMap_polynomial j)
      ((projAwayEquivPoly GenericField 5 j).symm p)
    change (projAwayEquivPoly PfaffianField 5 j)
      (coefficientAwayMap j ((projAwayEquivPoly GenericField 5 j).symm p)) =
        MvPolynomial.map genericToPfaffian
          ((projAwayEquivPoly GenericField 5 j) ((projAwayEquivPoly GenericField 5 j).symm p)) at he
    change (projAwayEquivPoly PfaffianField 5 j)
        ((projAwayEquivPoly PfaffianField 5 j).symm (MvPolynomial.map genericToPfaffian p)) =
      (projAwayEquivPoly PfaffianField 5 j)
        (coefficientAwayMap j ((projAwayEquivPoly GenericField 5 j).symm p))
    simpa only [AlgEquiv.apply_symm_apply] using he.symm

instance coordinateChart_isOpenImmersion (K : Type) [Field K] (j : Fin 6) :
    IsOpenImmersion ((coordinateChartCover K).f j) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι (ProjGrad K 5) (MvPolynomial.X j)
    (mem_ProjGrad_X K 5 j) Nat.zero_lt_one))

private theorem coordinateChart_structure (K : Type) [Field K] (j : Fin 6) :
    (coordinateChartCover K).f j ≫ sProjSpace K 5 =
      Spec.map (CommRingCat.ofHom (algebraMap K
        (ProjSecAway (projZeroEquiv K 5) (MvPolynomial.X j)))) := by
  change Proj.awayι (ProjGrad K 5) (MvPolynomial.X j) (mem_ProjGrad_X K 5 j)
    Nat.zero_lt_one ≫ (Proj.toSpecZero (ProjGrad K 5) ≫
      Spec.map (CommRingCat.ofHom (projZeroEquiv K 5).toRingHom)) = _
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

private theorem coefficientChart_isPullback (j : Fin 6) :
    IsPullback (Spec.map (CommRingCat.ofHom (coefficientAwayMap j)))
      ((coordinateChartCover PfaffianField).f j)
      ((coordinateChartCover GenericField).f j) fieldToGeneric := by
  refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
  · exact awayι_comp_map_of_eq coefficientGraded coefficientGraded_irrelevant
      Nat.zero_lt_one (mem_ProjGrad_X GenericField 5 j) (mem_ProjGrad_X PfaffianField 5 j)
      (show coefficientGraded (MvPolynomial.X j) = MvPolynomial.X j from MvPolynomial.map_X _ _)
  · simpa only [coordinateChartCover, Proj.opensRange_awayι, projOpen] using
      fieldToGeneric_preimage_projOpen j

/-- Projective space over the coefficient field satisfies the actual
fiber-product universal property over the generic field. -/
theorem fieldToGeneric_isPullback :
    IsPullback fieldToGeneric (sProjSpace PfaffianField 5) (sProjSpace GenericField 5) sP := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (coordinateChartCover GenericField)
  dsimp only [coordinateChartCover]
  intro j
  have hlocal := (isPullback_SpecMap_of_isPushout _ _ _ _
    (coefficientAwayMap_isPushout j)).flip
  let hc := (coefficientChart_isPullback j).flip
  refine hlocal.of_iso hc.isoPullback
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans hc.isoPullback_hom_snd.symm
  · exact (Category.comp_id _).trans ((coordinateChart_structure PfaffianField j).symm.trans
      ((congrArg (fun f ↦ f ≫ sProjSpace PfaffianField 5) hc.isoPullback_hom_fst.symm).trans
        (Category.assoc _ _ _)))
  · exact (Category.comp_id _).trans ((coordinateChart_structure GenericField j).symm.trans
      (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The actual ambient fiber product is projective space over the Pfaffian
coefficient field. Both sides retain their structure over the generic field. -/
def ambientP5LIsoProj : ambientP5L ≅ ProjSpace PfaffianField 5 :=
  fieldToGeneric_isPullback.flip.isoPullback.symm

/-- The inverse comparison preserves the coefficient projection. -/
theorem ambientP5LIsoProj_inv_projectivePrP :
    ambientP5LIsoProj.inv ≫ projectivePrP = sProjSpace PfaffianField 5 :=
  fieldToGeneric_isPullback.flip.isoPullback_hom_fst

/-- The inverse comparison preserves the projective projection. -/
theorem ambientP5LIsoProj_inv_projectivePr5 :
    ambientP5LIsoProj.inv ≫ projectivePr5 = fieldToGeneric :=
  fieldToGeneric_isPullback.flip.isoPullback_hom_snd

private theorem ambientP5LIsoProj_inv_eq : ambientP5LIsoProj.inv = fieldToAmbient := by
  apply pullback.hom_ext
  · exact ambientP5LIsoProj_inv_projectivePrP.trans fieldToAmbient_projectivePrP.symm
  · exact ambientP5LIsoProj_inv_projectivePr5.trans fieldToAmbient_projectivePr5.symm

/-- The comparison is an isomorphism over `Spec GenericField`. -/
theorem ambientP5LIsoProj_comp_structure :
    ambientP5LIsoProj.hom ≫ (sProjSpace PfaffianField 5 ≫ sP) = sAmbientP5L := by
  have hi : ambientP5LIsoProj.inv ≫ sAmbientP5L = sProjSpace PfaffianField 5 ≫ sP := by
    unfold sAmbientP5L
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun f ↦ f ≫ sP) ambientP5LIsoProj_inv_projectivePrP)
  rw [← hi, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The standard-coordinate opens are transported in exactly the same order. -/
theorem ambientP5LIsoProj_preimage_projOpen (j : Fin 6) :
    ambientP5LIsoProj.hom ⁻¹ᵁ projOpen PfaffianField 5 j = projectiveProductCover.open_ j := by
  have h := fieldToAmbient_preimage_productChart j
  rw [← ambientP5LIsoProj_inv_eq] at h
  have he := congrArg (fun U ↦ ambientP5LIsoProj.hom ⁻¹ᵁ U) h
  simpa only [← Scheme.Hom.comp_preimage, Iso.hom_inv_id, Scheme.Hom.id_preimage] using he.symm

/-- The mixed six-open cover on the actual product, transported along the
base-change isomorphism. -/
def productStageCover (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (r : Fin 5) :
    FinAffineCover ambientP5L where
  m := 6
  open_ i := ambientP5LIsoProj.hom ⁻¹ᵁ (fieldStageCover G hG r).open_ i
  isAffine i := ((fieldStageCover G hG r).isAffine i).preimage ambientP5LIsoProj.hom
  covers := ambientP5LIsoProj.hom.iSup_preimage_eq_top (fieldStageCover G hG r).covers

/-- Explicit formula for all six transported stage opens. -/
theorem productStageCover_open (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) (i : Fin 6) :
    (productStageCover G hG r).open_ i =
      ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen (stageGenerators G r i) := rfl

/-- Every transported stage open is affine. -/
theorem productStageCover_isAffine (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) (i : Fin 6) : IsAffineOpen ((productStageCover G hG r).open_ i) :=
  (productStageCover G hG r).isAffine i

/-- All five stages keep `D(x)` as their first open. -/
theorem productStageCover_open_zero (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) : (productStageCover G hG r).open_ (0 : Fin 6) = projectiveProductCover.open_ (0 : Fin 6) :=
  ambientP5LIsoProj_preimage_projOpen 0

/-- All five stages keep `D(z)` as their second open. -/
theorem productStageCover_open_one (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (r : Fin 5) : (productStageCover G hG r).open_ (1 : Fin 6) = projectiveProductCover.open_ (1 : Fin 6) :=
  ambientP5LIsoProj_preimage_projOpen 1

/-- Stage four is the frozen ordered standard product cover, including its
exact six opens. -/
theorem productStageCover_four (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) :
    productStageCover G hG 4 = projectiveProductCover := by
  unfold productStageCover projectiveProductCover
  congr 1
  funext i
  exact (congrArg (fun F ↦ ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen F)
    (congrFun (stageGenerators_four G) i)).trans (ambientP5LIsoProj_preimage_projOpen i)

/-- The endpoint equality holds individually at every original coordinate index. -/
theorem productStageCover_four_open (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (i : Fin 6) : (productStageCover G hG 4).open_ i = projectiveProductCover.open_ i :=
  (congrArg (fun F ↦ ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen F)
    (congrFun (stageGenerators_four G) i)).trans (ambientP5LIsoProj_preimage_projOpen i)

/-- Every six-fold intersection using all stage indices retains `D(x)`,
regardless of the order of those indices. -/
theorem productStageIntersection_le_zero_of_surjective (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5) (α : Fin 6 → Fin 6) (hα : Function.Surjective α) :
    (productStageCover G hG r).inter α ≤ projectiveProductCover.open_ (0 : Fin 6) := by
  obtain ⟨i, hi⟩ := hα 0
  exact (opensInter_le (productStageCover G hG r).open_ α i).trans
    ((congrArg (productStageCover G hG r).open_ hi).trans
      (productStageCover_open_zero G hG r)).le

/-- In particular, every nondegenerate ordered six-fold stage intersection
is contained in the fixed first coordinate chart. -/
theorem productStageIntersection_le_zero_of_injective (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5) (α : Fin 6 → Fin 6) (hα : Function.Injective α) :
    (productStageCover G hG r).inter α ≤ projectiveProductCover.open_ (0 : Fin 6) :=
  productStageIntersection_le_zero_of_surjective G hG r α
    (Finite.surjective_of_injective hα)

/-- The ordered full stage intersection lies in `D(x)`. -/
theorem productStageIntersection_le_zero (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5) :
    (productStageCover G hG r).inter (id : Fin 6 → Fin 6) ≤
      projectiveProductCover.open_ (0 : Fin 6) :=
  (opensInter_le (productStageCover G hG r).open_ id (0 : Fin 6)).trans
    (productStageCover_open_zero G hG r).le

/-- The same intersection also lies in `D(z)`. -/
theorem productStageIntersection_le_one (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5) :
    (productStageCover G hG r).inter (id : Fin 6 → Fin 6) ≤
      projectiveProductCover.open_ (1 : Fin 6) :=
  (opensInter_le (productStageCover G hG r).open_ id (1 : Fin 6)).trans
    (productStageCover_open_one G hG r).le

/-- Seven-forms on every ordered full stage intersection are closed. -/
theorem productStageIntersection_seven_closed (G : Fin 4 → S₆ PfaffianField)
    (hG : MonicData G) (r : Fin 5)
    (η : deRhamSec sAmbientP5L ((productStageCover G hG r).inter (id : Fin 6 → Fin 6)) 7) :
    deRhamDiff GenericField _ 7 η = 0 :=
  productChart_seven_closed ((productStageCover G hG r).inter_isAffine id)
    0 (productStageIntersection_le_zero G hG r) η

open QcrGysinBTMonicProjectiveTraceClose

/-- At the `k`th swap append the coordinate chart replacing the old monic chart. -/
def productSevenOpens (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    Fin 7 → ambientP5L.Opens :=
  Fin.lastCases (ambientP5LIsoProj.hom ⁻¹ᵁ projOpen PfaffianField 5 (Fin.natAdd 2 k))
    (productStageCover G hG k.castSucc).open_

/-- The old six ordered opens are precisely the face omitting the appended chart. -/
theorem productSevenOpens_old (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    productSevenOpens G hG k ∘ bridgeFace (6 : Fin 7) =
      (productStageCover G hG k.castSucc).open_ := by
  funext i
  fin_cases i <;> rfl

/-- Replacing the selected old chart by the appended one gives the next stage
in its exact original order. -/
theorem productSevenOpens_new (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    productSevenOpens G hG k ∘ bridgeReplacementIndex k =
      (productStageCover G hG k.succ).open_ := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

/-- Each of the seven bridge opens is affine. -/
theorem productSevenOpens_isAffine (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (j : Fin 7) : IsAffineOpen (productSevenOpens G hG k j) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · exact (isAffineOpen_projOpen PfaffianField 5 (Fin.natAdd 2 k)).preimage ambientP5LIsoProj.hom
  · fin_cases i <;> exact (productStageCover G hG k.castSucc).isAffine _

/-- The old stage subfamily already covers the actual product. -/
theorem productSevenOpens_covers (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    ⨆ j, productSevenOpens G hG k j = ⊤ := by
  apply top_le_iff.mp
  rw [← (productStageCover G hG k.castSucc).covers]
  exact iSup_le fun i ↦ le_iSup_of_le (bridgeFace (6 : Fin 7) i)
    (congrFun (productSevenOpens_old G hG k) i).symm.le

/-- The actual seven-open affine bridge cover. -/
def productSevenCover (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    FinAffineCover ambientP5L :=
  sevenCover (productSevenOpens G hG k) (productSevenOpens_isAffine G hG k)
    (productSevenOpens_covers G hG k)

theorem productSevenOpens_zero (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    productSevenOpens G hG k (0 : Fin 7) = projectiveProductCover.open_ (0 : Fin 6) :=
  productStageCover_open_zero G hG k.castSucc

theorem productSevenOpens_one (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    productSevenOpens G hG k (1 : Fin 7) = projectiveProductCover.open_ (1 : Fin 6) :=
  productStageCover_open_one G hG k.castSucc

/-- The old face is itself a cover, as required by `sixFaceClasses_eq_of_bridge`. -/
theorem productSevenOpens_old_covers (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    ⨆ i, productSevenOpens G hG k (bridgeFace (6 : Fin 7) i) = ⊤ := by
  change iSup (productSevenOpens G hG k ∘ bridgeFace (6 : Fin 7)) = ⊤
  rw [productSevenOpens_old]
  exact (productStageCover G hG k.castSucc).covers

/-- The new order-preserving face is a cover; the frozen bridge permutation
restores its original six-generator order. -/
theorem productSevenOpens_new_covers (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G) (k : Fin 4) :
    ⨆ i, productSevenOpens G hG k (bridgeFace (bridgeSwapFace k) i) = ⊤ := by
  have he : (productSevenOpens G hG k ∘ bridgeFace (bridgeSwapFace k)) ∘
      bridgeReplacementPermutation k = (productStageCover G hG k.succ).open_ :=
    (congrArg (fun f ↦ productSevenOpens G hG k ∘ f)
      (bridgeReplacementPermutation_index k)).trans (productSevenOpens_new G hG k)
  calc
    _ = iSup ((productSevenOpens G hG k ∘ bridgeFace (bridgeSwapFace k)) ∘
        bridgeReplacementPermutation k) :=
      (Equiv.iSup_comp (g := productSevenOpens G hG k ∘ bridgeFace (bridgeSwapFace k))
        (bridgeReplacementPermutation k)).symm
    _ = ⊤ := (congrArg iSup he).trans (productStageCover G hG k.succ).covers

/-- Every six-open bridge face retains one of the two fixed coordinate charts. -/
theorem productSevenFace_le_chart (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (j : Fin 7) :
    opensInter (productSevenOpens G hG k) (bridgeFace j) ≤ projectiveProductCover.open_ (0 : Fin 6) ∨
    opensInter (productSevenOpens G hG k) (bridgeFace j) ≤ projectiveProductCover.open_ (1 : Fin 6) := by
  by_cases hj : j = 0
  · subst j
    exact Or.inr ((opensInter_le (productSevenOpens G hG k) (bridgeFace 0) (0 : Fin 6)).trans
      (productSevenOpens_one G hG k).le)
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
    exact Or.inl ((opensInter_le (productSevenOpens G hG k) (bridgeFace j) i).trans
      ((congrArg (productSevenOpens G hG k) hi).trans (productSevenOpens_zero G hG k)).le)

/-- All bridge face forms of degree seven are closed for dimensional reasons. -/
theorem productSevenFace_seven_closed (G : Fin 4 → S₆ PfaffianField) (hG : MonicData G)
    (k : Fin 4) (j : Fin 7)
    (η : deRhamSec sAmbientP5L (opensInter (productSevenOpens G hG k) (bridgeFace j)) 7) :
    deRhamDiff GenericField _ 7 η = 0 := by
  obtain h | h := productSevenFace_le_chart G hG k j
  · exact productChart_seven_closed ((productSevenCover G hG k).inter_isAffine (bridgeFace j)) 0 h η
  · exact productChart_seven_closed ((productSevenCover G hG k).inter_isAffine (bridgeFace j)) 1 h η

end QcrGysinBTMonicProjectiveTraceFinal

end

end
