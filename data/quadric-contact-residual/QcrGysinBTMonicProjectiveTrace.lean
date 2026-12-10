import Proposal.QcrGysinBTGenFracTransform
import Proposal.QcrGysinBTProductEvalClose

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

set_option autoImplicit false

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
