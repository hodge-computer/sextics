import HodgeComputer.Constructions.FermatCover.CoverCoordinates
import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace

/-!
The explicit sixth-root deck automorphism of the common cover fixing the
physical function field, together with normalized-trace vanishing of `T⁻⁴`,
`T⁻²`, and `T²`.

Adapted from `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT
assistance), `benediamond`'s additional trace characters (with OpenAI Codex
assistance), and `DiamondJM`'s paired-coupling specialization (with Claude Code
assistance).
-/

noncomputable section

namespace FermatCover

open Polynomial ResidueCalculus

section RingDeck

variable {K : Type*} [Field K] [CharZero K]

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero

/-- Scaling of the Fermat coordinate ring extended to its fraction field. -/
def genericBaseScaleEquiv (z : K) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    FermatCoefficientField K ≃+* FermatCoefficientField K :=
  IsFractionRing.ringEquivOfRingEquiv (fermatBaseScaleEquiv z hz hz0)

omit [CharZero K] in
@[simp] theorem genericBaseScaleEquiv_coefficient
    (z : K) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) (r : K) :
    genericBaseScaleEquiv z hz hz0
      (algebraMap K (FermatCoefficientField K) r) =
      algebraMap K (FermatCoefficientField K) r := by
  rw [IsScalarTower.algebraMap_apply K (FermatBaseRing K) (FermatCoefficientField K)]
  dsimp [genericBaseScaleEquiv]
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap (FermatBaseRing K) (FermatCoefficientField K)
    (fermatBaseScale z hz (algebraMap K (FermatBaseRing K) r)) = _
  rw [fermatBaseScale_coefficient]

omit [CharZero K] in
@[simp] theorem genericBaseScaleEquiv_alpha
    (z : K) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    genericBaseScaleEquiv z hz hz0 (genericBaseAlpha K) =
      algebraMap K (FermatCoefficientField K) z * genericBaseAlpha K := by
  dsimp [genericBaseScaleEquiv, genericBaseAlpha]
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap (FermatBaseRing K) (FermatCoefficientField K)
    (fermatBaseScale z hz baseAlpha) = _
  rw [fermatBaseScale_alpha, map_mul,
    ← IsScalarTower.algebraMap_apply K (FermatBaseRing K) (FermatCoefficientField K)]

omit [CharZero K] in
@[simp] theorem genericBaseScaleEquiv_beta
    (z : K) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    genericBaseScaleEquiv z hz hz0 (genericBaseBeta K) =
      algebraMap K (FermatCoefficientField K) z * genericBaseBeta K := by
  dsimp [genericBaseScaleEquiv, genericBaseBeta]
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap (FermatBaseRing K) (FermatCoefficientField K)
    (fermatBaseScale z hz baseBeta) = _
  rw [fermatBaseScale_beta, map_mul,
    ← IsScalarTower.algebraMap_apply K (FermatBaseRing K) (FermatCoefficientField K)]

/-- Inverse base scaling followed by forward `T` scaling. -/
def commonDeckCoefficientEquiv (z : K) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    MvPolynomial (Fin 4) (FermatCoefficientField K) ≃+*
      MvPolynomial (Fin 4) (FermatCoefficientField K) :=
  (MvPolynomial.mapEquiv (Fin 4)
    (genericBaseScaleEquiv z⁻¹ (by rw [inv_pow, hz, inv_one]) (inv_ne_zero hz0))).trans
      (scaleLastVariableEquiv (algebraMap K (FermatCoefficientField K) z)
        ((map_ne_zero (algebraMap K (FermatCoefficientField K))).2 hz0))

@[simp] theorem commonDeckCoefficientEquiv_C
    (z : K) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) (r : FermatCoefficientField K) :
    commonDeckCoefficientEquiv z hz hz0 (MvPolynomial.C r) =
      MvPolynomial.C
        (genericBaseScaleEquiv z⁻¹ (by rw [inv_pow, hz, inv_one]) (inv_ne_zero hz0) r) := by
  simp [commonDeckCoefficientEquiv, RingEquiv.trans_apply,
    MvPolynomial.mapEquiv_apply]

@[simp] theorem commonDeckCoefficientEquiv_X
    (z : K) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) (i : Fin 4) :
    commonDeckCoefficientEquiv z hz hz0 (MvPolynomial.X i) =
      ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
        MvPolynomial.C (algebraMap K (FermatCoefficientField K) z) * MvPolynomial.X 3] i := by
  simp [commonDeckCoefficientEquiv, RingEquiv.trans_apply,
    MvPolynomial.mapEquiv_apply]

/-- The common-cover polynomial is invariant under the deck scaling for both couplings. -/
theorem commonDeck_polynomial (c : Coupling) (z : K) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    (commonCoverPolynomial (genericBaseAlpha K) (genericSecond K c)).map
      (commonDeckCoefficientEquiv z hz hz0) =
      commonCoverPolynomial (genericBaseAlpha K) (genericSecond K c) := by
  let cz := algebraMap K (FermatCoefficientField K) z
  let e := genericBaseScaleEquiv z⁻¹
    (show (z⁻¹) ^ 6 = 1 by rw [inv_pow, hz, inv_one]) (inv_ne_zero hz0)
  have hc : cz ^ 6 = 1 := by dsimp [cz]; rw [← map_pow, hz, map_one]
  have ha : cz * e (genericBaseAlpha K) = genericBaseAlpha K := by
    dsimp [cz, e]
    rw [genericBaseScaleEquiv_alpha, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hz0, map_one, one_mul]
  have hb : cz * e (genericBaseBeta K) = genericBaseBeta K := by
    dsimp [cz, e]
    rw [genericBaseScaleEquiv_beta, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hz0, map_one, one_mul]
  let C2 : FermatCoefficientField K →+*
      Polynomial (MvPolynomial (Fin 4) (FermatCoefficientField K)) :=
    Polynomial.C.comp MvPolynomial.C
  have hca := congrArg C2 ha
  have hcb := congrArg C2 hb
  have hcc := congrArg C2 hc
  simp only [map_mul, map_pow, map_one] at hca hcb hcc
  dsimp only [C2, cz, e] at hca hcb hcc
  simp only [RingHom.comp_apply] at hca hcb hcc
  cases c <;>
    (simp only [genericSecond_split, genericSecond_paired,
       commonCoverPolynomial, Polynomial.map_add, Polynomial.map_pow,
       Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
       map_add, map_mul, map_pow, RingEquiv.coe_toRingHom, commonDeckCoefficientEquiv_C,
       commonDeckCoefficientEquiv_X, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons];
     change _ = _)
  · linear_combination
      (C (MvPolynomial.X 0) * C (MvPolynomial.X 2) * C (MvPolynomial.X 3) * X ^ 3) * hca +
      (C (MvPolynomial.X 0) ^ 3 * C (MvPolynomial.X 1) * C (MvPolynomial.X 2) *
        C (MvPolynomial.X 3)) * hcb + C (MvPolynomial.X 3) ^ 6 * hcc
  · linear_combination
      (C (MvPolynomial.X 0) * C (MvPolynomial.X 2) * C (MvPolynomial.X 3) * X ^ 3) * hca +
      (C (MvPolynomial.X 0) ^ 3 * C (MvPolynomial.X 1) * C (MvPolynomial.X 2) *
        C (MvPolynomial.X 3)) * hca + C (MvPolynomial.X 3) ^ 6 * hcc

def commonDeckRingEquiv (c : Coupling) (z : K) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    GenericCommonCoverRing K c ≃+* GenericCommonCoverRing K c :=
  AdjoinRoot.mapRingEquiv (commonDeckCoefficientEquiv z hz hz0)
    (commonCoverPolynomial (genericBaseAlpha K) (genericSecond K c))
    (commonCoverPolynomial (genericBaseAlpha K) (genericSecond K c))
    (by rw [commonDeck_polynomial])

@[simp] theorem commonDeckRingEquiv_root
    (c : Coupling) (z : K) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    commonDeckRingEquiv c z hz hz0
      (AdjoinRoot.root (commonCoverPolynomial (genericBaseAlpha K) (genericSecond K c))) =
      AdjoinRoot.root (commonCoverPolynomial (genericBaseAlpha K) (genericSecond K c)) := by
  simp [commonDeckRingEquiv]

@[simp] theorem commonDeckRingEquiv_of
    (c : Coupling) (z : K) (hz : z ^ 6 = 1) (hz0 : z ≠ 0)
    (p : MvPolynomial (Fin 4) (FermatCoefficientField K)) :
    commonDeckRingEquiv c z hz hz0 (AdjoinRoot.of _ p) =
      AdjoinRoot.of _ (commonDeckCoefficientEquiv z hz hz0 p) := by
  simp [commonDeckRingEquiv]

end RingDeck

section FieldDeck

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero
attribute [local instance] physicalCoordinateRing_isDomain genericCommonCoverRing_isDomain
attribute [local instance] commonCoverFunctionField_finite

local instance coverDeckField_physicalCharZero (c : Coupling) :
    CharZero (PhysicalFunctionField c) :=
  charZero_of_injective_ringHom (f := algebraMap ℂ (PhysicalFunctionField c))
    (algebraMap ℂ (PhysicalFunctionField c)).injective

local instance coverDeckField_commonCharZero (c : Coupling) :
    CharZero (CommonCoverFunctionField c) :=
  charZero_of_injective_ringHom (f := algebraMap ℂ (CommonCoverFunctionField c))
    (algebraMap ℂ (CommonCoverFunctionField c)).injective

def commonDeckFieldEquiv (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    CommonCoverFunctionField c ≃+* CommonCoverFunctionField c :=
  IsFractionRing.ringEquivOfRingEquiv (commonDeckRingEquiv c z hz hz0)

@[simp] theorem commonDeckFieldEquiv_coordinateRing
    (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) (r : GenericCommonCoverRing ℂ c) :
    commonDeckFieldEquiv c z hz hz0
      (algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c) r) =
      algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
        (commonDeckRingEquiv c z hz hz0 r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

@[simp] theorem commonDeckFieldEquiv_base
    (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) (r : FermatCoefficientField ℂ) :
    commonDeckFieldEquiv c z hz hz0
      (algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c) r) =
      algebraMap (FermatCoefficientField ℂ) (CommonCoverFunctionField c)
        (genericBaseScaleEquiv z⁻¹ (by rw [inv_pow, hz, inv_one]) (inv_ne_zero hz0) r) := by
  rw [IsScalarTower.algebraMap_apply (FermatCoefficientField ℂ)
    (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c),
    commonDeckFieldEquiv_coordinateRing]
  change algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
    (commonDeckRingEquiv c z hz hz0 (AdjoinRoot.of _ (MvPolynomial.C r))) = _
  rw [commonDeckRingEquiv_of, commonDeckCoefficientEquiv_C]
  rfl

@[simp] theorem commonDeckFieldEquiv_complex
    (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) (w : ℂ) :
    commonDeckFieldEquiv c z hz hz0 (algebraMap ℂ (CommonCoverFunctionField c) w) =
      algebraMap ℂ (CommonCoverFunctionField c) w := by
  rw [IsScalarTower.algebraMap_apply ℂ (FermatCoefficientField ℂ)
    (CommonCoverFunctionField c), commonDeckFieldEquiv_base,
    genericBaseScaleEquiv_coefficient]

@[simp] theorem commonDeckFieldEquiv_alpha
    (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    commonDeckFieldEquiv c z hz hz0 (coverAlpha c) =
      algebraMap ℂ (CommonCoverFunctionField c) z⁻¹ * coverAlpha c := by
  rw [coverAlpha, commonDeckFieldEquiv_base, genericBaseScaleEquiv_alpha, map_mul,
    ← IsScalarTower.algebraMap_apply]

@[simp] theorem commonDeckFieldEquiv_beta
    (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    commonDeckFieldEquiv c z hz hz0 (coverBeta c) =
      algebraMap ℂ (CommonCoverFunctionField c) z⁻¹ * coverBeta c := by
  rw [coverBeta, commonDeckFieldEquiv_base, genericBaseScaleEquiv_beta, map_mul,
    ← IsScalarTower.algebraMap_apply]

@[simp] theorem commonDeckFieldEquiv_x0
    (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    commonDeckFieldEquiv c z hz hz0 (coverX0 c) = coverX0 c := by
  simp [coverX0]

@[simp] theorem commonDeckFieldEquiv_parameter
    (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) (i : Fin 4) :
    commonDeckFieldEquiv c z hz hz0 (coverCoefficient c i) =
      ![coverX1 c, coverX2 c, coverY c,
        algebraMap ℂ (CommonCoverFunctionField c) z * coverT c] i := by
  simp only [coverCoefficient, commonDeckFieldEquiv_coordinateRing,
    commonDeckRingEquiv_of, commonDeckCoefficientEquiv_X]
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
      (AdjoinRoot.of _
        (MvPolynomial.C (algebraMap ℂ (FermatCoefficientField ℂ) z) * MvPolynomial.X 3)) =
          algebraMap ℂ (CommonCoverFunctionField c) z * coverT c
    rw [map_mul, map_mul, cover_of_C,
      ← IsScalarTower.algebraMap_apply ℂ (FermatCoefficientField ℂ) (CommonCoverFunctionField c)]
    rfl

@[simp] theorem commonDeckFieldEquiv_T
    (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    commonDeckFieldEquiv c z hz hz0 (coverT c) =
      algebraMap ℂ (CommonCoverFunctionField c) z * coverT c := by
  simpa only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using
    commonDeckFieldEquiv_parameter c z hz hz0 3

private theorem scaled_product_fixed
    {K L : Type*} [Field K] [Field L] (e : L ≃+* L) (f : K →+* L)
    (z : K) (hz : z ≠ 0) (a t : L)
    (ha : e a = f z⁻¹ * a) (ht : e t = f z * t) : e (a * t) = a * t := by
  rw [map_mul, ha, ht]
  have hz' : f z⁻¹ * f z = 1 := by rw [← map_mul, inv_mul_cancel₀ hz, map_one]
  calc
    (f z⁻¹ * a) * (f z * t) = (f z⁻¹ * f z) * (a * t) := by ring
    _ = a * t := by rw [hz', one_mul]

@[simp] theorem commonDeckFieldEquiv_Y0
    (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    commonDeckFieldEquiv c z hz hz0 (coverAlpha c * coverT c) = coverAlpha c * coverT c :=
  scaled_product_fixed (commonDeckFieldEquiv c z hz hz0)
    (algebraMap ℂ (CommonCoverFunctionField c)) z hz0 (coverAlpha c) (coverT c)
    (commonDeckFieldEquiv_alpha c z hz hz0) (commonDeckFieldEquiv_T c z hz hz0)

@[simp] theorem commonDeckFieldEquiv_Y2
    (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    commonDeckFieldEquiv c z hz hz0 (coverBeta c * coverT c) = coverBeta c * coverT c :=
  scaled_product_fixed (commonDeckFieldEquiv c z hz hz0)
    (algebraMap ℂ (CommonCoverFunctionField c)) z hz0 (coverBeta c) (coverT c)
    (commonDeckFieldEquiv_beta c z hz hz0) (commonDeckFieldEquiv_T c z hz hz0)

private theorem physicalCoordinateFieldMap_parameter (c : Coupling) (i : Fin 5) :
    physicalCoordinateFieldMap c (physicalParameter c i) =
      ![coverX1 c, coverX2 c, coverAlpha c * coverT c, coverY c, coverBeta c * coverT c] i := by
  rw [← physicalCoverFieldMap_parameter, physicalCoverFieldMap_coordinateRing]
  rfl

private theorem physicalCoordinateFieldMap_root (c : Coupling) :
    physicalCoordinateFieldMap c (physicalRoot c) = coverX0 c := by
  rw [← physicalCoverFieldMap_root, physicalCoverFieldMap_coordinateRing]
  rfl

private theorem physicalCoordinateFieldMap_coefficient (c : Coupling) (w : ℂ) :
    physicalCoordinateFieldMap c (AdjoinRoot.of _ (MvPolynomial.C w)) =
      algebraMap ℂ (CommonCoverFunctionField c) w := by
  change algebraMap (GenericCommonCoverRing ℂ c) (CommonCoverFunctionField c)
    (physicalGenericCoverMap ℂ c (algebraMap ℂ (PhysicalCoordinateRing c) w)) = _
  rw [physicalGenericCoverMap_coefficient, ← IsScalarTower.algebraMap_apply]

theorem commonDeckFieldEquiv_fixes_coordinateRing
    (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) (r : PhysicalCoordinateRing c) :
    commonDeckFieldEquiv c z hz hz0 (physicalCoordinateFieldMap c r) =
      physicalCoordinateFieldMap c r := by
  have he : (commonDeckFieldEquiv c z hz hz0).toRingHom.comp (physicalCoordinateFieldMap c) =
      physicalCoordinateFieldMap c := by
    apply AdjoinRoot.ringHom_ext
    · apply MvPolynomial.ringHom_ext
      · intro w
        change commonDeckFieldEquiv c z hz hz0
          (physicalCoordinateFieldMap c (AdjoinRoot.of _ (MvPolynomial.C w))) =
            physicalCoordinateFieldMap c (AdjoinRoot.of _ (MvPolynomial.C w))
        simp only [physicalCoordinateFieldMap_coefficient, commonDeckFieldEquiv_complex]
      · intro i
        change commonDeckFieldEquiv c z hz hz0
          (physicalCoordinateFieldMap c (physicalParameter c i)) =
            physicalCoordinateFieldMap c (physicalParameter c i)
        rw [physicalCoordinateFieldMap_parameter]
        fin_cases i <;> simp [commonDeckFieldEquiv_parameter]
    · change commonDeckFieldEquiv c z hz hz0 (physicalCoordinateFieldMap c (physicalRoot c)) =
        physicalCoordinateFieldMap c (physicalRoot c)
      rw [physicalCoordinateFieldMap_root]
      exact commonDeckFieldEquiv_x0 c z hz hz0
  exact RingHom.congr_fun he r

theorem commonDeckFieldEquiv_fixes_physical
    (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) (r : PhysicalFunctionField c) :
    commonDeckFieldEquiv c z hz hz0 (physicalCoverFieldMap c r) =
      physicalCoverFieldMap c r := by
  have he : (commonDeckFieldEquiv c z hz hz0).toRingHom.comp (physicalCoverFieldMap c) =
      physicalCoverFieldMap c := by
    apply IsFractionRing.ringHom_ext (A := PhysicalCoordinateRing c)
    intro x
    simp only [RingHom.comp_apply, physicalCoverFieldMap_coordinateRing]
    change commonDeckFieldEquiv c z hz hz0 (physicalCoordinateFieldMap c x) =
      physicalCoordinateFieldMap c x
    exact commonDeckFieldEquiv_fixes_coordinateRing c z hz hz0 x
  exact RingHom.congr_fun he r

/-- The deck map is linear over the physical residue function field. -/
def physicalDeckAlgHom (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    CommonCoverFunctionField c →ₐ[PhysicalFunctionField c] CommonCoverFunctionField c :=
  { (commonDeckFieldEquiv c z hz hz0).toRingHom with
    commutes' := commonDeckFieldEquiv_fixes_physical c z hz hz0 }

theorem physicalDeckAlgHom_T (c : Coupling) (z : ℂ) (hz : z ^ 6 = 1) (hz0 : z ≠ 0) :
    physicalDeckAlgHom c z hz hz0 (coverT c) =
      algebraMap (PhysicalFunctionField c) (CommonCoverFunctionField c)
        (algebraMap ℂ (PhysicalFunctionField c) z) * coverT c := by
  change commonDeckFieldEquiv c z hz hz0 (coverT c) = _
  rw [commonDeckFieldEquiv_T, ← IsScalarTower.algebraMap_apply]

theorem exists_nontrivial_sixth_root :
    ∃ z : ℂ, z ^ 6 = 1 ∧ z ≠ 0 ∧ z ^ 4 ≠ 1 ∧ z ^ 2 ≠ 1 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (show 0 < 2 by decide)
  let z := (s - 1) / 2
  have hq : z ^ 2 + z + 1 = 0 := by
    dsimp [z]
    linear_combination hs / 4
  have h3 : z ^ 3 = 1 := by linear_combination (z - 1) * hq
  have h0 : z ≠ 0 := by intro hz; simp [hz] at h3
  have h1 : z ≠ 1 := by intro hz; norm_num [hz] at hq
  refine ⟨z, ?_, h0, ?_, ?_⟩
  · rw [show 6 = 3 * 2 by decide, pow_mul, h3, one_pow]
  · intro h4
    apply h1
    calc
      z = z ^ 3 * z := by rw [h3, one_mul]
      _ = z ^ 4 := by ring
      _ = 1 := h4
  · intro h2
    have hz2 : z = -2 := by linear_combination hq - h2
    rw [hz2] at h3
    norm_num at h3

theorem commonCover_trace_inverse_fourth (c : Coupling) :
    Algebra.normalizedTrace (PhysicalFunctionField c) (CommonCoverFunctionField c)
      ((coverT c ^ 4)⁻¹) = 0 := by
  obtain ⟨z, hz, hz0, hz4, _⟩ := exists_nontrivial_sixth_root
  apply normalizedTrace_inv_fourth_zero (physicalDeckAlgHom c z hz hz0)
    (algebraMap ℂ (PhysicalFunctionField c) z) ?_ (coverT c) (physicalDeckAlgHom_T c z hz hz0)
  intro h
  apply hz4
  apply (algebraMap ℂ (PhysicalFunctionField c)).injective
  simpa only [map_pow, map_one] using h

theorem commonCover_trace_inverse_square (c : Coupling) :
    Algebra.normalizedTrace (PhysicalFunctionField c) (CommonCoverFunctionField c)
      ((coverT c ^ 2)⁻¹) = 0 := by
  obtain ⟨z, hz, hz0, _, hz2⟩ := exists_nontrivial_sixth_root
  apply normalizedTrace_inv_pow_zero (physicalDeckAlgHom c z hz hz0)
    (algebraMap ℂ (PhysicalFunctionField c) z) 2 ?_ (coverT c) (physicalDeckAlgHom_T c z hz hz0)
  intro h
  apply hz2
  apply (algebraMap ℂ (PhysicalFunctionField c)).injective
  simpa only [map_pow, map_one] using h

theorem commonCover_trace_square (c : Coupling) :
    Algebra.normalizedTrace (PhysicalFunctionField c) (CommonCoverFunctionField c)
      (coverT c ^ 2) = 0 := by
  obtain ⟨z, hz, hz0, _, hz2⟩ := exists_nontrivial_sixth_root
  apply normalizedTrace_pow_zero (physicalDeckAlgHom c z hz hz0)
    (algebraMap ℂ (PhysicalFunctionField c) z) 2 ?_ (coverT c) (physicalDeckAlgHom_T c z hz hz0)
  intro h
  apply hz2
  apply (algebraMap ℂ (PhysicalFunctionField c)).injective
  simpa only [map_pow, map_one] using h

end FieldDeck

end FermatCover
end
