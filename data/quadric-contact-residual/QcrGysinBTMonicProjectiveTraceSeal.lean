import Proposal.QcrGysinBTMonicProjectiveTraceClose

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

private def coefficientProductSectionsEquiv {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    PfaffianField ⊗[GenericField] Sec sP5 (stdCover.inter α) ≃ₐ[GenericField]
      Sec sAmbientP5L (projectiveProductCover.inter α) :=
  (Algebra.TensorProduct.congr coefficientSectionsEquiv.symm (AlgEquiv.refl)).trans
    ((affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine α)).trans
      (secEquivOfEq sAmbientP5L (productIntersection_eq α).symm))

private def productTensorMap {q : ℕ} (α : Fin (q + 1) → Fin 6) (n : ℕ) :=
  deRhamTensorMapFun GenericField
    ((coefficientProductSectionsEquiv α).toAlgHom.comp Algebra.TensorProduct.includeLeft)
    ((coefficientProductSectionsEquiv α).toAlgHom.comp Algebra.TensorProduct.includeRight) n

private theorem productTensorMap_bijective {q : ℕ} (α : Fin (q + 1) → Fin 6) (n : ℕ) :
    Function.Bijective (productTensorMap α n) := by
  apply deRhamTensorMap_bijective
  convert (show Function.Bijective (coefficientProductSectionsEquiv α).toAlgHom from
    (coefficientProductSectionsEquiv α).bijective) using 1
  congr 1
  apply Algebra.TensorProduct.ext <;> ext x <;> simp

private theorem localizationForms_eq_zero
    {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {f : A →ₐ[K] B} {t : A} (hf : QcrHypersurfaceResidue.IsAlgLocAway f t)
    (p : ℕ) [Subsingleton (deRhamModule K A p)] (ω : deRhamModule K B p) : ω = 0 := by
  obtain ⟨n, η, hη⟩ := hf.deRham_surj p ω
  exact ((hf.map_unit.pow n).smul_eq_zero).mp
    (hη.trans ((congrArg (deRhamMap f p) (Subsingleton.elim η 0)).trans (map_zero _)))

private theorem projectiveForms_eq_zero {q : ℕ} (α : Fin (q + 1) → Fin 6)
    (p : ℕ) (hp : 5 < p) (ω : deRhamSec sP5 (stdCover.inter α) p) : ω = 0 := by
  have : Subsingleton (deRhamModule GenericField (MvPolynomial (Fin 5) GenericField) p) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt
      (KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5))
      (KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5)).span_eq p
      (by simpa only [Nat.card_fin] using hp)
  exact localizationForms_eq_zero (chartToIntersection_isAlgLocAway α) p ω

private theorem tensor_eq_zero_left
    {K M N : Type} [Field K] [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
    [Subsingleton M] (t : M ⊗[K] N) : t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
  | add a b ha hb => rw [ha, hb, add_zero]

private theorem tensor_eq_zero_right
    {K M N : Type} [Field K] [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
    [Subsingleton N] (t : M ⊗[K] N) : t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

theorem productForms_eq_zero {q : ℕ} (α : Fin (q + 1) → Fin 6)
    (p : ℕ) (hp : 7 < p)
    (ω : deRhamSec sAmbientP5L (projectiveProductCover.inter α) p) : ω = 0 := by
  obtain ⟨z, rfl⟩ := (productTensorMap_bijective α p).2 ω
  change (∑ a : Fin (p + 1), _) = 0
  apply Finset.sum_eq_zero
  intro a _
  have hz : z a.val (p - a.val) ⟨by omega⟩ = 0 := by
    by_cases ha : 2 < a.val
    · have := QcrPfaffianFamily.pfaffianDeRham_subsingleton a.val (by omega)
      exact tensor_eq_zero_left (K := GenericField)
        (M := deRhamModule GenericField PfaffianField a.val) _
    · have : Subsingleton (deRhamSec sP5 (stdCover.inter α) (p - a.val)) :=
        ⟨fun x y ↦ (projectiveForms_eq_zero α _ (by omega) x).trans
          (projectiveForms_eq_zero α _ (by omega) y).symm⟩
      exact tensor_eq_zero_right (K := GenericField)
        (N := deRhamSec sP5 (stdCover.inter α) (p - a.val)) _
  rw [hz]
  exact map_zero _

/-- The absolute eighth exterior power vanishes on every standard
product-chart intersection. -/
theorem productIntersection_eight_subsingleton {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    Subsingleton (deRhamSec sAmbientP5L (projectiveProductCover.inter α) 8) :=
  ⟨fun x y ↦ (productForms_eq_zero α 8 (by decide) x).trans
    (productForms_eq_zero α 8 (by decide) y).symm⟩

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
