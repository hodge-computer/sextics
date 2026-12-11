import Proposal.QcrGysinBTNormalCup

/-!
# QcrGysinBTProductEval

Consolidated module combining: `QcrGysinBTProductEval`, `QcrGysinBTProductEvalClose`.
-/

set_option autoImplicit false

section

/-!
# Product-torus expansion and top cochains

The expansion uses the actual product section ring, the standard torus section
isomorphism, and the absolute differential pushout splitting. It retains the
ordered component with two coefficient differentials and five projective
differentials.

The private helpers establish the dimension bounds, determination of degree-12
alternating cochains by their top component, and surjectivity of the corresponding
top-form tensor map. The coefficient boundary comparison and the identification
with canonical Künneth evaluation remain to be proved. No arbitrary product
cocycle evaluation or coordinate-transport evaluation theorem is asserted here.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdData QcrGysinBTStdSeal
open QcrGysinBinding
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5 secEquivOfEq)
open QcrHypersurfaceBridge (sX hX)
open QcrPfaffianFamily (PfaffianField)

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

namespace QcrGysinBTProductEval

abbrev ProductExpansionType :=
  deRhamSec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) 7
    →ₗ[GenericField] LaurentCoefficients (deRhamModule GenericField PfaffianField 2)

theorem productIntersection_eq {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    projectiveProductCover.inter α = projectivePr5 ⁻¹ᵁ (stdCover.inter α) := by
  ext x
  simp [FinAffineCover.inter, opensInter, projectiveProductCover, stdCover, TopologicalSpace.Opens.coe_iInf]

def productSectionEquiv :
    Sec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) ≃ₐ[GenericField]
      PfaffianField ⊗[GenericField] LaurentRing :=
  (secEquivOfEq sAmbientP5L (productIntersection_eq id)).trans
    ((affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine stdFullIndex)).symm.trans
      (Algebra.TensorProduct.congr coefficientSectionsEquiv stdFullSectionEquiv))

def splitProductForms :
    DeRhamAlg GenericField (PfaffianField ⊗[GenericField] LaurentRing) ≃ₗ[GenericField]
      DeRhamAlg GenericField PfaffianField ⊗[GenericField] DeRhamAlg GenericField LaurentRing := by
  let := Algebra.TensorProduct.rightAlgebra (R := GenericField) (A := PfaffianField) (B := LaurentRing)
  exact (deRhamAlgPushoutEquiv GenericField PfaffianField LaurentRing
    (PfaffianField ⊗[GenericField] LaurentRing)).symm

/-- Expand the actual product-torus section and retain two coefficient and five
projective differentials, in that order. -/
def productExpansion : ProductExpansionType := by
  classical
  exact (TensorProduct.finsuppScalarRight GenericField GenericField
      (deRhamModule GenericField PfaffianField 2) LaurentExponent).toLinearMap.comp
    ((TensorProduct.map (LinearMap.id : deRhamModule GenericField PfaffianField 2 →ₗ[GenericField] _)
      ((AddMonoidAlgebra.coeffLinearEquiv GenericField).toLinearMap.comp
        (volumeCoefficient.restrictScalars GenericField))).comp
    ((TensorProduct.map ((deRhamModuleProj GenericField PfaffianField 2).restrictScalars GenericField)
      ((deRhamModuleProj GenericField LaurentRing 5).restrictScalars GenericField)).comp
    (splitProductForms.toLinearMap.comp
    ((deRhamAlgMap productSectionEquiv.toAlgHom).toLinearMap.comp
      ((⋀[_]^7 (KaehlerDifferential GenericField _)).subtype.restrictScalars GenericField)))))

theorem projChange_inv_comp_structure : projChange.inv ≫ sP5 = sP5 := by
  calc
    projChange.inv ≫ sP5 = projChange.inv ≫ (projChange.hom ≫ sP5) :=
      congrArg (projChange.inv ≫ ·) projChange_comp_sP5.symm
    _ = sP5 := projChange.inv_hom_id_assoc sP5

/-- The product morphism `id_P × projChange.inv`. -/
def productInverseChange : ambientP5L ⟶ ambientP5L :=
  CategoryTheory.Limits.pullback.lift projectivePrP (projectivePr5 ≫ projChange.inv)
    (by rw [Category.assoc, projChange_inv_comp_structure];
        exact CategoryTheory.Limits.pullback.condition)

theorem productInverseChange_comp_structure :
    productInverseChange ≫ sAmbientP5L = sAmbientP5L := by
  unfold sAmbientP5L
  exact CategoryTheory.Limits.pullback.lift_fst_assoc _ _ _ sP

def inverseProductHom : KProdHom projectiveProductData projectiveProductData where
  fX := 𝟙 P
  fY := projChange.inv
  fP := productInverseChange
  hX := Category.id_comp sP
  hY := projChange_inv_comp_structure
  hP := productInverseChange_comp_structure
  h₁ := by
    change productInverseChange ≫ projectivePrP = projectivePrP ≫ 𝟙 P
    rw [Category.comp_id]
    exact CategoryTheory.Limits.pullback.lift_fst _ _ _
  h₂ := CategoryTheory.Limits.pullback.lift_snd _ _ _

theorem inverseProductHom_left :
    H_dR_pullback (f := inverseProductHom.fX) inverseProductHom.hX hP hP 2 = LinearMap.id := H_dR_pullback_id sP hP 2

theorem inverseProductHom_right :
    H_dR_pullback (f := inverseProductHom.fY) inverseProductHom.hY hP5 hP5 10 =
      H_dR_pullback projChange_inv_comp_structure hP5 hP5 10 := rfl

theorem inverseProductHom_product :
    H_dR_pullback (f := inverseProductHom.fP) inverseProductHom.hP hAmbientP5L hAmbientP5L 12 =
      H_dR_pullback productInverseChange_comp_structure hAmbientP5L hAmbientP5L 12 := rfl

attribute [local irreducible] inverseProductHom

theorem pushforward_natural_right
    {K : Type} [Field K] {X Y T : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [T.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sT : T ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sT) (F : KProdHom D D)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hT : Nonempty (FinAffineCover T)) (p d : ℕ)
    (hleft : H_dR_pullback F.hX hX hX (Int.ofNat p) = LinearMap.id)
    (tr tr' : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (htr : ∀ y, tr' y = tr (H_dR_pullback F.hY hY hY (Int.ofNat d) y))
    (z : H_dR sT hT (Int.ofNat (p + d))) :
    kunnethPushforward D hX hY hT p d tr' z =
      kunnethPushforward D hX hY hT p d tr (H_dR_pullback F.hP hT hT _ z) := by
  obtain ⟨t, rfl⟩ := (H_dR_kunnethMap_bijective D hX hY hT (p + d)).2 z
  rw [H_dR_kunnethMap_natural_apply F hX hY hT hX hY hT, kunnethPushforward_kunnethMap,
    kunnethPushforward_kunnethMap, hleft]
  generalize t p d ⟨rfl⟩ = v
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp only [TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, htr]
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb

theorem pullback_comp_identity
    {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
    {s : X ⟶ Spec (CommRingCat.of K)} {f g : X ⟶ X}
    (hf : f ≫ s = s) (hg : g ≫ s = s) (hfg : f ≫ g = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (n : ℤ) :
    (H_dR_pullback hf hX hX n).comp (H_dR_pullback hg hX hX n) = LinearMap.id := by
  rw [← H_dR_pullback_comp]
  have hid (k : X ⟶ X) (hk : k = 𝟙 X) (hks : k ≫ s = s) :
      H_dR_pullback hks hX hX n = LinearMap.id := by
    subst k
    exact H_dR_pullback_id s hX n
  exact hid _ hfg _

theorem linearEquiv_inverse_apply
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (f : V →ₗ[K] V) (hf : e.toLinearMap.comp f = LinearMap.id) (z : V) :
    f z = e.symm z :=
  e.injective ((LinearMap.congr_fun hf z).trans (e.apply_symm_apply z).symm)

theorem changeTopEquiv_toLinearMap :
    projChangeTopEquiv.toLinearMap = H_dR_pullback projChange_comp_sP5 hP5 hP5 10 := rfl

attribute [local irreducible] projChangeTopEquiv

theorem inverseChangeTop_apply (z : H_dR sP5 hP5 10) :
    H_dR_pullback projChange_inv_comp_structure hP5 hP5 10 z = projChangeTopEquiv.symm z := by
  exact linearEquiv_inverse_apply (K := GenericField) (V := H_dR sP5 hP5 10)
    projChangeTopEquiv (H_dR_pullback projChange_inv_comp_structure hP5 hP5 10)
    ((congrArg (fun l ↦ l.comp (H_dR_pullback projChange_inv_comp_structure hP5 hP5 10))
      changeTopEquiv_toLinearMap).trans
      (pullback_comp_identity projChange_comp_sP5 projChange_inv_comp_structure
        projChange.hom_inv_id hP5 10)) z

def coefficientProductSectionsEquiv {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    PfaffianField ⊗[GenericField] Sec sP5 (stdCover.inter α) ≃ₐ[GenericField]
      Sec sAmbientP5L (projectiveProductCover.inter α) :=
  (Algebra.TensorProduct.congr coefficientSectionsEquiv.symm (AlgEquiv.refl)).trans
    ((affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine α)).trans
      (secEquivOfEq sAmbientP5L (productIntersection_eq α).symm))

def productTensorMap {q : ℕ} (α : Fin (q + 1) → Fin 6) (n : ℕ) :=
  deRhamTensorMapFun GenericField
    ((coefficientProductSectionsEquiv α).toAlgHom.comp Algebra.TensorProduct.includeLeft)
    ((coefficientProductSectionsEquiv α).toAlgHom.comp Algebra.TensorProduct.includeRight) n

theorem productTensorMap_bijective {q : ℕ} (α : Fin (q + 1) → Fin 6) (n : ℕ) :
    Function.Bijective (productTensorMap α n) := by
  apply deRhamTensorMap_bijective
  convert (show Function.Bijective (coefficientProductSectionsEquiv α).toAlgHom from
    (coefficientProductSectionsEquiv α).bijective) using 1
  congr 1
  apply Algebra.TensorProduct.ext <;> ext x <;> simp

theorem localizationForms_eq_zero
    {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {f : A →ₐ[K] B} {t : A} (hf : QcrHypersurfaceResidue.IsAlgLocAway f t)
    (p : ℕ) [Subsingleton (deRhamModule K A p)] (ω : deRhamModule K B p) : ω = 0 := by
  obtain ⟨n, η, hη⟩ := hf.deRham_surj p ω
  exact ((hf.map_unit.pow n).smul_eq_zero).mp
    (hη.trans ((congrArg (deRhamMap f p) (Subsingleton.elim η 0)).trans (map_zero _)))

theorem projectiveForms_eq_zero {q : ℕ} (α : Fin (q + 1) → Fin 6)
    (p : ℕ) (hp : 5 < p) (ω : deRhamSec sP5 (stdCover.inter α) p) : ω = 0 := by
  have : Subsingleton (deRhamModule GenericField (MvPolynomial (Fin 5) GenericField) p) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt
      (KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5))
      (KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5)).span_eq p
      (by simpa only [Nat.card_fin] using hp)
  exact localizationForms_eq_zero (chartToIntersection_isAlgLocAway α) p ω

theorem tensor_eq_zero_left
    {K M N : Type} [Field K] [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
    [Subsingleton M] (t : M ⊗[K] N) : t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
  | add a b ha hb => rw [ha, hb, add_zero]

theorem tensor_eq_zero_right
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

theorem altTop_ext
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of K)) (V : Fin 6 → X.Opens) (p : ℕ)
    (c d : cechAltSubmodule s V p 5) (h : c.val id = d.val id) : c = d := by
  apply Subtype.ext
  funext α
  by_cases hα : Function.Injective α
  · let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective α ⟨hα, Finite.surjective_of_injective hα⟩
    exact (c.property.2 id σ).trans
      ((congrArg (fun t ↦ (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes s (le_of_eq (opensInter_comp_perm V id σ)) p t) h).trans
        (d.property.2 id σ).symm)
  · exact (c.property.1 α hα).trans (d.property.1 α hα).symm

theorem productTotal_ext
    (w z : (cechAltComplex sAmbientP5L projectiveProductCover).obj 12)
    (h : altComponent sAmbientP5L projectiveProductCover 7 5 id w =
      altComponent sAmbientP5L projectiveProductCover 7 5 id z) : w = z := by
  funext p q hpq
  have hsum : p + q = 12 := hpq.down
  by_cases hq : 6 ≤ q
  · exact (cechAltSubmodule_subsingleton_of_ge sAmbientP5L projectiveProductCover.open_ p q hq).elim _ _
  · by_cases hp : p = 7
    · subst p
      have hq5 : q = 5 := by omega
      subst q
      exact altTop_ext sAmbientP5L projectiveProductCover.open_ 7 _ _ h
    · apply Subtype.ext
      funext α
      exact (productForms_eq_zero α p (by omega) _).trans
        (productForms_eq_zero α p (by omega) _).symm

def totalSingleLinear {K : Type} [Field K] (B : KBicomplex K)
    {p q n : ℕ} (h : p + q = n) : B.obj p q →ₗ[K] B.totObj n where
  toFun := B.totSingle h
  map_add' x y := by
    funext a b hab
    by_cases ha : a = p
    · subst a
      by_cases hb : b = q
      · subst b; simp [KBicomplex.totSingle]
      · simp [KBicomplex.totSingle, hb]
    · simp [KBicomplex.totSingle, ha]
  map_smul' r x := by
    funext a b hab
    by_cases ha : a = p
    · subst a
      by_cases hb : b = q
      · subst b; simp [KBicomplex.totSingle]
      · simp [KBicomplex.totSingle, hb]
    · simp [KBicomplex.totSingle, ha]

def topTensorMap :
    deRhamModule GenericField PfaffianField 2 ⊗[GenericField]
      deRhamSec sP5 (stdCover.inter stdFullIndex) 5 →ₗ[GenericField]
        deRhamSec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) 7 :=
  (productTensorMap id 7).comp
    (totalSingleLinear (tensorBicomplex (deRhamComplex GenericField PfaffianField)
      (deRhamComplex GenericField (Sec sP5 (stdCover.inter stdFullIndex)))) rfl)

theorem topTensorMap_surjective : Function.Surjective topTensorMap := by
  intro ω
  obtain ⟨z, rfl⟩ := (productTensorMap_bijective id 7).2 ω
  refine ⟨z 2 5 ⟨rfl⟩, congrArg (productTensorMap id 7) ?_⟩
  funext a b hab
  have hsum : a + b = 7 := hab.down
  by_cases ha : a = 2
  · subst a
    have hb : b = 5 := by omega
    subst b
    exact (tensorBicomplex (deRhamComplex GenericField PfaffianField)
      (deRhamComplex GenericField (Sec sP5 (stdCover.inter stdFullIndex)))).totSingle_self
        (p₀ := 2) (q₀ := 5) (n := 7) rfl (z 2 5 ⟨rfl⟩)
  · have hz : z a b hab = 0 := by
      by_cases ha' : 2 < a
      · have := QcrPfaffianFamily.pfaffianDeRham_subsingleton a (by omega)
        exact tensor_eq_zero_left (K := GenericField)
          (M := deRhamModule GenericField PfaffianField a) _
      · have : Subsingleton (deRhamSec sP5 (stdCover.inter stdFullIndex) b) :=
          ⟨fun x y ↦ (projectiveForms_eq_zero stdFullIndex b (by omega) x).trans
            (projectiveForms_eq_zero stdFullIndex b (by omega) y).symm⟩
        exact tensor_eq_zero_right (K := GenericField)
          (N := deRhamSec sP5 (stdCover.inter stdFullIndex) b) _
    exact ((tensorBicomplex (deRhamComplex GenericField PfaffianField)
      (deRhamComplex GenericField (Sec sP5 (stdCover.inter stdFullIndex)))).totSingle_ne_p
      rfl (z 2 5 ⟨rfl⟩) hab ha).trans hz.symm

section TopCochains

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
variable (sX : X ⟶ Spec (CommRingCat.of K)) (p : ℕ) {m : ℕ} (V : Fin m → X.Opens)
variable (α₀ : Fin 6 → Fin m)
variable (ω : deRhamSec sX (opensInter V α₀) p)

def orderedTopLinear : deRhamSec sX (opensInter V α₀) p →ₗ[K] cechObj sX V p 5 where
  toFun ω α := if h : α = α₀ then h.symm ▸ ((Nat.factorial 6 : K) • ω) else 0
  map_add' x y := by
    funext α
    change (if h : α = α₀ then h.symm ▸ ((Nat.factorial 6 : K) • (x + y)) else 0) =
      (if h : α = α₀ then h.symm ▸ ((Nat.factorial 6 : K) • x) else 0) +
      (if h : α = α₀ then h.symm ▸ ((Nat.factorial 6 : K) • y) else 0)
    by_cases h : α = α₀
    · subst α; simp only [dite_true, smul_add]
    · simp only [dite_eq_right h, add_zero]
  map_smul' r x := by
    funext α
    change (if h : α = α₀ then h.symm ▸ ((Nat.factorial 6 : K) • (r • x)) else 0) =
      r • (if h : α = α₀ then h.symm ▸ ((Nat.factorial 6 : K) • x) else 0)
    by_cases h : α = α₀
    · subst α; simp only [dite_true]; exact smul_comm _ _ _
    · simp only [dite_eq_right h, smul_zero]

def orderedTopCochain : cechObj sX V p 5 := orderedTopLinear sX p V α₀ ω

def alternatingTopLinear :
    deRhamSec sX (opensInter V α₀) p →ₗ[K] cechAltSubmodule sX V p 5 :=
  ((cechAltProj sX V p 5).codRestrict (cechAltSubmodule sX V p 5)
    (cechAltProj_isAlt sX V p 5)).comp (orderedTopLinear sX p V α₀)

def alternatingTop : cechAltSubmodule sX V p 5 := alternatingTopLinear sX p V α₀ ω

omit [CharZero K] in
theorem orderedTopCochain_self :
    orderedTopCochain sX p V α₀ ω α₀ = (Nat.factorial 6 : K) • ω :=
  dite_eq_left rfl

theorem alternatingTop_eval (hinj : Function.Injective α₀) : (alternatingTop sX p V α₀ ω).val α₀ = ω := by
  change ((Nat.factorial 6 : K)⁻¹) •
    (∑ σ : Equiv.Perm (Fin 6), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α₀ σ).symm) p
        (orderedTopCochain sX p V α₀ ω (α₀ ∘ σ))) = ω
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 6))]
  · simp only [map_one, Units.val_one, one_zsmul]
    have h := deRhamSecRes_cech_congr sX V (orderedTopCochain sX p V α₀ ω)
      (show α₀ ∘ (1 : Equiv.Perm (Fin 6)) = α₀ from rfl)
      (le_of_eq (opensInter_comp_perm V α₀ 1).symm) (le_refl _)
    rw [h, deRhamSecRes_id, LinearMap.id_apply, orderedTopCochain_self,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 6)), one_smul]
  · intro σ _ hσ
    have hne : α₀ ∘ σ ≠ α₀ := by
      intro h
      apply hσ
      exact Equiv.ext (fun i ↦ hinj (congrFun h i))
    have hz : orderedTopCochain sX p V α₀ ω (α₀ ∘ σ) = 0 := dite_eq_right hne
    rw [hz, map_zero, smul_zero]
  · simp

omit [CharZero K] in
theorem orderedTopCochain_closed
    (hω : deRhamDiff K _ p ω = 0) (α : Fin 6 → Fin m) :
    deRhamDiff K _ p (orderedTopCochain sX p V α₀ ω α) = 0 := by
  change deRhamDiff K _ p
    (if h : α = α₀ then h.symm ▸ ((Nat.factorial 6 : K) • ω) else 0) = 0
  split_ifs with h
  · subst α
    exact (map_smul (deRhamDiff K _ p) _ ω).trans (by rw [hω, smul_zero])
  · exact map_zero _

theorem alternatingTop_closed (hω : deRhamDiff K _ p ω = 0) (α : Fin 6 → Fin m) :
    deRhamDiff K _ p ((alternatingTop sX p V α₀ ω).val α) = 0 := by
  change deRhamDiff K _ p
    (cechAltProj sX V p 5 (orderedTopCochain sX p V α₀ ω) α) = 0
  rw [cechAltProj_comm_deRhamDiff]
  have hz : (fun γ ↦ deRhamDiff K _ p (orderedTopCochain sX p V α₀ ω γ)) =
      (0 : cechObj sX V (p + 1) 5) := funext (orderedTopCochain_closed sX p V α₀ ω hω)
  rw [hz]
  exact congrFun (map_zero (cechAltProj sX V (p + 1) 5)) α

def alternatingTotalLinear (U : FinAffineCover X) (α : Fin 6 → Fin U.m) :
    deRhamSec sX (U.inter α) p →ₗ[K] (cechAltComplex sX U).obj (Int.ofNat (p + 5)) :=
  (totalSingleLinear (cechAltBicomplex sX U) rfl).comp
    (alternatingTopLinear sX p U.open_ α)

def alternatingTotal (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (η : deRhamSec sX (U.inter α) p) : (cechAltComplex sX U).obj (Int.ofNat (p + 5)) :=
  alternatingTotalLinear sX p U α η

theorem alternatingTotal_closed (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (η : deRhamSec sX (U.inter α) p) (hη : deRhamDiff K _ p η = 0) (hU : U.m ≤ 6) :
    (cechAltComplex sX U).d (Int.ofNat (p + 5)) (alternatingTotal sX p U α η) = 0 := by
  apply (cechAltBicomplex sX U).totSingle_closed rfl (alternatingTop sX p U.open_ α η)
  · exact Subtype.ext (funext (alternatingTop_closed sX p U.open_ α η hη))
  · exact (cechAltSubmodule_subsingleton_of_ge sX U.open_ p 6 hU).elim _ _

theorem alternatingTotal_eval (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (η : deRhamSec sX (U.inter α) p) (hα : Function.Injective α) :
    altComponent sX U p 5 α (alternatingTotal sX p U α η) = η := by
  change (((cechAltBicomplex sX U).totSingle rfl
    (alternatingTop sX p U.open_ α η)) p 5 ⟨rfl⟩).val α = η
  exact (congrArg (fun c : cechAltSubmodule sX U.open_ p 5 ↦ c.val α)
    ((cechAltBicomplex sX U).totSingle_self rfl (alternatingTop sX p U.open_ α η))).trans
      (alternatingTop_eval sX p U.open_ α η hα)

def topCohomologyLinear (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (hclosed : ∀ η : deRhamSec sX (U.inter α) p, deRhamDiff K _ p η = 0) (hU : U.m ≤ 6) :
    deRhamSec sX (U.inter α) p →ₗ[K] (cechAltComplex sX U).H (Int.ofNat (p + 5)) :=
  ((cechAltComplex sX U).boundariesInCycles (Int.ofNat (p + 5))).mkQ.comp
    ((alternatingTotalLinear sX p U α).codRestrict
      ((cechAltComplex sX U).cycles (Int.ofNat (p + 5)))
      (fun η ↦ alternatingTotal_closed sX p U α η (hclosed η) hU))

private theorem topCohomologyLinear_apply (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (hclosed : ∀ η : deRhamSec sX (U.inter α) p, deRhamDiff K _ p η = 0) (hU : U.m ≤ 6)
    (η : deRhamSec sX (U.inter α) p) :
    topCohomologyLinear sX p U α hclosed hU η =
      (cechAltComplex sX U).mkH (Int.ofNat (p + 5)) (alternatingTotal sX p U α η)
        (alternatingTotal_closed sX p U α η (hclosed η) hU) := rfl

end TopCochains

end QcrGysinBTProductEval

end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct TopologicalSpace
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdData QcrGysinBTStdSeal
open QcrGysinBinding
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5 secEquivOfEq)
open QcrHypersurfaceBridge (sX hX)
open QcrPfaffianFamily (PfaffianField)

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

namespace QcrGysinBTProductEvalClose

open QcrGysinBTProductEval

attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local irreducible] inverseProductHom projChangeTopEquiv

private theorem changedResidue_apply (y : H_dR sP5 hP5 10) :
    projChangedStdResidue y = projStdResidue (projChangeTopEquiv.symm y) := rfl

attribute [local irreducible] projChange QcrGysinBTProductEval.productInverseChange
attribute [local irreducible] projStdResidue projChangedStdResidue

private theorem inverseProductHom_trace (y : H_dR sP5 hP5 10) :
    projChangedStdResidue y = projStdResidue (H_dR_pullback inverseProductHom.hY hP5 hP5 10 y) :=
  (changedResidue_apply y).trans ((congrArg projStdResidue (inverseChangeTop_apply y).symm).trans
    (congrArg (fun f ↦ projStdResidue (f y)) inverseProductHom_right.symm))

private theorem deRhamTensorMapFun_single
    {K A B R : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing R]
    [Algebra K A] [Algebra K B] [Algebra K R]
    (f : A →ₐ[K] R) (g : B →ₐ[K] R)
    (x : deRhamModule K A 2) (y : deRhamModule K B 5) :
    deRhamTensorMapFun K f g 7
      ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totSingle rfl (x ⊗ₜ[K] y)) =
        deRhamWedge K R 2 5 (deRhamMap f 2 x) (deRhamMap g 5 y) := by
  change (∑ a : Fin 8, _) = _
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · erw [KBicomplex.totSingle_self, TensorProduct.lift.tmul]
  · intro a _ ha
    rw [KBicomplex.totSingle_ne_p _ rfl _ _ (fun h ↦ ha (Fin.ext h))]
    exact map_zero _
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

section CupPieces
variable {K : Type} [CommRing K] {Z : Scheme.{0}}
variable (sZ : Z ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover Z)

private theorem cechAugTot_positive (m p q : ℕ) (h : PLift (p + q = m))
    (a : deRhamSec sZ ⊤ m) (hq : 0 < q) : cechAugTot sZ W m a p q h = 0 := by
  cases q with
  | zero => omega
  | succ q => rfl

end CupPieces

private theorem cechCup_aug_top
    {K : Type} [Field K] {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)
    (a : deRhamSec s ⊤ 2) (b : (cechDeRhamBicomplex s U).totObj 10)
    (α : Fin 6 → Fin U.m) :
    cechCup s U 2 10 (cechAugTot s U 2 a) b 7 5 ⟨rfl⟩ α =
      deRhamWedge K _ 2 5 (deRhamSecRes s le_top 2 a) (b 5 5 ⟨rfl⟩ α) := by
  rw [cechCup_apply']
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · change cupPiece' s U (p₁ := 2) (q₁ := 0) (p₂ := 5) (q₂ := 5) rfl rfl
      (cechAugTot s U 2 a 2 0 ⟨rfl⟩) (b 5 5 ⟨rfl⟩) α = _
    apply Subtype.ext
    simp only [cupPiece', Nat.zero_mul, pow_zero, one_smul, castForm'_rfl,
      cechAugTot_zero_apply, deRhamMap_coe, deRhamWedge_coe]
    rw [map_mul, deRhamAlgMap_secRes_comp, deRhamAlgMap_secRes_comp,
      deRhamAlgMap_secRes_comp]
    apply congrArg (_ * ·)
    have hβ : (α ∘ finCongr (rfl : 6 = 6)) ∘ awBack 0 5 = α := by
      funext i
      simp [awBack]
    have hb := deRhamSecRes_cech_congr s U.open_ (b 5 5 ⟨rfl⟩) hβ
      (le_of_eq (congrArg (fun γ : Fin 6 → Fin U.m ↦ U.inter γ) hβ).symm)
      (le_refl (U.inter α))
    rw [deRhamSecRes_id, LinearMap.id_apply] at hb
    exact congrArg Subtype.val hb
  · intro k _ hk
    split_ifs with h
    · have hk2 : k.val ≠ 2 := fun hval ↦ hk (Fin.ext hval)
      rw [cechAugTot_positive s U 2 k.val (2 - k.val) _ a (by omega)]
      exact cupPiece'_zero_left s U _ _ _ α
    · rfl
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

private theorem globalWedge_isAlt
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (a : deRhamSec s ⊤ 2) (c : cechAltSubmodule s V 5 5) :
    IsAltCech s V (fun α : Fin 6 → Fin m ↦
      deRhamWedge K _ 2 5 (deRhamSecRes s le_top 2 a) (c.val α)) := by
  constructor
  · intro α hα
    dsimp only
    erw [c.property.1 α hα]
    exact map_zero _
  · intro α σ
    dsimp only
    erw [c.property.2 α σ, map_zsmul]
    congr 1
    change deRhamWedge K _ 2 5 (deRhamSecRes s le_top 2 a)
      (deRhamSecRes s (le_of_eq (opensInter_comp_perm V α σ)) 5 (c.val α)) =
      deRhamMap (secRes s (le_of_eq (opensInter_comp_perm V α σ))) 7
        (deRhamWedge K _ 2 5 (deRhamSecRes s le_top 2 a) (c.val α))
    exact (congrArg (fun t ↦ deRhamWedge K _ 2 5 t
      (deRhamSecRes s (le_of_eq (opensInter_comp_perm V α σ)) 5 (c.val α)))
        (deRhamSecRes_comp_apply s (le_of_eq (opensInter_comp_perm V α σ)) le_top 2 a).symm).trans
      (deRhamMap_wedge (secRes s (le_of_eq (opensInter_comp_perm V α σ))) 2 5
        (deRhamSecRes s le_top 2 a) (c.val α)).symm

private theorem pullbackInter_le
    {X Y : Scheme.{0}}
    {m n : ℕ} (f : X ⟶ Y) (V : Fin m → X.Opens) (W : Fin n → Y.Opens)
    (ρ : Fin m → Fin n)
    (h : ∀ i, V i ≤ f ⁻¹ᵁ W (ρ i)) {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter V α ≤ f ⁻¹ᵁ opensInter W (ρ ∘ α) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage]
  simp only [mem_opensInter] at hx ⊢
  exact fun k ↦ h (α k) (hx k)

private theorem pullbackCech_isAlt
    {K : Type} [Field K] [CharZero K] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {m n : ℕ} (V : Fin m → X.Opens) (W : Fin n → Y.Opens)
    (ρ : Fin m → Fin n)
    (h : ∀ i, V i ≤ f ⁻¹ᵁ W (ρ i)) (p q : ℕ) (c : cechAltSubmodule sY W p q) :
    IsAltCech sX V (fun α ↦
      deRhamMap (secPullback hf (pullbackInter_le f V W ρ h α)) p (c.val (ρ ∘ α))) := by
  constructor
  · intro α hα
    dsimp only
    have hcomp : ¬ Function.Injective (ρ ∘ α) :=
      fun hi ↦ hα (fun i j hij ↦ hi (congrArg ρ hij))
    erw [c.property.1 (ρ ∘ α) hcomp, map_zero]
  · intro α σ
    dsimp only
    erw [c.property.2 (ρ ∘ α) σ, map_zsmul]
    exact congrArg ((Equiv.Perm.sign σ : ℤ) • ·)
      (deRhamSecRes_secPullback hf
        (le_of_eq (opensInter_comp_perm W (ρ ∘ α) σ))
        (le_of_eq (opensInter_comp_perm V α σ))
        (pullbackInter_le f V W ρ h (α ∘ σ)) (pullbackInter_le f V W ρ h α) p (c.val (ρ ∘ α))).symm

private theorem pullbackAffineClass
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [IsAffine Y]
    {sX : X ⟶ Spec (CommRingCat.of GenericField)}
    {sY : Y ⟶ Spec (CommRingCat.of GenericField)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (U : FinAffineCover X) (n : ℤ) (z : (deRhamComplex GenericField (Sec sY ⊤)).H n) :
    H_dR_pullback hf hX hY n (QcrHypersurfaceResidue.H_dR_of_isAffine sY hY n z) =
      H_dR_equiv sX hX U n ((cechDeRhamAug sX U).mapH n
        ((deRhamComplexMap (secPullback hf (le_preimage_top f ⊤))).mapH n z)) := by
  let idx : Fin U.m → Fin (FinAffineCover.ofAffine Y).m := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hY U (FinAffineCover.ofAffine Y)
    idx (fun _ ↦ le_preimage_top f _) n]
  dsimp only [QcrHypersurfaceResidue.H_dR_of_isAffine]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  congr 1
  change (pullbackChainMap hf U (FinAffineCover.ofAffine Y) idx
    (fun _ ↦ le_preimage_top f _)).mapH n
      ((cechDeRhamAug sY (FinAffineCover.ofAffine Y)).mapH n z) = _
  rw [← LinearMap.comp_apply, ← KChainMap.mapH_comp,
    cechDeRhamAug_pullback hf U (FinAffineCover.ofAffine Y) idx (fun _ ↦ le_preimage_top f _),
    KChainMap.mapH_comp, LinearMap.comp_apply]

private theorem pullbackClass
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of GenericField)}
    {sY : Y ⟶ Spec (CommRingCat.of GenericField)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    (n : ℤ) (z : (cechDeRhamComplex sY V).H n) :
    H_dR_pullback hf hX hY n (H_dR_equiv sY hY V n z) =
      H_dR_equiv sX hX U n ((pullbackChainMap hf U V ρ hρ).mapH n z) := by
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ hρ n]
  change H_dR_equiv sX hX U n ((pullbackChainMap hf U V ρ hρ).mapH n
    ((H_dR_equiv sY hY V n).symm (H_dR_equiv sY hY V n z))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem cupClass
    {X : Scheme.{0}} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of GenericField)) (hX : Nonempty (FinAffineCover X))
    (U : FinAffineCover X) (a : (cechDeRhamComplex s U).H 2)
    (b : (cechDeRhamComplex s U).H 10) :
    H_dR_cup s hX 2 10 (H_dR_equiv s hX U 2 a) (H_dR_equiv s hX U 10 b) =
      H_dR_equiv s hX U 12 (cechCupH s U 2 10 a b) := by
  rw [H_dR_cup_eq_cechCupH s hX U 2 10]
  change H_dR_equiv s hX U 12 (cechCupH s U 2 10
    ((H_dR_equiv s hX U 2).symm (H_dR_equiv s hX U 2 a))
    ((H_dR_equiv s hX U 10).symm (H_dR_equiv s hX U 10 b))) = _
  erw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

private theorem incl_retract_H
    {X : Scheme.{0}} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of GenericField)) (U : FinAffineCover X)
    (n : ℤ) (z : (cechDeRhamComplex s U).H n) :
    (cechAltIncl s U).mapH n ((cechAltRetract s U).mapH n z) = z := by
  obtain ⟨a, rfl⟩ := (cechAltIncl_isQuasiIso s U n).2 z
  have h := LinearMap.congr_fun (KChainMap.mapH_comp (cechAltRetract s U) (cechAltIncl s U) n) a
  rw [cechAltRetract_comp_incl, KChainMap.mapH_id, LinearMap.id_apply] at h
  exact congrArg ((cechAltIncl s U).mapH n) h.symm

private theorem map_closed {K : Type} [Field K] {A B : KComplex K}
    (f : KChainMap A B) (n : ℤ) (x : A.obj n) (hx : A.d n x = 0) :
    B.d n (f.f n x) = 0 := by
  rw [f.comm_apply, hx, map_zero]

private theorem cup_closed {K : Type} [Field K] {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)
    (a : (cechDeRhamBicomplex s U).totObj 2) (b : (cechDeRhamBicomplex s U).totObj 10)
    (ha : (cechDeRhamBicomplex s U).totD 2 a = 0)
    (hb : (cechDeRhamBicomplex s U).totD 10 b = 0) :
    (cechDeRhamBicomplex s U).totD 12 (cechCup s U 2 10 a b) = 0 := by
  erw [cechCup_totD s U 2 10 a b, ha, hb, map_zero, LinearMap.zero_apply, map_zero, map_zero,
    smul_zero, add_zero]

private theorem altRetractCup_top
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)
    (a : deRhamSec s ⊤ 2) (b : (cechDeRhamBicomplex s U).totObj 10)
    (hb : IsAltCech s U.open_ (b 5 5 ⟨rfl⟩)) (α₀ : Fin 6 → Fin U.m) :
    altComponent s U 7 5 α₀
      ((cechAltRetract s U).f 12 (cechCup s U 2 10 (cechAugTot s U 2 a) b)) =
      deRhamWedge K _ 2 5 (deRhamSecRes s le_top 2 a) (b 5 5 ⟨rfl⟩ α₀) := by
  change cechAltProj s U.open_ 7 5
    (fun α ↦ cechCup s U 2 10 (cechAugTot s U 2 a) b 7 5 ⟨rfl⟩ α) α₀ = _
  have hfun := funext (cechCup_aug_top s U a b)
  rw [hfun]
  exact congrFun (cechAltProj_of_isAlt s U.open_ 7 5 _
    (globalWedge_isAlt s U.open_ a ⟨b 5 5 ⟨rfl⟩, hb⟩)) α₀

private theorem res_global_pullback
    {K : Type} [Field K] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX) (V : X.Opens)
    (p : ℕ) (a : deRhamSec sY ⊤ p) :
    deRhamSecRes sX le_top p
      (deRhamMap (secPullback hf (le_preimage_top f ⊤)) p a) =
      deRhamMap (secPullback hf (le_preimage_top f V)) p a := by
  rw [deRhamSecRes_secPullback hf (le_refl ⊤) le_top (le_preimage_top f V)
    (le_preimage_top f ⊤), deRhamSecRes_id, LinearMap.id_apply]

private theorem splitProductForms_tmul
    (x : DeRhamAlg GenericField PfaffianField) (y : DeRhamAlg GenericField LaurentRing) :
    splitProductForms (deRhamAlgMap Algebra.TensorProduct.includeLeft x *
      deRhamAlgMap Algebra.TensorProduct.includeRight y) = x ⊗ₜ[GenericField] y := by
  let := Algebra.TensorProduct.rightAlgebra (R := GenericField) (A := PfaffianField) (B := LaurentRing)
  unfold splitProductForms
  exact (congrArg (deRhamAlgPushoutEquiv GenericField PfaffianField LaurentRing
    (PfaffianField ⊗[GenericField] LaurentRing)).symm
    (deRhamAlgPushoutEquiv_tmul GenericField PfaffianField LaurentRing
      (PfaffianField ⊗[GenericField] LaurentRing) x y).symm).trans
        ((deRhamAlgPushoutEquiv GenericField PfaffianField LaurentRing
          (PfaffianField ⊗[GenericField] LaurentRing)).symm_apply_apply _)

private theorem secEquivOfEq_symm {K : Type} [Field K] {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (h : U = V) :
    secEquivOfEq s h.symm = (secEquivOfEq s h).symm := by
  ext x
  rfl

private theorem secEq_secPullback
    {K : Type} [Field K] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX) (U : Y.Opens) {V W : X.Opens}
    (hVW : V = W) (hV : V ≤ f ⁻¹ᵁ U) (hW : W ≤ f ⁻¹ᵁ U) (x : Sec sY U) :
    secEquivOfEq sX hVW (secPullback hf hV x) = secPullback hf hW x := by
  change (f.appLE U V hV ≫ X.presheaf.map (eqToIso hVW.symm).op.hom).hom x =
    (f.appLE U W hW).hom x
  rw [Scheme.Hom.appLE_map]

private theorem coefficientProduct_left :
    (coefficientProductSectionsEquiv id).toAlgHom.comp Algebra.TensorProduct.includeLeft =
      (secPullback projectiveProductData.h₁
        (le_preimage_top projectiveProductData.π₁ (projectiveProductCover.inter id))).comp
          coefficientSectionsEquiv.symm.toAlgHom := by
  ext a
  change secEquivOfEq sAmbientP5L (productIntersection_eq id).symm
    (affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine stdFullIndex)
      (coefficientSectionsEquiv.symm a ⊗ₜ[GenericField] 1)) = _
  rw [affineProductSectionsEquiv_tmul, map_one, mul_one]
  exact secEq_secPullback projectiveProductData.h₁ ⊤ (productIntersection_eq id).symm _ _ _

private theorem coefficientProduct_right :
    (coefficientProductSectionsEquiv id).toAlgHom.comp Algebra.TensorProduct.includeRight =
      secPullback projectiveProductData.h₂ (productIntersection_eq id).le := by
  ext b
  change secEquivOfEq sAmbientP5L (productIntersection_eq id).symm
    (affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine stdFullIndex)
      (coefficientSectionsEquiv.symm 1 ⊗ₜ[GenericField] b)) = _
  erw [map_one, affineProductSectionsEquiv_tmul, map_one, one_mul]
  exact secEq_secPullback projectiveProductData.h₂ (stdCover.inter stdFullIndex)
    (productIntersection_eq id).symm _ _ _

private theorem productSectionEquiv_tmul (a : PfaffianField)
    (b : Sec sP5 (stdCover.inter stdFullIndex)) :
    productSectionEquiv (coefficientProductSectionsEquiv id (a ⊗ₜ[GenericField] b)) =
      a ⊗ₜ[GenericField] stdFullSectionEquiv b := by
  change (Algebra.TensorProduct.congr coefficientSectionsEquiv stdFullSectionEquiv)
    ((affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine stdFullIndex)).symm
      ((secEquivOfEq sAmbientP5L (productIntersection_eq id))
        ((secEquivOfEq sAmbientP5L (productIntersection_eq id).symm)
          ((affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine stdFullIndex))
            ((Algebra.TensorProduct.congr coefficientSectionsEquiv.symm (AlgEquiv.refl))
              (a ⊗ₜ[GenericField] b)))))) = _
  erw [secEquivOfEq_symm sAmbientP5L (productIntersection_eq id), AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
  change Algebra.TensorProduct.map coefficientSectionsEquiv.toAlgHom stdFullSectionEquiv.toAlgHom
    (Algebra.TensorProduct.map coefficientSectionsEquiv.symm.toAlgHom
      (AlgHom.id GenericField _) (a ⊗ₜ[GenericField] b)) = _
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
  exact congrArg (fun t ↦ t ⊗ₜ[GenericField] stdFullSectionEquiv b)
    (coefficientSectionsEquiv.apply_symm_apply a)

private theorem productSectionEquiv_left :
    productSectionEquiv.toAlgHom.comp
      ((coefficientProductSectionsEquiv id).toAlgHom.comp Algebra.TensorProduct.includeLeft) =
        Algebra.TensorProduct.includeLeft := by
  ext a
  exact (productSectionEquiv_tmul a 1).trans
    (congrArg (fun b ↦ a ⊗ₜ[GenericField] b) (map_one stdFullSectionEquiv))

private theorem productSectionEquiv_right :
    productSectionEquiv.toAlgHom.comp
      ((coefficientProductSectionsEquiv id).toAlgHom.comp Algebra.TensorProduct.includeRight) =
        Algebra.TensorProduct.includeRight.comp stdFullSectionEquiv.toAlgHom := by
  ext b
  exact productSectionEquiv_tmul 1 b

private theorem map_pair_of_comp
    {A B C R S : Type}
    [rA : CommRing A] [rB : CommRing B] [rC : CommRing C] [rR : CommRing R] [rS : CommRing S]
    [aA : Algebra GenericField A] [aB : Algebra GenericField B] [aC : Algebra GenericField C] [aR : Algebra GenericField R] [aS : Algebra GenericField S]
    (e : R →ₐ[GenericField] S) (f : A →ₐ[GenericField] R) (g : B →ₐ[GenericField] R)
    (i : A →ₐ[GenericField] S) (j : C →ₐ[GenericField] S) (h : B →ₐ[GenericField] C)
    (hf : e.comp f = i) (hg : e.comp g = j.comp h)
    (p q : ℕ) (x : deRhamModule GenericField A p) (y : deRhamModule GenericField B q) :
    deRhamAlgMap e (deRhamWedge GenericField R p q (deRhamMap f p x) (deRhamMap g q y)).val =
      deRhamAlgMap i x.val * deRhamAlgMap j (deRhamAlgMap h y.val) := by
  change deRhamAlgMap e (deRhamAlgMap f x.val * deRhamAlgMap g y.val) = _
  rw [map_mul]
  change ((deRhamAlgMap e).comp (deRhamAlgMap f)) x.val *
    ((deRhamAlgMap e).comp (deRhamAlgMap g)) y.val = _
  rw [← deRhamAlgMap_comp, ← deRhamAlgMap_comp, hf, hg, deRhamAlgMap_comp, AlgHom.comp_apply]

private theorem splitProductForms_pair
    (x : deRhamModule GenericField PfaffianField 2)
    (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :
    splitProductForms (deRhamAlgMap productSectionEquiv.toAlgHom
      (deRhamWedge GenericField _ 2 5
        (deRhamMap ((coefficientProductSectionsEquiv id).toAlgHom.comp
          Algebra.TensorProduct.includeLeft) 2 x)
        (deRhamMap ((coefficientProductSectionsEquiv id).toAlgHom.comp
          Algebra.TensorProduct.includeRight) 5 y)).val) =
      x.val ⊗ₜ[GenericField] (deRhamMap stdFullSectionEquiv.toAlgHom 5 y).val := by
  have hh := congrArg splitProductForms
    (map_pair_of_comp
      (rB := Sec.commRing sP5 (stdCover.inter stdFullIndex))
      (rR := Sec.commRing sAmbientP5L (projectiveProductCover.inter id))
      (aB := Sec.algebra sP5 (stdCover.inter stdFullIndex))
      (aR := Sec.algebra sAmbientP5L (projectiveProductCover.inter id))
      (A := PfaffianField)
      (B := Sec sP5 (stdCover.inter stdFullIndex)) (C := LaurentRing)
      (R := Sec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)))
      (S := PfaffianField ⊗[GenericField] LaurentRing) productSectionEquiv.toAlgHom
      ((coefficientProductSectionsEquiv id).toAlgHom.comp Algebra.TensorProduct.includeLeft)
      ((coefficientProductSectionsEquiv id).toAlgHom.comp Algebra.TensorProduct.includeRight)
      Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight stdFullSectionEquiv.toAlgHom
      productSectionEquiv_left productSectionEquiv_right 2 5 x y)
  have ht := splitProductForms_tmul x.val
    (@deRhamMap GenericField inferInstance (Sec sP5 (stdCover.inter stdFullIndex)) LaurentRing
      (Sec.commRing sP5 (stdCover.inter stdFullIndex)) inferInstance
      (Sec.algebra sP5 (stdCover.inter stdFullIndex)) inferInstance
      stdFullSectionEquiv.toAlgHom 5 y).val
  exact hh.trans ht

private theorem extract_pair {K A B I : Type} [DecidableEq I] [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (p q : ℕ)
    (c : deRhamModule K B q →ₗ[K] (I →₀ K))
    (x : deRhamModule K A p) (y : deRhamModule K B q) (e : I) :
    (TensorProduct.finsuppScalarRight K K (deRhamModule K A p) I)
      (TensorProduct.map LinearMap.id c
        (TensorProduct.map ((deRhamModuleProj K A p).restrictScalars K)
          ((deRhamModuleProj K B q).restrictScalars K) (x.val ⊗ₜ[K] y.val))) e =
      c y e • x := by
  rw [TensorProduct.map_tmul]
  change (TensorProduct.finsuppScalarRight K K (deRhamModule K A p) I)
    (TensorProduct.map LinearMap.id c
      (deRhamModuleProj K A p x.val ⊗ₜ[K] deRhamModuleProj K B q y.val)) e = _
  rw [deRhamModuleProj_coe, deRhamModuleProj_coe, TensorProduct.map_tmul]
  exact TensorProduct.finsuppScalarRight_apply_tmul_apply _ _ _

private theorem productExpansion_pair
    (x : deRhamModule GenericField PfaffianField 2)
    (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :
    laurentResidue (K := GenericField)
      (QcrGysinBTProductEval.productExpansion
        (deRhamWedge GenericField _ 2 5
          (deRhamMap ((coefficientProductSectionsEquiv id).toAlgHom.comp
            Algebra.TensorProduct.includeLeft) 2 x)
          (deRhamMap ((coefficientProductSectionsEquiv id).toAlgHom.comp
            Algebra.TensorProduct.includeRight) 5 y))) =
      laurentResidue (K := GenericField) (stdExpansion y) • x := by
  unfold QcrGysinBTProductEval.productExpansion
  change laurentResidue (K := GenericField)
    ((TensorProduct.finsuppScalarRight GenericField GenericField
        (deRhamModule GenericField PfaffianField 2) LaurentExponent)
      (TensorProduct.map LinearMap.id
        ((AddMonoidAlgebra.coeffLinearEquiv GenericField).toLinearMap.comp
          (volumeCoefficient.restrictScalars GenericField))
        (TensorProduct.map
          ((deRhamModuleProj GenericField PfaffianField 2).restrictScalars GenericField)
          ((deRhamModuleProj GenericField LaurentRing 5).restrictScalars GenericField)
          (splitProductForms (deRhamAlgMap productSectionEquiv.toAlgHom
            (deRhamWedge GenericField _ 2 5
              (deRhamMap _ 2 x) (deRhamMap _ 5 y)).val))))) = _
  exact (congrArg (fun t : DeRhamAlg GenericField PfaffianField ⊗[GenericField]
      DeRhamAlg GenericField LaurentRing ↦
    (TensorProduct.finsuppScalarRight GenericField GenericField
      (deRhamModule GenericField PfaffianField 2) LaurentExponent)
      (TensorProduct.map LinearMap.id
        ((AddMonoidAlgebra.coeffLinearEquiv GenericField).toLinearMap.comp
          (volumeCoefficient.restrictScalars GenericField))
        (TensorProduct.map
          ((deRhamModuleProj GenericField PfaffianField 2).restrictScalars GenericField)
          ((deRhamModuleProj GenericField LaurentRing 5).restrictScalars GenericField) t))
      residueExponent) (splitProductForms_pair x y)).trans
    (extract_pair 2 5 _ x (deRhamMap stdFullSectionEquiv.toAlgHom 5 y) residueExponent)

private theorem productSeven_closed
    (η : deRhamSec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) 7) :
    deRhamDiff GenericField _ 7 η = 0 := productForms_eq_zero id 8 (by decide) _

private theorem standardFive_closed
    (η : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :
    deRhamDiff GenericField _ 5 η = 0 := projectiveForms_eq_zero stdFullIndex 6 (by decide) _

private def productTopClass :
    deRhamSec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) 7
      →ₗ[GenericField] H_dR sAmbientP5L hAmbientP5L 12 :=
  (H_dR_equiv sAmbientP5L hAmbientP5L projectiveProductCover 12).toLinearMap.comp
    (((cechAltIncl sAmbientP5L projectiveProductCover).mapH 12).comp
      (topCohomologyLinear sAmbientP5L 7 projectiveProductCover id productSeven_closed (by decide)))

private theorem mkH_congr {K : Type} [Field K] (C : KComplex K) (n : ℤ)
    (x y : C.obj n) (hx : C.d n x = 0) (hy : C.d n y = 0) (h : x = y) :
    C.mkH n x hx = C.mkH n y hy := by
  subst y
  rfl

private theorem productClass_eq_top
    (w : (cechAltComplex sAmbientP5L projectiveProductCover).obj 12)
    (hw : (cechAltComplex sAmbientP5L projectiveProductCover).d 12 w = 0) :
    H_dR_equiv sAmbientP5L hAmbientP5L projectiveProductCover 12
      ((cechAltIncl sAmbientP5L projectiveProductCover).mapH 12
        ((cechAltComplex sAmbientP5L projectiveProductCover).mkH 12 w hw)) =
      productTopClass (altComponent sAmbientP5L projectiveProductCover 7 5 id w) := by
  let η := altComponent sAmbientP5L projectiveProductCover 7 5 id w
  have heq : alternatingTotal sAmbientP5L 7 projectiveProductCover id η = w :=
    productTotal_ext _ _ (alternatingTotal_eval sAmbientP5L 7 projectiveProductCover id η Function.injective_id)
  change _ = H_dR_equiv sAmbientP5L hAmbientP5L projectiveProductCover 12
    ((cechAltIncl sAmbientP5L projectiveProductCover).mapH 12
      ((cechAltComplex sAmbientP5L projectiveProductCover).mkH 12
        (alternatingTotal sAmbientP5L 7 projectiveProductCover id η)
        (alternatingTotal_closed sAmbientP5L 7 projectiveProductCover id η
          (productSeven_closed η) (by decide))))
  exact congrArg (fun z ↦ H_dR_equiv sAmbientP5L hAmbientP5L projectiveProductCover 12
    ((cechAltIncl sAmbientP5L projectiveProductCover).mapH 12 z))
      (mkH_congr _ 12 w _ hw _ heq.symm)

private def coefficientForm : deRhamModule GenericField PfaffianField 2 →ₗ[GenericField]
    deRhamSec sP ⊤ 2 := deRhamMap coefficientSectionsEquiv.symm.toAlgHom 2

private theorem coefficientForm_closed (x : deRhamModule GenericField PfaffianField 2) :
    deRhamDiff GenericField _ 2 (coefficientForm x) = 0 := by
  change deRhamDiff GenericField _ 2 (deRhamMap coefficientSectionsEquiv.symm.toAlgHom 2 x) = 0
  rw [← deRhamMap_diff, pfaffianTwoForm_closed, map_zero]

private theorem coefficientClass (x : deRhamModule GenericField PfaffianField 2) :
    embedP x = QcrHypersurfaceResidue.H_dR_of_isAffine sP hP 2
      ((deRhamComplex GenericField (Sec sP ⊤)).mkH 2 (coefficientForm x)
        (coefficientForm_closed x)) := rfl

private theorem kunneth_representative
    {A B T : Scheme.{0}} [A.IsSeparated] [B.IsSeparated] [T.IsSeparated] [IsAffine A]
    {sA : A ⟶ Spec (CommRingCat.of GenericField)}
    {sB : B ⟶ Spec (CommRingCat.of GenericField)}
    {sT : T ⟶ Spec (CommRingCat.of GenericField)}
    (D : KProdData sA sB sT) (hA : Nonempty (FinAffineCover A))
    (hB : Nonempty (FinAffineCover B)) (hT : Nonempty (FinAffineCover T))
    (U : FinAffineCover T) (V : FinAffineCover B) (ρ : Fin U.m → Fin V.m)
    (hρ : ∀ i, U.open_ i ≤ D.π₂ ⁻¹ᵁ V.open_ (ρ i))
    (a : (deRhamComplex GenericField (Sec sA ⊤)).H 2)
    (b : (cechDeRhamComplex sB V).H 10) :
    H_dR_kunnethMap D hA hB hT 12
      (HdRTensor.single sA hA sB hB 2 10
        (QcrHypersurfaceResidue.H_dR_of_isAffine sA hA 2 a ⊗ₜ[GenericField]
          H_dR_equiv sB hB V 10 b)) =
      H_dR_equiv sT hT U 12 (cechCupH sT U 2 10
        ((cechDeRhamAug sT U).mapH 2
          ((deRhamComplexMap (secPullback D.h₁ (le_preimage_top D.π₁ ⊤))).mapH 2 a))
        ((pullbackChainMap D.h₂ U V ρ hρ).mapH 10 b)) := by
  have hL := pullbackAffineClass D.h₁ hT hA U 2 a
  have hR := pullbackClass D.h₂ hT hB U V ρ hρ 10 b
  exact (H_dR_kunnethMap_single_tmul D hA hB hT 2 10 _ _).trans
    ((congrArg₂ (fun u v ↦ H_dR_cup sT hT 2 10 u v) hL hR).trans
      (cupClass sT hT U _ _))

private theorem incl_retract_mkH
    {A : Scheme.{0}} [A.IsSeparated]
    (s : A ⟶ Spec (CommRingCat.of GenericField)) (U : FinAffineCover A)
    (n : ℤ) (c : (cechDeRhamComplex s U).obj n)
    (hc : (cechDeRhamComplex s U).d n c = 0) :
    (cechAltIncl s U).mapH n ((cechAltComplex s U).mkH n
      ((cechAltRetract s U).f n c) (map_closed (cechAltRetract s U) n c hc)) =
      (cechDeRhamComplex s U).mkH n c hc :=
  incl_retract_H s U n ((cechDeRhamComplex s U).mkH n c hc)

section Mixed
variable {A B T : Scheme.{0}}
variable {sA : A ⟶ Spec (CommRingCat.of GenericField)}
variable {sB : B ⟶ Spec (CommRingCat.of GenericField)}
variable {sT : T ⟶ Spec (CommRingCat.of GenericField)}
variable (D : KProdData sA sB sT) (U : FinAffineCover T) (V : FinAffineCover B)
variable (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ D.π₂ ⁻¹ᵁ V.open_ (ρ i))

private def mixedLeft (a : deRhamSec sA ⊤ 2) : (cechDeRhamBicomplex sT U).totObj 2 :=
  cechAugTot sT U 2 (deRhamMap (secPullback D.h₁ (le_preimage_top D.π₁ ⊤)) 2 a)

private def mixedRight (w : (cechAltComplex sB V).obj 10) : (cechDeRhamBicomplex sT U).totObj 10 :=
  (pullbackChainMap D.h₂ U V ρ hρ).f 10 ((cechAltIncl sB V).f 10 w)

private def mixedTotal (a : deRhamSec sA ⊤ 2) (w : (cechAltComplex sB V).obj 10) :
    (cechAltComplex sT U).obj 12 :=
  (cechAltRetract sT U).f 12 (cechCup sT U 2 10 (mixedLeft D U a) (mixedRight D U V ρ hρ w))

private theorem mixedLeft_closed (a : deRhamSec sA ⊤ 2) (ha : deRhamDiff GenericField _ 2 a = 0) :
    (cechDeRhamComplex sT U).d 2 (mixedLeft D U a) = 0 :=
  map_closed (cechDeRhamAug sT U) 2 _
    (map_closed (deRhamComplexMap (secPullback D.h₁ (le_preimage_top D.π₁ ⊤))) 2 a ha)

private theorem mixedRight_closed (w : (cechAltComplex sB V).obj 10)
    (hw : (cechAltComplex sB V).d 10 w = 0) :
    (cechDeRhamComplex sT U).d 10 (mixedRight D U V ρ hρ w) = 0 :=
  map_closed (pullbackChainMap D.h₂ U V ρ hρ) 10 _ (map_closed (cechAltIncl sB V) 10 w hw)

private theorem mixedTotal_closed (a : deRhamSec sA ⊤ 2) (ha : deRhamDiff GenericField _ 2 a = 0)
    (w : (cechAltComplex sB V).obj 10) (hw : (cechAltComplex sB V).d 10 w = 0) :
    (cechAltComplex sT U).d 12 (mixedTotal D U V ρ hρ a w) = 0 :=
  map_closed (cechAltRetract sT U) 12 _ (cup_closed sT U _ _
    (mixedLeft_closed D U a ha) (mixedRight_closed D U V ρ hρ w hw))

private theorem mixedTotal_top (a : deRhamSec sA ⊤ 2) (w : (cechAltComplex sB V).obj 10)
    (hb : IsAltCech sT U.open_ (mixedRight D U V ρ hρ w 5 5 ⟨rfl⟩)) (α : Fin 6 → Fin U.m) :
    altComponent sT U 7 5 α (mixedTotal D U V ρ hρ a w) =
      deRhamWedge GenericField _ 2 5
        (deRhamSecRes sT le_top 2 (deRhamMap (secPullback D.h₁ (le_preimage_top D.π₁ ⊤)) 2 a))
        (mixedRight D U V ρ hρ w 5 5 ⟨rfl⟩ α) :=
  altRetractCup_top sT U _ _ hb α

private theorem mixedRight_component (w : (cechAltComplex sB V).obj 10) :
    mixedRight D U V ρ hρ w 5 5 ⟨rfl⟩ = fun α ↦
      deRhamMap (secPullback D.h₂
        (pullbackInter_le D.π₂ U.open_ V.open_ ρ hρ α)) 5
        ((w 5 5 ⟨rfl⟩).val (ρ ∘ α)) := rfl

private theorem mixedRight_isAlt (w : (cechAltComplex sB V).obj 10) :
    IsAltCech sT U.open_ (mixedRight D U V ρ hρ w 5 5 ⟨rfl⟩) :=
  (congrArg (IsAltCech sT U.open_) (mixedRight_component D U V ρ hρ w)).mpr
    (pullbackCech_isAlt D.h₂ U.open_ V.open_ ρ hρ 5 5 (w 5 5 ⟨rfl⟩))

private theorem mixedRight_top (w : (cechAltComplex sB V).obj 10) (α : Fin 6 → Fin U.m) :
    mixedRight D U V ρ hρ w 5 5 ⟨rfl⟩ α =
      deRhamMap (secPullback D.h₂
        (pullbackInter_le D.π₂ U.open_ V.open_ ρ hρ α)) 5
        (altComponent sB V 5 5 (ρ ∘ α) w) :=
  congrFun (mixedRight_component D U V ρ hρ w) α

private theorem mixedRight_top_of_eval (w : (cechAltComplex sB V).obj 10)
    (α : Fin 6 → Fin U.m) (y : deRhamSec sB (V.inter (ρ ∘ α)) 5)
    (hy : altComponent sB V 5 5 (ρ ∘ α) w = y)
    (f : Sec sB (V.inter (ρ ∘ α)) →ₐ[GenericField] Sec sT (U.inter α))
    (hf : f = secPullback D.h₂ (pullbackInter_le D.π₂ U.open_ V.open_ ρ hρ α)) :
    mixedRight D U V ρ hρ w 5 5 ⟨rfl⟩ α = deRhamMap f 5 y :=
  (mixedRight_top D U V ρ hρ w α).trans
    ((congrArg (deRhamMap (secPullback D.h₂
      (pullbackInter_le D.π₂ U.open_ V.open_ ρ hρ α)) 5) hy).trans
      (congrArg (fun g ↦ deRhamMap g 5 y) hf.symm))

private theorem mixedTotal_class [A.IsSeparated] [B.IsSeparated] [T.IsSeparated] [IsAffine A]
    (hA : Nonempty (FinAffineCover A)) (hB : Nonempty (FinAffineCover B))
    (hT : Nonempty (FinAffineCover T)) (a : deRhamSec sA ⊤ 2)
    (ha : deRhamDiff GenericField _ 2 a = 0) (w : (cechAltComplex sB V).obj 10)
    (hw : (cechAltComplex sB V).d 10 w = 0) :
    H_dR_kunnethMap D hA hB hT 12 (HdRTensor.single sA hA sB hB 2 10
      (QcrHypersurfaceResidue.H_dR_of_isAffine sA hA 2
          ((deRhamComplex GenericField (Sec sA ⊤)).mkH 2 a ha) ⊗ₜ[GenericField]
        altClass sB hB V w hw)) =
      H_dR_equiv sT hT U 12 ((cechAltIncl sT U).mapH 12
        ((cechAltComplex sT U).mkH 12 (mixedTotal D U V ρ hρ a w)
          (mixedTotal_closed D U V ρ hρ a ha w hw))) := by
  let aU := mixedLeft D U a
  let bU := mixedRight D U V ρ hρ w
  have haU := mixedLeft_closed D U a ha
  have hbU := mixedRight_closed D U V ρ hρ w hw
  let c := cechCup sT U 2 10 aU bU
  have hc := cup_closed sT U aU bU haU hbU
  have h := kunneth_representative D hA hB hT U V ρ hρ
    ((deRhamComplex GenericField (Sec sA ⊤)).mkH 2 a ha)
    ((cechAltIncl sB V).mapH 10 ((cechAltComplex sB V).mkH 10 w hw))
  change H_dR_kunnethMap D hA hB hT 12 (HdRTensor.single sA hA sB hB 2 10
    (QcrHypersurfaceResidue.H_dR_of_isAffine sA hA 2
      ((deRhamComplex GenericField (Sec sA ⊤)).mkH 2 a ha) ⊗ₜ[GenericField]
      altClass sB hB V w hw)) = H_dR_equiv sT hT U 12 (cechCupH sT U 2 10
        ((cechDeRhamComplex sT U).mkH 2 aU haU) ((cechDeRhamComplex sT U).mkH 10 bU hbU)) at h
  exact h.trans ((congrArg (H_dR_equiv sT hT U 12)
    (cechCupH_mkH sT U 2 10 aU haU bU hbU)).trans
      (congrArg (H_dR_equiv sT hT U 12) (incl_retract_mkH sT U 12 c hc).symm))

end Mixed

private theorem pullbackCoverInter_le {A B : Scheme.{0}} (f : A ⟶ B)
    (U : FinAffineCover A) (V : FinAffineCover B) (ρ : Fin U.m → Fin V.m)
    (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) {q : ℕ} (α : Fin (q + 1) → Fin U.m) :
    U.inter α ≤ f ⁻¹ᵁ V.inter (ρ ∘ α) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage]
  simp only [FinAffineCover.inter, mem_opensInter] at hx ⊢
  exact fun k ↦ hρ (α k) (hx k)

private theorem pullbackAlt_component
    {A B : Scheme.{0}} {sA : A ⟶ Spec (CommRingCat.of GenericField)}
    {sB : B ⟶ Spec (CommRingCat.of GenericField)} {f : A ⟶ B} (hf : f ≫ sB = sA)
    (U : FinAffineCover A) (V : FinAffineCover B) (ρ : Fin U.m → Fin V.m)
    (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    (w : (cechAltBicomplex sB V).totObj 10) (α : Fin 6 → Fin U.m) :
    (pullbackChainMap hf U V ρ hρ).f 10 ((cechAltIncl sB V).f 10 w) 5 5 ⟨rfl⟩ α =
      deRhamMap (secPullback hf (pullbackCoverInter_le f U V ρ hρ α)) 5
        ((w 5 5 ⟨rfl⟩).val (ρ ∘ α)) := rfl

private def standardCochain (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :=
  alternatingTotal sP5 5 stdCover stdFullIndex y

private theorem standardCochain_closed (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :
    (cechAltComplex sP5 stdCover).d (Int.ofNat (5 + 5))
      (alternatingTotal sP5 5 stdCover stdFullIndex y) = 0 :=
  alternatingTotal_closed sP5 5 stdCover stdFullIndex y (standardFive_closed y) (by decide)

private theorem standardCochain_eval (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :
    altComponent sP5 stdCover 5 5 stdFullIndex (alternatingTotal sP5 5 stdCover stdFullIndex y) = y :=
  alternatingTotal_eval sP5 5 stdCover stdFullIndex y Function.injective_id

private def standardTopClass (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :
    H_dR sP5 hP5 10 :=
  stdAltClass (standardCochain y) (standardCochain_closed y)

private theorem standardTopClass_apply (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :
    standardTopClass y = stdAltClass (standardCochain y) (standardCochain_closed y) := rfl

private def ambientCoefficientForm (x : deRhamModule GenericField PfaffianField 2) :
    deRhamSec sAmbientP5L ⊤ 2 :=
  deRhamMap (secPullback projectiveProductData.h₁
    (le_preimage_top projectiveProductData.π₁ ⊤)) 2 (coefficientForm x)

private theorem ambientCoefficientForm_closed (x : deRhamModule GenericField PfaffianField 2) :
    deRhamDiff GenericField _ 2 (ambientCoefficientForm x) = 0 :=
  map_closed (deRhamComplexMap (secPullback projectiveProductData.h₁
    (le_preimage_top projectiveProductData.π₁ ⊤))) 2 _ (coefficientForm_closed x)

private theorem ambientCoefficientForm_res (x : deRhamModule GenericField PfaffianField 2) :
    deRhamSecRes sAmbientP5L le_top 2 (ambientCoefficientForm x) =
      deRhamMap ((coefficientProductSectionsEquiv id).toAlgHom.comp
        Algebra.TensorProduct.includeLeft) 2 x := by
  have h := res_global_pullback projectiveProductData.h₁
    (projectiveProductCover.inter (id : Fin 6 → Fin 6)) 2 (coefficientForm x)
  have hcomp := LinearMap.congr_fun
    (deRhamMap_comp (secPullback projectiveProductData.h₁
      (le_preimage_top projectiveProductData.π₁ (projectiveProductCover.inter id)))
      coefficientSectionsEquiv.symm.toAlgHom 2) x
  exact h.trans (hcomp.symm.trans (congrArg (fun f ↦ deRhamMap f 2 x) coefficientProduct_left.symm))

private def projectivePullbackChain :=
  pullbackChainMap projectiveProductData.h₂ projectiveProductCover stdCover id (fun _ ↦ le_rfl)

private def projectiveCochain (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :=
  mixedRight projectiveProductData projectiveProductCover stdCover id (fun _ ↦ le_rfl) (standardCochain y)

private theorem projectiveCochain_isAlt (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :
    IsAltCech sAmbientP5L projectiveProductCover.open_ (projectiveCochain y 5 5 ⟨rfl⟩) :=
  mixedRight_isAlt projectiveProductData projectiveProductCover stdCover id (fun _ ↦ le_rfl)
    (standardCochain y)

private theorem projectiveCochain_top (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :
    projectiveCochain y 5 5 ⟨rfl⟩ id =
      deRhamMap ((coefficientProductSectionsEquiv id).toAlgHom.comp
        Algebra.TensorProduct.includeRight) 5 y :=
  mixedRight_top_of_eval projectiveProductData projectiveProductCover stdCover id
    (fun _ ↦ le_rfl) (standardCochain y) id y (standardCochain_eval y)
    _ coefficientProduct_right

private theorem kunneth_top
    (x : deRhamModule GenericField PfaffianField 2)
    (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :
    H_dR_kunnethMap projectiveProductData hP hP5 hAmbientP5L 12
      (HdRTensor.single sP hP sP5 hP5 2 10 (embedP x ⊗ₜ[GenericField] standardTopClass y)) =
      productTopClass (deRhamWedge GenericField _ 2 5
        (deRhamMap ((coefficientProductSectionsEquiv id).toAlgHom.comp
          Algebra.TensorProduct.includeLeft) 2 x)
        (deRhamMap ((coefficientProductSectionsEquiv id).toAlgHom.comp
          Algebra.TensorProduct.includeRight) 5 y)) := by
  let z := mixedTotal projectiveProductData projectiveProductCover stdCover id (fun _ ↦ le_rfl)
    (coefficientForm x) (standardCochain y)
  have hz := mixedTotal_closed projectiveProductData projectiveProductCover stdCover id (fun _ ↦ le_rfl)
    (coefficientForm x) (coefficientForm_closed x) (standardCochain y) (standardCochain_closed y)
  have ht := (mixedTotal_top projectiveProductData projectiveProductCover stdCover id (fun _ ↦ le_rfl)
    (coefficientForm x) (standardCochain y) (projectiveCochain_isAlt y) id).trans
      (congrArg₂ (fun u v ↦ deRhamWedge GenericField _ 2 5 u v)
        (ambientCoefficientForm_res x) (projectiveCochain_top y))
  have hp := congrArg (fun t ↦ H_dR_kunnethMap projectiveProductData hP hP5 hAmbientP5L 12
    (HdRTensor.single sP hP sP5 hP5 2 10 t))
    (congrArg₂ (fun u v ↦ u ⊗ₜ[GenericField] v) (coefficientClass x) (standardTopClass_apply y))
  exact hp.trans ((mixedTotal_class projectiveProductData projectiveProductCover stdCover id
    (fun _ ↦ le_rfl) hP hP5 hAmbientP5L (coefficientForm x) (coefficientForm_closed x)
    (standardCochain y) (standardCochain_closed y)).trans
      ((productClass_eq_top z hz).trans (congrArg productTopClass ht)))

private theorem topTensorMap_tmul
    (x : deRhamModule GenericField PfaffianField 2)
    (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :
    topTensorMap (x ⊗ₜ[GenericField] y) = deRhamWedge GenericField _ 2 5
      (deRhamMap ((coefficientProductSectionsEquiv id).toAlgHom.comp
        Algebra.TensorProduct.includeLeft) 2 x)
      (deRhamMap ((coefficientProductSectionsEquiv id).toAlgHom.comp
        Algebra.TensorProduct.includeRight) 5 y) :=
  deRhamTensorMapFun_single _ _ x y

private theorem eval_single
    (x : deRhamModule GenericField PfaffianField 2)
    (y : deRhamSec sP5 (stdCover.inter stdFullIndex) 5) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
      (H_dR_kunnethMap projectiveProductData hP hP5 hAmbientP5L 12
        (HdRTensor.single sP hP sP5 hP5 2 10 (embedP x ⊗ₜ[GenericField] standardTopClass y))) =
      laurentResidue (K := GenericField) (stdExpansion y) • embedP x := by
  unfold projStdResidue
  have h := kunnethPushforward_projStdResidueOf_single_alt stdResidueLocalData (embedP x)
    (standardCochain y) (standardCochain_closed y)
  change kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10
    (projStdResidueOf stdResidueLocalData)
    (H_dR_kunnethMap projectiveProductData hP hP5 hAmbientP5L 12
      (HdRTensor.single sP hP sP5 hP5 2 10 (embedP x ⊗ₜ[GenericField] standardTopClass y))) =
    laurentResidue (K := GenericField)
      (stdExpansion (altComponent sP5 stdCover 5 5 stdFullIndex (standardCochain y))) • embedP x at h
  exact h.trans (congrArg (fun t ↦ laurentResidue (K := GenericField) (stdExpansion t) • embedP x)
    (standardCochain_eval y))

private theorem productTopEvaluation
    (η : deRhamSec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) 7) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
      (productTopClass η) =
      embedP (laurentResidue (K := GenericField) (QcrGysinBTProductEval.productExpansion η)) := by
  let push := kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
  let f := push.comp productTopClass
  let g := embedP.comp ((laurentResidue (K := GenericField)).comp QcrGysinBTProductEval.productExpansion)
  have hlin : f.comp topTensorMap = g.comp topTensorMap := by
    apply TensorProduct.ext'
    intro x y
    have hres := (congrArg embedP (productExpansion_pair x y)).trans
      (map_smul embedP (laurentResidue (K := GenericField) (stdExpansion y)) x)
    have hpure := (congrArg push (kunneth_top x y).symm).trans ((eval_single x y).trans hres.symm)
    exact (congrArg f (topTensorMap_tmul x y)).trans
      (hpure.trans (congrArg g (topTensorMap_tmul x y)).symm)
  obtain ⟨t, rfl⟩ := topTensorMap_surjective η
  exact LinearMap.congr_fun hlin t

/-- The actual product-torus Laurent coefficient computes the canonical Künneth pushforward. -/
theorem productEvaluation
    (w : (cechAltComplex sAmbientP5L projectiveProductCover).obj 12)
    (hw : (cechAltComplex sAmbientP5L projectiveProductCover).d 12 w = 0) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
      (H_dR_equiv sAmbientP5L hAmbientP5L projectiveProductCover 12
        ((cechAltIncl sAmbientP5L projectiveProductCover).mapH 12
          ((cechAltComplex sAmbientP5L projectiveProductCover).mkH 12 w hw))) =
      embedP (laurentResidue (K := GenericField)
        (QcrGysinBTProductEval.productExpansion
          (altComponent sAmbientP5L projectiveProductCover 7 5 id w))) :=
  (congrArg (kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue)
    (productClass_eq_top w hw)).trans
      (productTopEvaluation (altComponent sAmbientP5L projectiveProductCover 7 5 id w))

private theorem boundaryClass_zero {K : Type} [CommRing K] (C : KComplex K) (n : ℤ)
    (x : C.obj n) : C.mkH (n + 1) (C.d n x) (C.d_d n x) = 0 :=
  (C.mkH_eq_zero_iff _ _ _).mpr ((C.mem_boundaries_succ_iff n _).mpr ⟨x, rfl⟩)

/- The top-cochain comparison proves evaluation before passing to the quotient.
Thus its canonical pushforward is the descended residue. The next two lemmas
record that it kills incoming boundaries and has the prescribed cocycle values. -/
private theorem productResidue_boundary
    (w : (cechAltComplex sAmbientP5L projectiveProductCover).obj 11) :
    embedP (laurentResidue (K := GenericField)
      (QcrGysinBTProductEval.productExpansion
        (altComponent sAmbientP5L projectiveProductCover 7 5 id
          ((cechAltComplex sAmbientP5L projectiveProductCover).d 11 w)))) = 0 := by
  have h := productEvaluation
    ((cechAltComplex sAmbientP5L projectiveProductCover).d 11 w)
    ((cechAltComplex sAmbientP5L projectiveProductCover).d_d 11 w)
  have hb : (cechAltComplex sAmbientP5L projectiveProductCover).mkH 12
      ((cechAltComplex sAmbientP5L projectiveProductCover).d 11 w)
      ((cechAltComplex sAmbientP5L projectiveProductCover).d_d 11 w) = 0 :=
    boundaryClass_zero (cechAltComplex sAmbientP5L projectiveProductCover) 11 w
  rw [hb, map_zero, map_zero, map_zero] at h
  exact h.symm

/-- The coefficient-valued product residue descended to canonical de Rham cohomology. -/
def prodResidueH : H_dR sAmbientP5L hAmbientP5L 12 →ₗ[GenericField] H_dR sP hP 2 :=
  kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue

private theorem prodResidueH_eval
    (w : (cechAltComplex sAmbientP5L projectiveProductCover).obj 12)
    (hw : (cechAltComplex sAmbientP5L projectiveProductCover).d 12 w = 0) :
    prodResidueH
      (H_dR_equiv sAmbientP5L hAmbientP5L projectiveProductCover 12
        ((cechAltIncl sAmbientP5L projectiveProductCover).mapH 12
          ((cechAltComplex sAmbientP5L projectiveProductCover).mkH 12 w hw))) =
      embedP (laurentResidue (K := GenericField)
        (QcrGysinBTProductEval.productExpansion
          (altComponent sAmbientP5L projectiveProductCover 7 5 id w))) :=
  productEvaluation w hw

/-- Coordinate change transports the right-factor residue by the inverse product pullback. -/
theorem productEvaluation_changed (z : H_dR sAmbientP5L hAmbientP5L 12) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projChangedStdResidue z =
      kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
        (H_dR_pullback QcrGysinBTProductEval.productInverseChange_comp_structure
          hAmbientP5L hAmbientP5L 12 z) := by
  have hh := pushforward_natural_right projectiveProductData inverseProductHom hP hP5 hAmbientP5L
    2 10 inverseProductHom_left projStdResidue projChangedStdResidue
    inverseProductHom_trace z
  exact hh.trans (congrArg
    (kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue)
    (LinearMap.congr_fun inverseProductHom_product z))

end QcrGysinBTProductEvalClose

end

end
