import Proposal.QcrGysinBTNormalCup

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

set_option autoImplicit false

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

private theorem productIntersection_eq {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    projectiveProductCover.inter α = projectivePr5 ⁻¹ᵁ (stdCover.inter α) := by
  ext x
  simp [FinAffineCover.inter, opensInter, projectiveProductCover, stdCover, TopologicalSpace.Opens.coe_iInf]

private def productSectionEquiv :
    Sec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) ≃ₐ[GenericField]
      PfaffianField ⊗[GenericField] LaurentRing :=
  (secEquivOfEq sAmbientP5L (productIntersection_eq id)).trans
    ((affineProductSectionsEquiv projectiveProductData (stdCover.inter_isAffine stdFullIndex)).symm.trans
      (Algebra.TensorProduct.congr coefficientSectionsEquiv stdFullSectionEquiv))

private def splitProductForms :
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

private theorem projChange_inv_comp_structure : projChange.inv ≫ sP5 = sP5 := by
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

private def inverseProductHom : KProdHom projectiveProductData projectiveProductData where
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

private theorem inverseProductHom_left :
    H_dR_pullback (f := inverseProductHom.fX) inverseProductHom.hX hP hP 2 = LinearMap.id := H_dR_pullback_id sP hP 2

private theorem inverseProductHom_right :
    H_dR_pullback (f := inverseProductHom.fY) inverseProductHom.hY hP5 hP5 10 =
      H_dR_pullback projChange_inv_comp_structure hP5 hP5 10 := rfl

private theorem inverseProductHom_product :
    H_dR_pullback (f := inverseProductHom.fP) inverseProductHom.hP hAmbientP5L hAmbientP5L 12 =
      H_dR_pullback productInverseChange_comp_structure hAmbientP5L hAmbientP5L 12 := rfl

attribute [local irreducible] inverseProductHom

private theorem pushforward_natural_right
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

private theorem pullback_comp_identity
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

private theorem linearEquiv_inverse_apply
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (f : V →ₗ[K] V) (hf : e.toLinearMap.comp f = LinearMap.id) (z : V) :
    f z = e.symm z :=
  e.injective ((LinearMap.congr_fun hf z).trans (e.apply_symm_apply z).symm)

private theorem changeTopEquiv_toLinearMap :
    projChangeTopEquiv.toLinearMap = H_dR_pullback projChange_comp_sP5 hP5 hP5 10 := rfl

attribute [local irreducible] projChangeTopEquiv

private theorem inverseChangeTop_apply (z : H_dR sP5 hP5 10) :
    H_dR_pullback projChange_inv_comp_structure hP5 hP5 10 z = projChangeTopEquiv.symm z := by
  exact linearEquiv_inverse_apply (K := GenericField) (V := H_dR sP5 hP5 10)
    projChangeTopEquiv (H_dR_pullback projChange_inv_comp_structure hP5 hP5 10)
    ((congrArg (fun l ↦ l.comp (H_dR_pullback projChange_inv_comp_structure hP5 hP5 10))
      changeTopEquiv_toLinearMap).trans
      (pullback_comp_identity projChange_comp_sP5 projChange_inv_comp_structure
        projChange.hom_inv_id hP5 10)) z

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

private theorem productForms_eq_zero {q : ℕ} (α : Fin (q + 1) → Fin 6)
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

private theorem altTop_ext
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

private theorem productTotal_ext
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

private def totalSingleLinear {K : Type} [Field K] (B : KBicomplex K)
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

private def topTensorMap :
    deRhamModule GenericField PfaffianField 2 ⊗[GenericField]
      deRhamSec sP5 (stdCover.inter stdFullIndex) 5 →ₗ[GenericField]
        deRhamSec sAmbientP5L (projectiveProductCover.inter (id : Fin 6 → Fin 6)) 7 :=
  (productTensorMap id 7).comp
    (totalSingleLinear (tensorBicomplex (deRhamComplex GenericField PfaffianField)
      (deRhamComplex GenericField (Sec sP5 (stdCover.inter stdFullIndex)))) rfl)

private theorem topTensorMap_surjective : Function.Surjective topTensorMap := by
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

private def orderedTopLinear : deRhamSec sX (opensInter V α₀) p →ₗ[K] cechObj sX V p 5 where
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

private def orderedTopCochain : cechObj sX V p 5 := orderedTopLinear sX p V α₀ ω

private def alternatingTopLinear :
    deRhamSec sX (opensInter V α₀) p →ₗ[K] cechAltSubmodule sX V p 5 :=
  ((cechAltProj sX V p 5).codRestrict (cechAltSubmodule sX V p 5)
    (cechAltProj_isAlt sX V p 5)).comp (orderedTopLinear sX p V α₀)

private def alternatingTop : cechAltSubmodule sX V p 5 := alternatingTopLinear sX p V α₀ ω

omit [CharZero K] in
private theorem orderedTopCochain_self :
    orderedTopCochain sX p V α₀ ω α₀ = (Nat.factorial 6 : K) • ω :=
  dite_eq_left rfl

private theorem alternatingTop_eval (hinj : Function.Injective α₀) : (alternatingTop sX p V α₀ ω).val α₀ = ω := by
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
private theorem orderedTopCochain_closed
    (hω : deRhamDiff K _ p ω = 0) (α : Fin 6 → Fin m) :
    deRhamDiff K _ p (orderedTopCochain sX p V α₀ ω α) = 0 := by
  change deRhamDiff K _ p
    (if h : α = α₀ then h.symm ▸ ((Nat.factorial 6 : K) • ω) else 0) = 0
  split_ifs with h
  · subst α
    exact (map_smul (deRhamDiff K _ p) _ ω).trans (by rw [hω, smul_zero])
  · exact map_zero _

private theorem alternatingTop_closed (hω : deRhamDiff K _ p ω = 0) (α : Fin 6 → Fin m) :
    deRhamDiff K _ p ((alternatingTop sX p V α₀ ω).val α) = 0 := by
  change deRhamDiff K _ p
    (cechAltProj sX V p 5 (orderedTopCochain sX p V α₀ ω) α) = 0
  rw [cechAltProj_comm_deRhamDiff]
  have hz : (fun γ ↦ deRhamDiff K _ p (orderedTopCochain sX p V α₀ ω γ)) =
      (0 : cechObj sX V (p + 1) 5) := funext (orderedTopCochain_closed sX p V α₀ ω hω)
  rw [hz]
  exact congrFun (map_zero (cechAltProj sX V (p + 1) 5)) α

private def alternatingTotalLinear (U : FinAffineCover X) (α : Fin 6 → Fin U.m) :
    deRhamSec sX (U.inter α) p →ₗ[K] (cechAltComplex sX U).obj (Int.ofNat (p + 5)) :=
  (totalSingleLinear (cechAltBicomplex sX U) rfl).comp
    (alternatingTopLinear sX p U.open_ α)

private def alternatingTotal (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (η : deRhamSec sX (U.inter α) p) : (cechAltComplex sX U).obj (Int.ofNat (p + 5)) :=
  alternatingTotalLinear sX p U α η

private theorem alternatingTotal_closed (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (η : deRhamSec sX (U.inter α) p) (hη : deRhamDiff K _ p η = 0) (hU : U.m ≤ 6) :
    (cechAltComplex sX U).d (Int.ofNat (p + 5)) (alternatingTotal sX p U α η) = 0 := by
  apply (cechAltBicomplex sX U).totSingle_closed rfl (alternatingTop sX p U.open_ α η)
  · exact Subtype.ext (funext (alternatingTop_closed sX p U.open_ α η hη))
  · exact (cechAltSubmodule_subsingleton_of_ge sX U.open_ p 6 hU).elim _ _

private theorem alternatingTotal_eval (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (η : deRhamSec sX (U.inter α) p) (hα : Function.Injective α) :
    altComponent sX U p 5 α (alternatingTotal sX p U α η) = η := by
  change (((cechAltBicomplex sX U).totSingle rfl
    (alternatingTop sX p U.open_ α η)) p 5 ⟨rfl⟩).val α = η
  exact (congrArg (fun c : cechAltSubmodule sX U.open_ p 5 ↦ c.val α)
    ((cechAltBicomplex sX U).totSingle_self rfl (alternatingTop sX p U.open_ α η))).trans
      (alternatingTop_eval sX p U.open_ α η hα)

private def topCohomologyLinear (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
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
