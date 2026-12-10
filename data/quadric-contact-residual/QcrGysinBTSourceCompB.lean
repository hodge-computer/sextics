import Proposal.QcrGysinBTSourceMVSeal

/-!
# Sealing `QcrGysinBTSourceMVSeal.UnionTransportComparison`

Both sides of `UnionTransportComparison` are the canonical open restriction / excision map on
supported de Rham cohomology from `(ambientXL, U_C)` to `(N_X, U_C ⊓ N_X)` in degree `10`,
computed via different affine covers and mapping-fiber models:

* `curveSupportRestrictUnion` acts on the retained cohomology row by `indexedOuterRowPullback`
  with outer index `curveUnionIndex` and inner index `vertexInnerIndex`.
* Passing through `supportedRowFiberEquiv`, this equals `indexedOuterFiberPullback` on the
  outer augmentation fiber, which factors through the product inner family
  `V' (p, b) = curveCover.open_ p ⊓ CW.toAmbient b`.
* On `(ambientXL, V', curveCover)`, the two refinement indices `ρ₁ (p, b) = p` and
  `ρ₂ (p, b) = curveRefinementIndex b` induce the same `augmentationFiberToSupportEquiv`
  (proved via the common self-intersection cover `P.interCover P` and its diagonal `Δ`, with
  `π_L ∘ Δ = id = π_R ∘ Δ`).
* Along `(ambientXL, V', curveCover, ρ₁) → (N_X, concreteVertexComplement .union, concreteVertexCover .union, concreteComplementIndex)`,
  the refinement indices satisfy `ρ₁ ∘ ι' = τ ∘ σ` strictly, so the mixed double-Čech prism
  commutes strictly on cochains.
* Postcomposing with `unionSupportTransport` cancels the inverse `complementFiberComparison`
  and yields `supportMapOfCovers` for `(N_X.ι, ambientXL.homOfLE inf_le_left)`, which equals
  `curveGlobalToConcrete = H_dR_support_excision` by `supportMapOfCovers_pullback_independent`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open QcrSymbols QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinClass hiding sX hX
open QcrGysinClassClosing
open QcrGysinBT QcrGysinBTFinal QcrGysinBinding
open QcrGysinBTNormalCup QcrGysinBTGlobalBridge
open QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTCurveMVSign QcrGysinBTMVSourceFactor
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterGysin QcrGysinBTGlobalOuterPrism
open QcrGysinBTGlobalOuterMVClose QcrGysinBTGlobalOuterRestrictSeal
open QcrGysinBTGlobalOuterMVDone QcrGysinBTGlobalOuterMVConcrete
open QcrGysinBTGlobalOuterMVFinal QcrGysinBTGlobalOuterMVEnd
open QcrGysinBTGlobalOuterNormal QcrGysinBTGlobalMVUncond
open QcrGysinBTGlobalUnitRestrict QcrGysinBTMVConnectingBridge QcrGysinBTMVConnectingEnd
open QcrGysinBTSourceMVSeal QcrGysinBTCurveCoverMV

namespace QcrGysinBTSourceCompB

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KChainMap.mapH
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

attribute [local instance 2000] CommRing.toCommSemiring CommSemiring.toSemiring CommRing.toRing

@[instance_reducible] private def formsGroup {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommGroup (deRhamModule K A p) := inferInstance

@[instance_reducible] private def formsMonoid {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommMonoid (deRhamModule K A p) :=
  (formsGroup (K := K) (A := A) p).toAddCommMonoid

@[instance_reducible] private def formsModule {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : Module K (deRhamModule K A p) := inferInstance

@[instance_reducible] private def cohomologyGroup {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommGroup (C.H n) := inferInstance

@[instance_reducible] private def cohomologyMonoid {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommMonoid (C.H n) :=
  (cohomologyGroup C n).toAddCommMonoid

@[instance_reducible] private def cohomologyModule {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : Module K (C.H n) := inferInstance

@[instance_reducible] private def totalGroup {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : AddCommGroup (C.totObj n) := inferInstance

@[instance_reducible] private def totalMonoid {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : AddCommMonoid (C.totObj n) :=
  (totalGroup C n).toAddCommMonoid

@[instance_reducible] private def totalModule {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : Module K (C.totObj n) := inferInstance

attribute [local instance 2000] formsGroup formsMonoid formsModule
  cohomologyGroup cohomologyMonoid cohomologyModule
  totalGroup totalMonoid totalModule

/-! ## Section 1: General helper lemmas for chain maps and fibers -/

section Helpers

variable {K : Type} [CommRing K]

private theorem mapH_square {A B C D : KComplex K}
    (a : KChainMap A B) (b : KChainMap B D) (c : KChainMap A C) (d : KChainMap C D)
    (h : b.comp a = d.comp c) (n : ℤ) (x : A.H n) :
    b.mapH n (a.mapH n x) = d.mapH n (c.mapH n x) :=
  (LinearMap.congr_fun (KChainMap.mapH_comp b a n) x).symm.trans
    ((congrArg (fun φ ↦ φ.mapH n x) h).trans
      (LinearMap.congr_fun (KChainMap.mapH_comp d c n) x))

private theorem mapH_triangle {A B C : KComplex K}
    (a : KChainMap A B) (b : KChainMap B C) (c : KChainMap A C)
    (h : b.comp a = c) (n : ℤ) (x : A.H n) :
    b.mapH n (a.mapH n x) = c.mapH n x :=
  (LinearMap.congr_fun (KChainMap.mapH_comp b a n) x).symm.trans
    (congrArg (fun φ ↦ φ.mapH n x) h)

private theorem fibMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : KComplex K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂} {φ₃ : KChainMap A₃ B₃}
    (f₁ : KChainMap A₁ A₂) (g₁ : KChainMap B₁ B₂) (h₁ : φ₂.comp f₁ = g₁.comp φ₁)
    (f₂ : KChainMap A₂ A₃) (g₂ : KChainMap B₂ B₃) (h₂ : φ₃.comp f₂ = g₂.comp φ₂)
    (f₃ : KChainMap A₁ A₃) (g₃ : KChainMap B₁ B₃) (h₃ : φ₃.comp f₃ = g₃.comp φ₁)
    (hf : f₂.comp f₁ = f₃) (hg : g₂.comp g₁ = g₃) :
    (KComplex.fibMap f₂ g₂ h₂).comp (KComplex.fibMap f₁ g₁ h₁) =
      KComplex.fibMap f₃ g₃ h₃ :=
  KChainMap.ext fun n ↦ LinearMap.ext fun x ↦ Prod.ext
    (LinearMap.congr_fun (congrArg (fun φ ↦ φ.f n) hf) x.1)
    (LinearMap.congr_fun (congrArg (fun φ ↦ φ.f (n - 1)) hg) x.2)

private theorem fibMap_id {A B : KComplex K} (φ : KChainMap A B)
    (h : φ.comp (KChainMap.id A) = (KChainMap.id B).comp φ) :
    KComplex.fibMap (KChainMap.id A) (KChainMap.id B) h = KChainMap.id (KComplex.fib φ) :=
  KChainMap.ext fun _ ↦ LinearMap.ext fun _ ↦ Prod.ext rfl rfl

private theorem fibMap_square {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : KComplex K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂} {φ₃ : KChainMap A₃ B₃} {φ₄ : KChainMap A₄ B₄}
    (f₁ : KChainMap A₁ A₂) (g₁ : KChainMap B₁ B₂) (h₁ : φ₂.comp f₁ = g₁.comp φ₁)
    (f₂ : KChainMap A₂ A₄) (g₂ : KChainMap B₂ B₄) (h₂ : φ₄.comp f₂ = g₂.comp φ₂)
    (f₃ : KChainMap A₁ A₃) (g₃ : KChainMap B₁ B₃) (h₃ : φ₃.comp f₃ = g₃.comp φ₁)
    (f₄ : KChainMap A₃ A₄) (g₄ : KChainMap B₃ B₄) (h₄ : φ₄.comp f₄ = g₄.comp φ₃)
    (hf : f₂.comp f₁ = f₄.comp f₃) (hg : g₂.comp g₁ = g₄.comp g₃) :
    (KComplex.fibMap f₂ g₂ h₂).comp (KComplex.fibMap f₁ g₁ h₁) =
      (KComplex.fibMap f₄ g₄ h₄).comp (KComplex.fibMap f₃ g₃ h₃) :=
  KChainMap.ext fun n ↦ LinearMap.ext fun x ↦ Prod.ext
    (LinearMap.congr_fun (congrArg (fun φ ↦ φ.f n) hf) x.1)
    (LinearMap.congr_fun (congrArg (fun φ ↦ φ.f (n - 1)) hg) x.2)

private theorem pullback_res {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY) {U U' : X.Opens} {T : Y.Opens}
    (hU : U' ≤ U) (h : T ≤ f ⁻¹ᵁ U') (p : ℕ) (x : deRhamSec sX U p) :
    deRhamMap (secPullback hf h) p (deRhamSecRes sX hU p x) =
      deRhamMap (secPullback hf (h.trans (f.preimage_mono hU))) p x := by
  have he := deRhamSecRes_secPullback hf hU (le_refl T) h
    (h.trans (f.preimage_mono hU)) p x
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using he.symm

private theorem res_pullback {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY) {U : X.Opens} {T T' : Y.Opens}
    (hT : T' ≤ T) (h : T ≤ f ⁻¹ᵁ U) (p : ℕ) (x : deRhamSec sX U p) :
    deRhamSecRes sY hT p (deRhamMap (secPullback hf h) p x) =
      deRhamMap (secPullback hf (hT.trans h)) p x := by
  have he := deRhamSecRes_secPullback hf (le_refl U) hT (hT.trans h) h p x
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using he

private theorem res_res_pullback {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY) {U : X.Opens} {T T' T'' : Y.Opens}
    (hT : T' ≤ T) (hT' : T'' ≤ T') (h : T ≤ f ⁻¹ᵁ U)
    (p : ℕ) (x : deRhamSec sX U p) :
    deRhamSecRes sY hT' p
        (deRhamSecRes sY hT p (deRhamMap (secPullback hf h) p x)) =
      deRhamMap (secPullback hf (hT'.trans (hT.trans h))) p x := by
  rw [res_pullback, res_pullback]

private theorem pullback_tuple_congr {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} (hf : f ≫ sX = sY) {k p q : ℕ} (A : Fin k → X.Opens)
    (x : cechObj sX A p q) {α β : Fin (q + 1) → Fin k} (he : α = β)
    {T : Y.Opens} (hα : T ≤ f ⁻¹ᵁ opensInter A α)
    (hβ : T ≤ f ⁻¹ᵁ opensInter A β) :
    deRhamMap (secPullback hf hα) p (x α) =
      deRhamMap (secPullback hf hβ) p (x β) := by
  subst β
  rfl

attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem deRhamMap_secPullback_id {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {U : X.Opens} (h : U ≤ (𝟙 X) ⁻¹ᵁ U) (p : ℕ)
    (x : deRhamSec s U p) :
    deRhamMap (secPullback (f := 𝟙 X) (sY := s) (Category.id_comp s) h) p x = x := by
  have h1 : secPullback (f := 𝟙 X) (sY := s) (Category.id_comp s) h = AlgHom.id K (Sec s U) := by
    apply AlgHom.ext
    intro a
    change (Scheme.Hom.appLE (𝟙 X) U U h).hom a = a
    simp only [Scheme.Hom.appLE]
    change (𝟙 _ ≫ X.presheaf.map (𝟙 (Opposite.op U))).hom a = a
    rw [Category.id_comp, CategoryTheory.Functor.map_id]
    rfl
  rw [h1, deRhamMap_id]
  rfl

attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem deRhamMap_secPullback_comp {X Y Z : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : Y ⟶ X} {g : Z ⟶ Y} {k : Z ⟶ X}
    (hf : f ≫ sX = sY) (hg : g ≫ sY = sZ) (hk : k ≫ sX = sZ) (hcomp : g ≫ f = k)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens}
    (hV : V ≤ f ⁻¹ᵁ U) (hW : W ≤ g ⁻¹ᵁ V) (hWk : W ≤ k ⁻¹ᵁ U)
    (p : ℕ) (x : deRhamSec sX U p) :
    deRhamMap (secPullback hg hW) p (deRhamMap (secPullback hf hV) p x) =
      deRhamMap (secPullback hk hWk) p x := by
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun φ ↦ deRhamMap φ p x)
  apply AlgHom.ext
  intro a
  change (f.appLE U V hV ≫ g.appLE V W hW).hom a = (k.appLE U W hWk).hom a
  rw [Scheme.Hom.appLE_comp_appLE]
  have haux : ∀ (φ₁ φ₂ : Z ⟶ X) (h : φ₁ = φ₂) (h₁ : W ≤ φ₁ ⁻¹ᵁ U) (h₂ : W ≤ φ₂ ⁻¹ᵁ U),
      (φ₁.appLE U W h₁).hom a = (φ₂.appLE U W h₂).hom a := by
    intro φ₁ φ₂ h h₁ h₂
    subst h
    rfl
  exact haux (g ≫ f) k hcomp _ _

end Helpers

/-! ## Section 2: Indexed outer pullback on the smart roof and augmentation fiber -/

section IndexedOuterFiber

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable {m k : ℕ} (V : Fin m → X.Opens) (W : Fin k → Y.Opens)
variable (ι : Fin k → Fin m) (hι : ∀ i, W i ≤ f ⁻¹ᵁ V (ι i))

/-- Indexed pullback of the unaugmented inner complex over actual opens. -/
private def indexedTailSectionsPullback :
    BicomplexSectionsPullback (f := f) (tailSections sX V) (tailSections sY W) where
  app {_ _} h := familyPullback hf (fixedFamily V _) (fixedFamily W _) ι
    (fun i _x hx ↦ ⟨h hx.1, hι i hx.2⟩)
  natural {_ _ _ _} hU hT h h' p q x :=
    (indexedAugSectionsPullback hf V W ι hι).natural hU hT h h' p (q + 1) x

variable (P : FinAffineCover X) (Q : FinAffineCover Y)
variable (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i))

private def indexedOuterTailPullback :
    KChainMap (outerTail sX V P.open_) (outerTail sY W Q.open_) :=
  ((indexedTailSectionsPullback hf V W ι hι).total.outer P.open_ Q.open_ τ hτ).totMap

private def indexedOuterAugPullback :
    KChainMap (outerAugComplex sX V P.open_) (outerAugComplex sY W Q.open_) :=
  ((indexedAugSectionsPullback hf V W ι hι).total.outer P.open_ Q.open_ τ hτ).totMap

private def indexedOuterTruncPullback :
    KChainMap (outerSmartTrunc sX V P.open_) (outerSmartTrunc sY W Q.open_) :=
  (((indexedAugSectionsPullback hf V W ι hι).trunc 3).total.outer P.open_ Q.open_ τ hτ).totMap

private theorem indexedOuterAugmentation_pullback :
    (outerAugmentation sY W Q.open_).comp (outerAmbientPullback hf P Q τ hτ) =
      (indexedOuterTailPullback hf V W ι hι P Q τ hτ).comp
        (outerAugmentation sX V P.open_) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext r b e α p q h β
    cases q with
    | zero =>
      have hp : p = r := by have := h.down; omega
      subst p
      change deRhamSecRes sY _ r (deRhamMap (secPullback hf _) r (x r b e (τ ∘ α))) =
        deRhamMap (secPullback hf _) r (deRhamSecRes sX _ r (x r b e (τ ∘ α)))
      exact deRhamSecRes_secPullback hf _ _ _ _ r _
    | succ q =>
      change 0 = deRhamMap (secPullback hf _) p 0
      exact (map_zero _).symm

/-- Indexed geometric pullback on augmentation fibers. -/
private def indexedOuterFiberPullback :
    KChainMap (KComplex.fib (outerAugmentation sX V P.open_))
      (KComplex.fib (outerAugmentation sY W Q.open_)) :=
  KComplex.fibMap (outerAmbientPullback hf P Q τ hτ)
    (indexedOuterTailPullback hf V W ι hι P Q τ hτ)
    (indexedOuterAugmentation_pullback hf V W ι hι P Q τ hτ)

private theorem smartIncl_indexedPullback :
    (indexedOuterAugPullback hf V W ι hι P Q τ hτ).comp (smartIncl sX V P.open_) =
      (smartIncl sY W Q.open_).comp (indexedOuterTruncPullback hf V W ι hι P Q τ hτ) :=
  KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat _ => LinearMap.ext fun _ ↦ rfl

attribute [local semireducible] KChainMap.mapH in
private theorem smartProj_indexedPullback :
    (indexedOuterRowPullback hf V W ι hι P Q τ hτ).comp (smartProj sX V P.open_) =
      (smartProj sY W Q.open_).comp (indexedOuterTruncPullback hf V W ι hι P Q τ hτ) :=
  KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat _ => LinearMap.ext fun x ↦ funext fun r ↦ funext fun b ↦
        funext fun e ↦ funext fun α ↦ funext fun p ↦ funext fun q ↦ funext fun h ↦
          LinearMap.congr_fun (congrArg (fun φ ↦ φ.f (q : ℤ))
            (smartProjection_natural
              ((indexedAugSectionsPullback hf V W ι hι).app
                (familyPullbackInter P.open_ Q.open_ τ hτ α)) 3 p))
            (x r b e (τ ∘ α) p q h)

private theorem outerRoofEquiv_indexedPullback
    (hP : OuterConcentrated sX V P.open_) (hQ : OuterConcentrated sY W Q.open_)
    (n : ℤ) (x : (outerAugComplex sX V P.open_).H n) :
    (indexedOuterRowPullback hf V W ι hι P Q τ hτ).mapH n (outerRoofEquiv sX V P.open_ hP n x) =
      outerRoofEquiv sY W Q.open_ hQ n ((indexedOuterAugPullback hf V W ι hι P Q τ hτ).mapH n x) := by
  obtain ⟨y, rfl⟩ := ((smartIncl_isQuasiIso sX V P.open_ hP) n).2 x
  exact (congrArg ((indexedOuterRowPullback hf V W ι hι P Q τ hτ).mapH n)
    (outerRoofEquiv_incl sX V P.open_ hP n y)).trans
      ((mapH_square _ _ _ _ (smartProj_indexedPullback hf V W ι hι P Q τ hτ) n y).trans
        ((outerRoofEquiv_incl sY W Q.open_ hQ n
          ((indexedOuterTruncPullback hf V W ι hι P Q τ hτ).mapH n y)).symm.trans
            (congrArg (outerRoofEquiv sY W Q.open_ hQ n)
              (mapH_square _ _ _ _
                (smartIncl_indexedPullback hf V W ι hι P Q τ hτ) n y).symm)))

private theorem tailExtract_indexedPullback (n : ℕ)
    (x : (outerAugBicomplex sX V P.open_).totObj (n + 1)) :
    tailExtract sY W Q.open_ n ((indexedOuterAugPullback hf V W ι hι P Q τ hτ).f (n + 1) x) =
      (indexedOuterTailPullback hf V W ι hι P Q τ hτ).f n
        (tailExtract sX V P.open_ n x) := by
  funext r b e α p q h β
  exact (map_zsmul (deRhamMap (secPullback hf _) p) ((-1 : ℤ) ^ r) _).symm

private theorem outerFiberComparison_indexedPullback :
    (outerFiberComparison sY W Q.open_).comp (indexedOuterAugPullback hf V W ι hι P Q τ hτ) =
      (indexedOuterFiberPullback hf V W ι hι P Q τ hτ).comp
        (outerFiberComparison sX V P.open_) := by
  apply KChainMap.ext
  intro z
  apply LinearMap.ext
  intro x
  cases z with
  | negSucc _ =>
    apply Prod.ext <;> exact Subsingleton.elim (α := PUnit) _ _
  | ofNat n =>
    cases n with
    | zero =>
      apply Prod.ext
      · rfl
      · exact Subsingleton.elim (α := PUnit) _ _
    | succ n =>
      apply Prod.ext
      · rfl
      · change (outerTail sY W Q.open_).objEq (natFiberPred n)
          (tailExtract sY W Q.open_ n
            ((indexedOuterAugPullback hf V W ι hι P Q τ hτ).f (n + 1) x)) =
          (indexedOuterTailPullback hf V W ι hι P Q τ hτ).f ((n + 1 : ℕ) - (1 : ℤ))
            ((outerTail sX V P.open_).objEq (natFiberPred n)
              (tailExtract sX V P.open_ n x))
        erw [KComplex.chainMap_objEq]
        exact congrArg ((outerTail sY W Q.open_).objEq (natFiberPred n))
          (tailExtract_indexedPullback hf V W ι hι P Q τ hτ n x)

/-- Naturality of `supportedRowFiberEquiv` under an arbitrary indexed pullback. -/
private theorem supportedRowFiberEquiv_indexedPullback
    (hP : OuterConcentrated sX V P.open_) (hQ : OuterConcentrated sY W Q.open_)
    (n : ℤ) (x : (outerSupportedRow sX V P.open_).H n) :
    (indexedOuterFiberPullback hf V W ι hι P Q τ hτ).mapH n
        (supportedRowFiberEquiv sX V P.open_ hP n x) =
      supportedRowFiberEquiv sY W Q.open_ hQ n
        ((indexedOuterRowPullback hf V W ι hι P Q τ hτ).mapH n x) := by
  have hi : (outerRoofEquiv sY W Q.open_ hQ n).symm
      ((indexedOuterRowPullback hf V W ι hι P Q τ hτ).mapH n x) =
      (indexedOuterAugPullback hf V W ι hι P Q τ hτ).mapH n
        ((outerRoofEquiv sX V P.open_ hP n).symm x) := by
    have ht := congrArg (outerRoofEquiv sY W Q.open_ hQ n).symm
      (outerRoofEquiv_indexedPullback hf V W ι hι P Q τ hτ hP hQ n
        ((outerRoofEquiv sX V P.open_ hP n).symm x))
    simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using ht
  have hn := LinearMap.congr_fun (congrArg (fun φ ↦ φ.mapH n)
    (outerFiberComparison_indexedPullback hf V W ι hι P Q τ hτ))
    ((outerRoofEquiv sX V P.open_ hP n).symm x)
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hn
  exact hn.symm.trans (congrArg ((outerFiberComparison sY W Q.open_).mapH n) hi.symm)

/-! ### Indexed prism naturality when `ρ ∘ ι = τ ∘ σ` -/

private theorem indexedVerticalAugmentation_pullback :
    (verticalAugmentation sY W Q.open_).comp (familyPullback hf V W ι hι).totMap =
      (indexedOuterTailPullback hf V W ι hι P Q τ hτ).comp
        (verticalAugmentation sX V P.open_) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext r b e α p a h β
    cases b with
    | zero =>
      have hr : r = n := by have := e.down; omega
      subst r
      change deRhamSecRes sY _ p (deRhamMap (secPullback hf _) p (x p a h (ι ∘ β))) =
        deRhamMap (secPullback hf _) p (deRhamSecRes sX _ p (x p a h (ι ∘ β)))
      exact deRhamSecRes_secPullback hf _ _ _ _ p _
    | succ b =>
      change 0 = deRhamMap (secPullback hf _) p 0
      exact (map_zero _).symm

variable (ρ : Fin m → Fin P.m) (hρ : ∀ i, V i ≤ P.open_ (ρ i))
variable (σ : Fin k → Fin Q.m) (hσ : ∀ i, W i ≤ Q.open_ (σ i))

private theorem indexedAmbientToComplement_pullback (hidx : ρ ∘ ι = τ ∘ σ) :
    (ambientToComplement sY W Q σ hσ).comp (outerAmbientPullback hf P Q τ hτ) =
      (familyPullback hf V W ι hι).totMap.comp
        (ambientToComplement sX V P ρ hρ) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q e β
    have hβ : (τ ∘ σ) ∘ β = (ρ ∘ ι) ∘ β := by rw [hidx]
    change deRhamSecRes sY _ p (deRhamMap (secPullback hf _) p (x p q e ((τ ∘ σ) ∘ β))) =
      deRhamMap (secPullback hf _) p (deRhamSecRes sX _ p (x p q e ((ρ ∘ ι) ∘ β)))
    exact (res_pullback hf _ _ p _).trans
      ((pullback_tuple_congr hf P.open_ (x p q e) hβ _ _).trans
        (pullback_res hf _ _ p _).symm)

private def indexedComplementFamilyFiberPullback (hidx : ρ ∘ ι = τ ∘ σ) :
    KChainMap (KComplex.fib (ambientToComplement sX V P ρ hρ))
      (KComplex.fib (ambientToComplement sY W Q σ hσ)) :=
  KComplex.fibMap (outerAmbientPullback hf P Q τ hτ)
    (familyPullback hf V W ι hι).totMap
    (indexedAmbientToComplement_pullback hf V W ι hι P Q τ hτ ρ hρ σ hσ hidx)

private theorem indexedDoubleCechPrismHomotopy_pullback (hidx : ρ ∘ ι = τ ∘ σ) (n : ℤ)
    (x : ((ambientSections sX).outer P.open_).tot.obj n) :
    (indexedOuterTailPullback hf V W ι hι P Q τ hτ).f (n - 1)
        ((doubleCechPrismHomotopy sX V P ρ hρ).h n x) =
      (doubleCechPrismHomotopy sY W Q σ hσ).h n
        ((outerAmbientPullback hf P Q τ hτ).f n x) := by
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      dsimp only [doubleCechPrismHomotopy, LinearMap.comp_apply]
      simp only [refinementHomotopy]
      erw [chainMap_objEq, chainMap_objEq, chainMap_objEq]
      apply congrArg ((outerTail sY W Q.open_).objEq _)
      funext r b e α p a h β
      change deRhamMap (secPullback hf _) p
          (deRhamSecRes sX _ p ((-1 : ℤ) ^ (p + b * a + b) •
            deRhamSecRes sX _ p (x p (b + a + 1) _ _))) =
        deRhamSecRes sY _ p ((-1 : ℤ) ^ (p + b * a + b) •
          deRhamSecRes sY _ p (deRhamMap (secPullback hf _) p
            (x p (b + a + 1) _ _)))
      simp only [map_zsmul]
      apply congrArg (fun z ↦ (-1 : ℤ) ^ (p + b * a + b) • z)
      simp only [Function.id_comp]
      refine (pullback_res hf _ _ p _).trans ?_
      refine (pullback_res hf _ _ p _).trans ?_
      symm
      refine (res_res_pullback hf _ _ _ p _).trans ?_
      apply pullback_tuple_congr hf P.open_ (x p (b + a + 1) _)
      funext i
      change τ (if hi : i.val < b + 1 then α ⟨i.val, hi⟩
          else σ (β ⟨i.val - (b + 1), by omega⟩)) =
        (if hi : i.val < b + 1 then τ (α ⟨i.val, hi⟩)
          else ρ (ι (β ⟨i.val - (b + 1), by omega⟩)))
      split_ifs with hi
      · rfl
      · exact (congrFun hidx (β ⟨i.val - (b + 1), by omega⟩)).symm

private theorem indexedAugmentationPrismComparison_pullback [X.IsSeparated] [Y.IsSeparated]
    (hidx : ρ ∘ ι = τ ∘ σ) :
    (augmentationPrismComparison sY W Q σ hσ).comp
        (indexedComplementFamilyFiberPullback hf V W ι hι P Q τ hτ ρ hρ σ hσ hidx) =
      (indexedOuterFiberPullback hf V W ι hι P Q τ hτ).comp
        (augmentationPrismComparison sX V P ρ hρ) := by
  apply fiberComparisonOfHomotopy_natural
  · exact indexedVerticalAugmentation_pullback hf V W ι hι P Q τ hτ
  · exact indexedDoubleCechPrismHomotopy_pullback hf V W ι hι P Q τ hτ ρ hρ σ hσ hidx

private theorem indexedAugmentationPrismInverse_pullback [X.IsSeparated] [Y.IsSeparated]
    (hidx : ρ ∘ ι = τ ∘ σ)
    (hVX : ∀ i, IsAffineOpen (V i)) (hWY : ∀ i, IsAffineOpen (W i))
    (n : ℤ) (x : (KComplex.fib (outerAugmentation sX V P.open_)).H n) :
    ((augmentationPrismComparison_isQuasiIso sY W hWY Q σ hσ).equiv n).symm
        ((indexedOuterFiberPullback hf V W ι hι P Q τ hτ).mapH n x) =
      (indexedComplementFamilyFiberPullback hf V W ι hι P Q τ hτ ρ hρ σ hσ hidx).mapH n
        (((augmentationPrismComparison_isQuasiIso sX V hVX P ρ hρ).equiv n).symm x) := by
  apply ((augmentationPrismComparison_isQuasiIso sY W hWY Q σ hσ).equiv n).injective
  rw [LinearEquiv.apply_symm_apply]
  have hn := LinearMap.congr_fun (congrArg (fun φ ↦ φ.mapH n)
    (indexedAugmentationPrismComparison_pullback hf V W ι hι P Q τ hτ ρ hρ σ hσ hidx))
    (((augmentationPrismComparison_isQuasiIso sX V hVX P ρ hρ).equiv n).symm x)
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hn
  change (augmentationPrismComparison sY W Q σ hσ).mapH n
      ((indexedComplementFamilyFiberPullback hf V W ι hι P Q τ hτ ρ hρ σ hσ hidx).mapH n
        (((augmentationPrismComparison_isQuasiIso sX V hVX P ρ hρ).equiv n).symm x)) =
    (indexedOuterFiberPullback hf V W ι hι P Q τ hτ).mapH n
      (((augmentationPrismComparison_isQuasiIso sX V hVX P ρ hρ).equiv n)
        (((augmentationPrismComparison_isQuasiIso sX V hVX P ρ hρ).equiv n).symm x)) at hn
  rw [LinearEquiv.apply_symm_apply] at hn
  exact hn.symm

end IndexedOuterFiber

/-! ### Composition of `indexedOuterFiberPullback` -/

section IndexedFiberComp

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)

private theorem indexedOuterFiberPullback_comp_left_id
    {m m' k : ℕ} (V : Fin m → X.Opens) (V' : Fin m' → X.Opens) (W : Fin k → Y.Opens)
    (π₂ : Fin m' → Fin m) (hπ₂ : ∀ i, V' i ≤ (𝟙 X) ⁻¹ᵁ V (π₂ i))
    (ι' : Fin k → Fin m') (hι' : ∀ i, W i ≤ f ⁻¹ᵁ V' (ι' i))
    (ι : Fin k → Fin m) (hι : ∀ i, W i ≤ f ⁻¹ᵁ V (ι i))
    (hcomp : π₂ ∘ ι' = ι)
    (P : FinAffineCover X) (Q : FinAffineCover Y)
    (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i)) :
    (indexedOuterFiberPullback hf V' W ι' hι' P Q τ hτ).comp
        (indexedOuterFiberPullback (Category.id_comp sX) V V' π₂ hπ₂ P P id (fun _ ↦ le_rfl)) =
      indexedOuterFiberPullback hf V W ι hι P Q τ hτ := by
  refine fibMap_comp _ _ _ _ _ _ _ _ _ ?_ ?_
  · apply KChainMap.ext
    intro z
    cases z with
    | negSucc _ => rfl
    | ofNat n =>
      apply LinearMap.ext
      intro x
      funext p q e α
      exact deRhamMap_secPullback_comp (Category.id_comp sX) hf hf (Category.comp_id f) _ _ _ p _
  · apply KChainMap.ext
    intro z
    cases z with
    | negSucc _ => rfl
    | ofNat n =>
      apply LinearMap.ext
      intro x
      funext r b e α p a h β
      have hβ : π₂ ∘ (ι' ∘ β) = ι ∘ β := by rw [← Function.comp_assoc, hcomp]
      change deRhamMap (secPullback hf _) p
          (deRhamMap (secPullback (f := 𝟙 X) (Category.id_comp sX) _) p
            (x r b e (τ ∘ α) p a h (π₂ ∘ (ι' ∘ β)))) =
        deRhamMap (secPullback hf _) p (x r b e (τ ∘ α) p a h (ι ∘ β))
      refine (deRhamMap_secPullback_comp (Category.id_comp sX) hf hf (Category.comp_id f) _ _
        (familyPullbackInter (fixedFamily V (opensInter P.open_ (τ ∘ α)))
          (fixedFamily W (opensInter Q.open_ α)) ι
          (fun i _y hy ↦ ⟨familyPullbackInter P.open_ Q.open_ τ hτ α hy.1, hι i hy.2⟩) β |>
            fun h' ↦ by rw [← hβ] at h'; exact h') p _).trans ?_
      exact pullback_tuple_congr hf (fixedFamily V (opensInter P.open_ (τ ∘ α)))
        (x r b e (τ ∘ α) p a h) hβ _ _

end IndexedFiberComp

/-! ## Section 3: Independence of `augmentationFiberToSupportEquiv` from the refinement index `ρ` -/

section PrismIndexIndependence

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
variable {m : ℕ} (V : Fin m → X.Opens)
variable (hVle : ∀ i, V i ≤ U) (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
variable (P : FinAffineCover X)

private theorem outerAmbientPullback_id_comp_eq_id (Q : FinAffineCover X)
    (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ (𝟙 X) ⁻¹ᵁ P.open_ (τ i))
    (Δ : Fin P.m → Fin Q.m) (hΔ : ∀ i, P.open_ i ≤ (𝟙 X) ⁻¹ᵁ Q.open_ (Δ i))
    (hcomp : τ ∘ Δ = id) :
    (outerAmbientPullback (Category.id_comp s) Q P Δ hΔ).comp
        (outerAmbientPullback (Category.id_comp s) P Q τ hτ) =
      KChainMap.id ((ambientSections s).outer P.open_).tot := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q e α
    have hα : τ ∘ (Δ ∘ α) = α := by rw [← Function.comp_assoc, hcomp]; rfl
    change deRhamMap (secPullback (f := 𝟙 X) (Category.id_comp s) _) p
        (deRhamMap (secPullback (f := 𝟙 X) (Category.id_comp s) _) p
          (x p q e (τ ∘ (Δ ∘ α)))) = x p q e α
    refine (deRhamMap_secPullback_comp (Category.id_comp s) (Category.id_comp s)
      (Category.id_comp s) (Category.id_comp (𝟙 X)) _ _
      (by rw [hα]; exact le_rfl) p _).trans ?_
    exact (pullback_tuple_congr (Category.id_comp s) P.open_ (x p q e) hα _ le_rfl).trans
      (deRhamMap_secPullback_id s le_rfl p (x p q e α))

private theorem outerTailPullback_id_comp_eq_id (Q : FinAffineCover X)
    (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ (𝟙 X) ⁻¹ᵁ P.open_ (τ i))
    (Δ : Fin P.m → Fin Q.m) (hΔ : ∀ i, P.open_ i ≤ (𝟙 X) ⁻¹ᵁ Q.open_ (Δ i))
    (hcomp : τ ∘ Δ = id) :
    (outerTailPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) Q P Δ hΔ).comp
        (outerTailPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) P Q τ hτ) =
      KChainMap.id (outerTail s V P.open_) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext r b e α p a h β
    have hα : τ ∘ (Δ ∘ α) = α := by rw [← Function.comp_assoc, hcomp]; rfl
    have hle : opensInter (fixedFamily V (opensInter P.open_ α)) β ≤
        (𝟙 X) ⁻¹ᵁ opensInter (fixedFamily V (opensInter P.open_ (τ ∘ (Δ ∘ α)))) β := by
      rw [hα]; exact le_rfl
    change deRhamMap (secPullback (f := 𝟙 X) (Category.id_comp s) _) p
        (deRhamMap (secPullback (f := 𝟙 X) (Category.id_comp s) _) p
          (x r b e (τ ∘ (Δ ∘ α)) p a h β)) = x r b e α p a h β
    refine (deRhamMap_secPullback_comp (Category.id_comp s) (Category.id_comp s)
      (Category.id_comp s) (Category.id_comp (𝟙 X)) _ _ hle p _).trans ?_
    have hswap : ∀ (γ : Fin (b + 1) → Fin P.m) (hγ : γ = α)
        (h1 : opensInter (fixedFamily V (opensInter P.open_ α)) β ≤
          (𝟙 X) ⁻¹ᵁ opensInter (fixedFamily V (opensInter P.open_ γ)) β),
        deRhamMap (secPullback (f := 𝟙 X) (Category.id_comp s) h1) p (x r b e γ p a h β) =
          x r b e α p a h β := by
      intro γ hγ h1
      subst hγ
      exact deRhamMap_secPullback_id s h1 p (x r b e γ p a h β)
    exact hswap _ hα hle

private theorem outerFiberPullback_id_comp_eq_id (Q : FinAffineCover X)
    (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ (𝟙 X) ⁻¹ᵁ P.open_ (τ i))
    (Δ : Fin P.m → Fin Q.m) (hΔ : ∀ i, P.open_ i ≤ (𝟙 X) ⁻¹ᵁ Q.open_ (Δ i))
    (hcomp : τ ∘ Δ = id) :
    (outerFiberPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) Q P Δ hΔ).comp
        (outerFiberPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) P Q τ hτ) =
      KChainMap.id (KComplex.fib (outerAugmentation s V P.open_)) :=
  (fibMap_comp _ _
    (outerAugmentation_pullback (Category.id_comp s) V V (fun _ ↦ le_rfl) P Q τ hτ)
    _ _
    (outerAugmentation_pullback (Category.id_comp s) V V (fun _ ↦ le_rfl) Q P Δ hΔ)
    (KChainMap.id _) (KChainMap.id _)
    ((KChainMap.comp_id _).trans (KChainMap.id_comp _).symm)
    (outerAmbientPullback_id_comp_eq_id s P Q τ hτ Δ hΔ hcomp)
    (outerTailPullback_id_comp_eq_id s V P Q τ hτ Δ hΔ hcomp)).trans
    (fibMap_id _ _)

private theorem familyPullback_id_eq_id :
    (familyPullback (Category.id_comp s) V V id (fun _ ↦ le_rfl)).totMap =
      KChainMap.id (familyBicomplex s V).tot := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q e α
    exact deRhamMap_secPullback_id s _ p (x p q e α)

private theorem outerAmbientPullback_id_isQuasiIso [X.IsSeparated] (Q : FinAffineCover X)
    (Δ : Fin P.m → Fin Q.m) (hΔ : ∀ i, P.open_ i ≤ (𝟙 X) ⁻¹ᵁ Q.open_ (Δ i)) :
    (outerAmbientPullback (Category.id_comp s) Q P Δ hΔ).IsQuasiIso := by
  have hsq : (ambientCoverComparison s P).totMap.comp
        (outerAmbientPullback (Category.id_comp s) Q P Δ hΔ) =
      (refinementMap s Q P Δ hΔ).comp (ambientCoverComparison s Q).totMap :=
    KChainMap.ext fun z ↦ match z with
      | .negSucc _ => rfl
      | .ofNat _ => LinearMap.ext fun _ ↦ rfl
  intro n
  have hL := (ambientCoverComparison_isQuasiIso s P) n
  have hR := ((refinementMap_isQuasiIso s Q P Δ hΔ) n).comp ((ambientCoverComparison_isQuasiIso s Q) n)
  have hcomp : ⇑((ambientCoverComparison s P).totMap.mapH n) ∘
      ⇑((outerAmbientPullback (Category.id_comp s) Q P Δ hΔ).mapH n) =
      ⇑((refinementMap s Q P Δ hΔ).mapH n) ∘ ⇑((ambientCoverComparison s Q).totMap.mapH n) :=
    funext fun x ↦ mapH_square _ _ _ _ hsq n x
  exact (Function.Bijective.of_comp_iff' hL _).mp (hcomp ▸ hR)

include hV in
private theorem outerTailPullback_id_isQuasiIso [X.IsSeparated] (Q : FinAffineCover X)
    (Δ : Fin P.m → Fin Q.m) (hΔ : ∀ i, P.open_ i ≤ (𝟙 X) ⁻¹ᵁ Q.open_ (Δ i)) :
    (outerTailPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) Q P Δ hΔ).IsQuasiIso := by
  have hsq := verticalAugmentation_pullback (Category.id_comp s) V V (fun _ ↦ le_rfl) Q P Δ hΔ
  rw [familyPullback_id_eq_id s V, KChainMap.comp_id] at hsq
  intro n
  have hQ := (verticalAugmentation_isQuasiIso s V hV Q) n
  have hP := (verticalAugmentation_isQuasiIso s V hV P) n
  have hcomp : ⇑((outerTailPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) Q P Δ hΔ).mapH n) ∘
      ⇑((verticalAugmentation s V Q.open_).mapH n) = ⇑((verticalAugmentation s V P.open_).mapH n) :=
    funext fun x ↦ mapH_triangle _ _ _ hsq.symm n x
  exact (Function.Bijective.of_comp_iff _ hQ).mp (hcomp ▸ hP)

include hV in
private theorem outerFiberPullback_id_isQuasiIso [X.IsSeparated] (Q : FinAffineCover X)
    (Δ : Fin P.m → Fin Q.m) (hΔ : ∀ i, P.open_ i ≤ (𝟙 X) ⁻¹ᵁ Q.open_ (Δ i)) :
    (outerFiberPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) Q P Δ hΔ).IsQuasiIso :=
  KComplex.fibMap_isQuasiIso _ _
    (outerAugmentation_pullback (Category.id_comp s) V V (fun _ ↦ le_rfl) Q P Δ hΔ)
    (outerAmbientPullback_id_isQuasiIso s P Q Δ hΔ)
    (outerTailPullback_id_isQuasiIso s V hV P Q Δ hΔ)

private theorem supportPullbackOfFamilies_id_eq_id [X.IsSeparated] (Q : FinAffineCover X)
    (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ (𝟙 X) ⁻¹ᵁ P.open_ (τ i))
    (σ : Fin m → Fin Q.m) (hσ : ∀ i, V i ≤ Q.open_ (σ i))
    (hρ : ∀ i, V i ≤ P.open_ (τ (σ i)))
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (n : ℤ) (y : H_dR_support (j := U.ι) (sX := s) rfl hX hU n) :
    supportPullbackOfFamilies (Category.id_comp s) V V (fun _ ↦ le_rfl) P Q τ hτ σ hσ hρ
      U U hV hV hVle hVle hcov hcov hX hU hX hU n y = y := by
  have hU_id : U ≤ (𝟙 X) ⁻¹ᵁ U := le_rfl
  rw [supportPullbackOfFamilies_eq_supportMapOfCovers (Category.id_comp s) V V (fun _ ↦ le_rfl)
    P Q τ hτ σ hσ hρ U U hU_id hV hV hVle hVle hcov hcov hX hU hX hU n y]
  let g : U.toScheme ⟶ U.toScheme := Scheme.Hom.resLE (𝟙 X) U U hU_id
  have hg_ι : g ≫ U.ι = U.ι := by
    change Scheme.Hom.resLE (𝟙 X) U U hU_id ≫ U.ι = U.ι
    rw [Scheme.Hom.resLE_comp_ι, Category.comp_id]
  have hres : g = 𝟙 U.toScheme := by
    apply (cancel_mono U.ι).mp
    rw [hg_ι, Category.id_comp]
  let CU := complementCover U V hVle hV hcov
  have hg_s : g ≫ (U.ι ≫ s) = U.ι ≫ s := by
    rw [← Category.assoc, hg_ι]
  have hg_le : ∀ i, CU.open_ i ≤ g ⁻¹ᵁ CU.open_ i := fun i z hz ↦ by
    change U.ι (g z) ∈ V i
    rw [← Scheme.Hom.comp_apply, hg_ι]
    exact hz
  have hg_eq : pullbackChainMap hg_s CU CU id hg_le =
      refinementMap (U.ι ≫ s) CU CU id (fun _ ↦ le_rfl) := by
    have haux : ∀ (g' : U.toScheme ⟶ U.toScheme) (hg' : g' = 𝟙 U.toScheme)
        (hgs : g' ≫ (U.ι ≫ s) = U.ι ≫ s)
        (h1 : ∀ i, CU.open_ i ≤ g' ⁻¹ᵁ CU.open_ i),
        pullbackChainMap hgs CU CU id h1 = refinementMap (U.ι ≫ s) CU CU id (fun _ ↦ le_rfl) := by
      intro g' hg' hgs h1
      subst hg'
      rfl
    exact haux g hres hg_s hg_le
  have hsq' : (pullbackChainMap (f := U.ι) (sY := s) rfl CU Q σ (fun i ↦ U.ι.preimage_mono (hσ i))).comp
        (refinementMap s P Q τ hτ) =
      (refinementMap (U.ι ≫ s) CU CU id (fun _ ↦ le_rfl)).comp
        (pullbackChainMap (f := U.ι) (sY := s) rfl CU P (τ ∘ σ) (fun i ↦ U.ι.preimage_mono (hρ i))) :=
    pullbackChainMap_square (Category.id_comp s) rfl rfl (Category.id_comp (U.ι ≫ s))
      (by simp) P Q CU CU τ hτ (τ ∘ σ) (fun i ↦ U.ι.preimage_mono (hρ i))
      σ (fun i ↦ U.ι.preimage_mono (hσ i)) id (fun _ ↦ le_rfl) rfl
  have hfib_eq : KComplex.fibMap (pullbackChainMap (Category.id_comp s) Q P τ hτ)
        (pullbackChainMap hg_s CU CU id hg_le)
        (pullbackChainMap_square (Category.id_comp s) rfl rfl hg_s
          (Scheme.Hom.resLE_comp_ι (𝟙 X) hU_id).symm P Q CU CU τ hτ
          (τ ∘ σ) (fun i ↦ U.ι.preimage_mono (hρ i))
          σ (fun i ↦ U.ι.preimage_mono (hσ i)) id hg_le rfl) =
      KComplex.fibMap (refinementMap s P Q τ hτ)
        (refinementMap (U.ι ≫ s) CU CU id (fun _ ↦ le_rfl)) hsq' := by
    have haux : ∀ (φ₁ φ₂ : KChainMap (cechDeRhamComplex (U.ι ≫ s) CU) (cechDeRhamComplex (U.ι ≫ s) CU))
        (hφ : φ₁ = φ₂) (h1 : (pullbackChainMap (f := U.ι) (sY := s) rfl CU Q σ
          (fun i ↦ U.ι.preimage_mono (hσ i))).comp (refinementMap s P Q τ hτ) =
            φ₁.comp (pullbackChainMap (f := U.ι) (sY := s) rfl CU P (τ ∘ σ)
              (fun i ↦ U.ι.preimage_mono (hρ i))))
        (h2 : (pullbackChainMap (f := U.ι) (sY := s) rfl CU Q σ
          (fun i ↦ U.ι.preimage_mono (hσ i))).comp (refinementMap s P Q τ hτ) =
            φ₂.comp (pullbackChainMap (f := U.ι) (sY := s) rfl CU P (τ ∘ σ)
              (fun i ↦ U.ι.preimage_mono (hρ i)))),
        KComplex.fibMap (refinementMap s P Q τ hτ) φ₁ h1 =
          KComplex.fibMap (refinementMap s P Q τ hτ) φ₂ h2 := by
      intro φ₁ φ₂ hφ h1 h2
      subst hφ
      rfl
    exact haux _ _ hg_eq _ hsq'
  change H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU Q CU σ
      (fun i ↦ U.ι.preimage_mono (hσ i)) n
      ((KComplex.fibMap (pullbackChainMap (Category.id_comp s) Q P τ hτ)
        (pullbackChainMap hg_s CU CU id hg_le) _).mapH n
        ((H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU P CU (τ ∘ σ)
          (fun i ↦ U.ι.preimage_mono (hρ i)) n).symm y)) = y
  rw [hfib_eq, H_dR_support_equiv_refinement (j := U.ι) (sX := s) rfl hX hU P Q CU CU
    (τ ∘ σ) (fun i ↦ U.ι.preimage_mono (hρ i)) σ (fun i ↦ U.ι.preimage_mono (hσ i))
    τ hτ id (fun _ ↦ le_rfl) rfl hsq' n _]
  exact LinearEquiv.apply_symm_apply _ y

private theorem augmentationFiberToSupportEquiv_congr_idx [X.IsSeparated]
    {ρ ρ' : Fin m → Fin P.m} (h : ρ = ρ')
    (hρ : ∀ i, V i ≤ P.open_ (ρ i)) (hρ' : ∀ i, V i ≤ P.open_ (ρ' i))
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)) (n : ℤ)
    (x : (KComplex.fib (outerAugmentation s V P.open_)).H n) :
    augmentationFiberToSupportEquiv s U V hVle hV hcov P ρ hρ hX hU n x =
      augmentationFiberToSupportEquiv s U V hVle hV hcov P ρ' hρ' hX hU n x := by
  subst h
  rfl

/-- `augmentationFiberToSupportEquiv` does not depend on the choice of refinement index `ρ : V → P`. -/
theorem augmentationFiberToSupportEquiv_index_independent [X.IsSeparated]
    (ρ₁ ρ₂ : Fin m → Fin P.m)
    (hρ₁ : ∀ i, V i ≤ P.open_ (ρ₁ i)) (hρ₂ : ∀ i, V i ≤ P.open_ (ρ₂ i))
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (n : ℤ) (x : (KComplex.fib (outerAugmentation s V P.open_)).H n) :
    augmentationFiberToSupportEquiv s U V hVle hV hcov P ρ₁ hρ₁ hX hU n x =
      augmentationFiberToSupportEquiv s U V hVle hV hcov P ρ₂ hρ₂ hX hU n x := by
  let P₂ := P.interCover P
  let πL := P.interCoverLeft P
  let hπL : ∀ i, P₂.open_ i ≤ (𝟙 X) ⁻¹ᵁ P.open_ (πL i) := P.interCoverLeft_le P
  let πR := P.interCoverRight P
  let hπR : ∀ i, P₂.open_ i ≤ (𝟙 X) ⁻¹ᵁ P.open_ (πR i) := P.interCoverRight_le P
  let ρ₁₂ : Fin m → Fin P₂.m := fun i ↦ finProdFinEquiv (ρ₁ i, ρ₂ i)
  have hρ₁₂ : ∀ i, V i ≤ P₂.open_ (ρ₁₂ i) := fun i ↦ by
    dsimp only [P₂, ρ₁₂, FinAffineCover.interCover]
    rw [Equiv.symm_apply_apply]
    exact le_inf (hρ₁ i) (hρ₂ i)
  have hL_idx : πL ∘ ρ₁₂ = ρ₁ := by
    funext i
    exact congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv (ρ₁ i, ρ₂ i))
  have hR_idx : πR ∘ ρ₁₂ = ρ₂ := by
    funext i
    exact congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv (ρ₁ i, ρ₂ i))
  have hρ₁' : ∀ i, V i ≤ P.open_ ((πL ∘ ρ₁₂) i) := fun i ↦ by rw [hL_idx]; exact hρ₁ i
  have hρ₂' : ∀ i, V i ≤ P.open_ ((πR ∘ ρ₁₂) i) := fun i ↦ by rw [hR_idx]; exact hρ₂ i
  have h1 : augmentationFiberToSupportEquiv s U V hVle hV hcov P ρ₁ hρ₁ hX hU n x =
      augmentationFiberToSupportEquiv s U V hVle hV hcov P₂ ρ₁₂ hρ₁₂ hX hU n
        ((outerFiberPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) P P₂ πL hπL).mapH n x) := by
    rw [augmentationFiberToSupportEquiv_congr_idx s U V hVle hV hcov P hL_idx.symm hρ₁ hρ₁' hX hU n x]
    exact (supportPullbackOfFamilies_id_eq_id s U V hVle hV hcov P P₂ πL hπL ρ₁₂ hρ₁₂ hρ₁' hX hU n _).symm.trans
      (augmentationFiberToSupportEquiv_pullback (Category.id_comp s) V V (fun _ ↦ le_rfl)
        P P₂ πL hπL ρ₁₂ hρ₁₂ hρ₁' U U hV hV hVle hVle hcov hcov hX hU hX hU n x)
  have h2 : augmentationFiberToSupportEquiv s U V hVle hV hcov P ρ₂ hρ₂ hX hU n x =
      augmentationFiberToSupportEquiv s U V hVle hV hcov P₂ ρ₁₂ hρ₁₂ hX hU n
        ((outerFiberPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) P P₂ πR hπR).mapH n x) := by
    rw [augmentationFiberToSupportEquiv_congr_idx s U V hVle hV hcov P hR_idx.symm hρ₂ hρ₂' hX hU n x]
    exact (supportPullbackOfFamilies_id_eq_id s U V hVle hV hcov P P₂ πR hπR ρ₁₂ hρ₁₂ hρ₂' hX hU n _).symm.trans
      (augmentationFiberToSupportEquiv_pullback (Category.id_comp s) V V (fun _ ↦ le_rfl)
        P P₂ πR hπR ρ₁₂ hρ₁₂ hρ₂' U U hV hV hVle hVle hcov hcov hX hU hX hU n x)
  let Δ : Fin P.m → Fin P₂.m := fun a ↦ finProdFinEquiv (a, a)
  have hΔ : ∀ a, P.open_ a ≤ (𝟙 X) ⁻¹ᵁ P₂.open_ (Δ a) := fun a ↦ by
    dsimp only [P₂, Δ, FinAffineCover.interCover]
    rw [Equiv.symm_apply_apply]
    exact le_inf le_rfl le_rfl
  have hπLΔ : πL ∘ Δ = id := by
    funext a
    exact congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv (a, a))
  have hπRΔ : πR ∘ Δ = id := by
    funext a
    exact congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv (a, a))
  let d := outerFiberPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) P₂ P Δ hΔ
  have hd_inj : Function.Injective (d.mapH n) :=
    (outerFiberPullback_id_isQuasiIso s V hV P P₂ Δ hΔ n).1
  have hL_ret : d.mapH n
      ((outerFiberPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) P P₂ πL hπL).mapH n x) = x := by
    refine (mapH_triangle _ d (KChainMap.id _)
      (outerFiberPullback_id_comp_eq_id s V P P₂ πL hπL Δ hΔ hπLΔ) n x).trans ?_
    rw [KChainMap.mapH_id]
    rfl
  have hR_ret : d.mapH n
      ((outerFiberPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) P P₂ πR hπR).mapH n x) = x := by
    refine (mapH_triangle _ d (KChainMap.id _)
      (outerFiberPullback_id_comp_eq_id s V P P₂ πR hπR Δ hΔ hπRΔ) n x).trans ?_
    rw [KChainMap.mapH_id]
    rfl
  have heq : (outerFiberPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) P P₂ πL hπL).mapH n x =
      (outerFiberPullback (Category.id_comp s) V V (fun _ ↦ le_rfl) P P₂ πR hπR).mapH n x :=
    hd_inj (hL_ret.trans hR_ret.symm)
  exact h1.trans ((congrArg _ heq).trans h2.symm)

end PrismIndexIndependence

/-! ## Section 4: Concrete geometry of the union vertex and sealing `UnionTransportComparison` -/

section UnionSeal

attribute [local implicit_reducible] concreteCoverSystem concreteComplementCoverSystem
attribute [local implicit_reducible] concreteSupportInclusion projectionOpenHom projectionVertex
attribute [local implicit_reducible] vertexOpen AffineOpenCoverSystem.complementSystem
attribute [local implicit_reducible] AffineOpenCoverSystem.cover
attribute [local implicit_reducible] concreteVertexOpen concreteMVVertex concreteOuterMVDiagram
attribute [local implicit_reducible] concreteVertexCover FinAffineCover.ofOpensFamily

/-- The product inner family `P.open_ p ⊓ CW.toAmbient b` on `ambientXL`. -/
private def prodInnerFamily (r : Fin (curveCover.m * CW.m)) : ambientXL.Opens :=
  curveCover.open_ (finProdFinEquiv.symm r).1 ⊓ CW.toAmbient (finProdFinEquiv.symm r).2

private theorem prodInnerFamily_le (r : Fin (curveCover.m * CW.m)) :
    prodInnerFamily r ≤ U_C :=
  inf_le_right.trans (CW.toAmbient_le _)

private theorem prodInnerFamily_isAffine (r : Fin (curveCover.m * CW.m)) :
    IsAffineOpen (prodInnerFamily r) :=
  (curveCover.isAffine _).inf (CW.toAmbient_isAffine _)

private theorem prodInnerFamily_covers : ⨆ r, prodInnerFamily r = U_C := by
  apply le_antisymm
  · exact iSup_le prodInnerFamily_le
  · intro x hx
    have hxP : x ∈ ⨆ p, curveCover.open_ p := by rw [curveCover.covers]; trivial
    have hxC : x ∈ ⨆ b, CW.toAmbient b := by rw [CW.toAmbient_iSup]; exact hx
    rcases (Opens.mem_iSup).mp hxP with ⟨p, hp⟩
    rcases (Opens.mem_iSup).mp hxC with ⟨b, hb⟩
    refine (Opens.mem_iSup).mpr ⟨finProdFinEquiv (p, b), ?_⟩
    dsimp only [prodInnerFamily]
    rw [Equiv.symm_apply_apply]
    exact ⟨hp, hb⟩

/-- First refinement index `prodInnerFamily → curveCover`: projection onto the `curveCover` factor. -/
private def prodIdx1 (r : Fin (curveCover.m * CW.m)) : Fin curveCover.m :=
  (finProdFinEquiv.symm r).1

private theorem prodIdx1_le (r : Fin (curveCover.m * CW.m)) :
    prodInnerFamily r ≤ curveCover.open_ (prodIdx1 r) := inf_le_left

/-- Projection `prodInnerFamily → CW.toAmbient` onto the complement factor. -/
private def prodProj2 (r : Fin (curveCover.m * CW.m)) : Fin CW.m :=
  (finProdFinEquiv.symm r).2

private theorem prodProj2_le (r : Fin (curveCover.m * CW.m)) :
    prodInnerFamily r ≤ (𝟙 ambientXL) ⁻¹ᵁ CW.toAmbient (prodProj2 r) := inf_le_right

/-- Second refinement index `prodInnerFamily → curveCover`: `curveRefinementIndex ∘ prodProj2`. -/
private def prodIdx2 (r : Fin (curveCover.m * CW.m)) : Fin curveCover.m :=
  curveRefinementIndex (prodProj2 r)

private theorem prodIdx2_le (r : Fin (curveCover.m * CW.m)) :
    prodInnerFamily r ≤ curveCover.open_ (prodIdx2 r) :=
  inf_le_right.trans (curveRefinementIndex_le _)

/-- Lift of `vertexInnerIndex` through `prodInnerFamily`, retaining `curveUnionIndex ∘ concreteComplementIndex`. -/
private def unionProdIndex (j : Fin (coverSize * CW.m)) : Fin (curveCover.m * CW.m) :=
  finProdFinEquiv (curveUnionIndex (concreteComplementIndex j), vertexInnerIndex j)

private theorem unionOuter_le (i : Fin coverSize) :
    (concreteVertexCover .union).open_ i ≤
      (concreteVertexOpen .union).ι ⁻¹ᵁ curveCover.open_ (curveUnionIndex i) := by
  intro x hx
  exact hx.2.2

private theorem unionInner_le (j : Fin (coverSize * CW.m)) :
    concreteVertexComplement .union j ≤
      (concreteVertexOpen .union).ι ⁻¹ᵁ CW.toAmbient (vertexInnerIndex j) := fun _ hx ↦ hx.2

private theorem unionProdIndex_le (j : Fin (coverSize * CW.m)) :
    concreteVertexComplement .union j ≤
      (concreteVertexOpen .union).ι ⁻¹ᵁ prodInnerFamily (unionProdIndex j) := by
  intro x hx
  dsimp only [prodInnerFamily, unionProdIndex]
  rw [Equiv.symm_apply_apply]
  exact ⟨unionOuter_le (concreteComplementIndex j) (concreteVertexComplement_refines .union j hx),
    unionInner_le j hx⟩

private theorem prodProj2_comp_unionProdIndex :
    prodProj2 ∘ unionProdIndex = vertexInnerIndex := by
  funext j
  exact congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _)

private theorem prodIdx1_comp_unionProdIndex :
    prodIdx1 ∘ unionProdIndex = curveUnionIndex ∘ concreteComplementIndex := by
  funext j
  exact congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _)

/-! ### Step 4a: Inner refinement `(CW.toAmbient, ρ) → (prodInnerFamily, prodIdx2)` is `id` on `H_dR_support` -/

private theorem innerRefinement_complementFiber_comm :
    (KComplex.fibMap (refinementMap sAmbientXL curveCover curveCover id (fun _ ↦ le_rfl))
        (refinementMap (U_C.ι ≫ sAmbientXL)
          (complementCover U_C CW.toAmbient CW.toAmbient_le CW.toAmbient_isAffine CW.toAmbient_iSup)
          (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers)
          prodProj2 (fun i ↦ U_C.ι.preimage_mono (prodProj2_le i)))
        (pullbackChainMap_square (Category.id_comp sAmbientXL) rfl rfl (Category.id_comp (U_C.ι ≫ sAmbientXL))
          (by simp) curveCover curveCover
          (complementCover U_C CW.toAmbient CW.toAmbient_le CW.toAmbient_isAffine CW.toAmbient_iSup)
          (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers)
          id (fun _ ↦ le_rfl) curveRefinementIndex (fun i ↦ U_C.ι.preimage_mono (curveRefinementIndex_le i))
          prodIdx2 (fun i ↦ U_C.ι.preimage_mono (prodIdx2_le i))
          prodProj2 (fun i ↦ U_C.ι.preimage_mono (prodProj2_le i)) rfl)).comp
      (complementFiberComparison sAmbientXL U_C CW.toAmbient CW.toAmbient_le
        CW.toAmbient_isAffine CW.toAmbient_iSup curveCover curveRefinementIndex curveRefinementIndex_le) =
    (complementFiberComparison sAmbientXL U_C prodInnerFamily prodInnerFamily_le
      prodInnerFamily_isAffine prodInnerFamily_covers curveCover prodIdx2 prodIdx2_le).comp
      (indexedComplementFamilyFiberPullback (Category.id_comp sAmbientXL)
        CW.toAmbient prodInnerFamily prodProj2 prodProj2_le curveCover curveCover id (fun _ ↦ le_rfl)
        curveRefinementIndex curveRefinementIndex_le prodIdx2 prodIdx2_le rfl) := by
  refine fibMap_square _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · apply KChainMap.ext
    intro z
    cases z with
    | negSucc _ => rfl
    | ofNat _ => exact LinearMap.ext fun _ ↦ rfl
  · apply KChainMap.ext
    intro z
    cases z with
    | negSucc _ => rfl
    | ofNat d =>
      apply LinearMap.ext
      intro c
      funext p q e β
      change deRhamMap (secPullback (f := 𝟙 U_C.toScheme) (Category.id_comp (U_C.ι ≫ sAmbientXL)) _) p
          (deRhamMap (secPullback (f := U_C.ι) (sY := sAmbientXL) rfl _) p (c p q e (prodProj2 ∘ β))) =
        deRhamMap (secPullback (f := U_C.ι) (sY := sAmbientXL) rfl _) p
          (deRhamMap (secPullback (f := 𝟙 ambientXL) (Category.id_comp sAmbientXL) _) p
            (c p q e (prodProj2 ∘ β)))
      exact (deRhamMap_secPullback_comp (f := U_C.ι) (g := 𝟙 U_C.toScheme) (k := U_C.ι)
        rfl (Category.id_comp _) rfl (Category.id_comp U_C.ι) _ _
        (familyPullbackInter CW.toAmbient
          (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers).open_
          prodProj2 (fun i ↦ U_C.ι.preimage_mono (prodProj2_le i)) β) p _).trans
        (deRhamMap_secPullback_comp (f := 𝟙 ambientXL) (g := U_C.ι) (k := U_C.ι)
          (Category.id_comp _) rfl rfl (Category.comp_id U_C.ι) _ _ _ p _).symm

private theorem innerRefinement_augEquiv_eq (n : ℤ)
    (x : (KComplex.fib (outerAugmentation sAmbientXL CW.toAmbient curveCover.open_)).H n) :
    augmentationFiberToSupportEquiv sAmbientXL U_C prodInnerFamily prodInnerFamily_le
        prodInnerFamily_isAffine prodInnerFamily_covers curveCover prodIdx2 prodIdx2_le hAmbient hUC n
        ((indexedOuterFiberPullback (Category.id_comp sAmbientXL) CW.toAmbient prodInnerFamily
          prodProj2 prodProj2_le curveCover curveCover id (fun _ ↦ le_rfl)).mapH n x) =
      augmentationFiberToSupportEquiv sAmbientXL U_C CW.toAmbient CW.toAmbient_le
        CW.toAmbient_isAffine CW.toAmbient_iSup curveCover curveRefinementIndex curveRefinementIndex_le
        hAmbient hUC n x := by
  let c1 := (complementFiberComparison_isQuasiIso sAmbientXL U_C CW.toAmbient CW.toAmbient_le
    CW.toAmbient_isAffine CW.toAmbient_iSup curveCover curveRefinementIndex curveRefinementIndex_le).equiv n
  let c2 := (complementFiberComparison_isQuasiIso sAmbientXL U_C prodInnerFamily prodInnerFamily_le
    prodInnerFamily_isAffine prodInnerFamily_covers curveCover prodIdx2 prodIdx2_le).equiv n
  let e1 := H_dR_support_equiv (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC curveCover
    (complementCover U_C CW.toAmbient CW.toAmbient_le CW.toAmbient_isAffine CW.toAmbient_iSup)
    curveRefinementIndex (fun i ↦ U_C.ι.preimage_mono (curveRefinementIndex_le i)) n
  let e2 := H_dR_support_equiv (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC curveCover
    (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers)
    prodIdx2 (fun i ↦ U_C.ι.preimage_mono (prodIdx2_le i)) n
  let p1 := ((augmentationPrismComparison_isQuasiIso sAmbientXL CW.toAmbient CW.toAmbient_isAffine
    curveCover curveRefinementIndex curveRefinementIndex_le).equiv n).symm x
  change e2 (c2 (((augmentationPrismComparison_isQuasiIso sAmbientXL prodInnerFamily prodInnerFamily_isAffine
      curveCover prodIdx2 prodIdx2_le).equiv n).symm
    ((indexedOuterFiberPullback (Category.id_comp sAmbientXL) CW.toAmbient prodInnerFamily
      prodProj2 prodProj2_le curveCover curveCover id (fun _ ↦ le_rfl)).mapH n x))) = e1 (c1 p1)
  rw [indexedAugmentationPrismInverse_pullback (Category.id_comp sAmbientXL)
    CW.toAmbient prodInnerFamily prodProj2 prodProj2_le curveCover curveCover id (fun _ ↦ le_rfl)
    curveRefinementIndex curveRefinementIndex_le prodIdx2 prodIdx2_le rfl
    CW.toAmbient_isAffine prodInnerFamily_isAffine n x]
  have hcm := (mapH_square _ _ _ _ innerRefinement_complementFiber_comm n p1).symm
  change c2 ((indexedComplementFamilyFiberPullback (Category.id_comp sAmbientXL)
      CW.toAmbient prodInnerFamily prodProj2 prodProj2_le curveCover curveCover id (fun _ ↦ le_rfl)
      curveRefinementIndex curveRefinementIndex_le prodIdx2 prodIdx2_le rfl).mapH n p1) =
    (KComplex.fibMap _ _ _).mapH n (c1 p1) at hcm
  rw [hcm]
  exact H_dR_support_equiv_refinement (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC
    curveCover curveCover
    (complementCover U_C CW.toAmbient CW.toAmbient_le CW.toAmbient_isAffine CW.toAmbient_iSup)
    (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers)
    curveRefinementIndex _ prodIdx2 _ id (fun _ ↦ le_rfl) prodProj2 _ rfl _ n (c1 p1)

/-! ### Step 4b: Connecting `geometricSupportSquareMap.a` to `supportMapOfCovers` -/

private theorem union_complementCover_le (j : Fin (coverSize * CW.m)) :
    (concreteComplementCoverSystem.cover (1, 1)).open_ j ≤
      ambientXL.homOfLE (inf_le_left : U_C ⊓ N_X ≤ U_C) ⁻¹ᵁ
        (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers).open_
          (unionProdIndex j) := by
  intro x hx
  change (ambientXL.homOfLE (inf_le_left : U_C ⊓ N_X ≤ U_C) ≫ U_C.ι) x ∈
    prodInnerFamily (unionProdIndex j)
  rw [Scheme.homOfLE_ι]
  dsimp only [prodInnerFamily, unionProdIndex]
  rw [Equiv.symm_apply_apply]
  exact ⟨hx.1.2.2, hx.2⟩

private def unionToConcreteChainMap :
    KChainMap
      (supportComplex (j := U_C.ι) (sX := sAmbientXL) rfl curveCover
        (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers)
        prodIdx1 (fun i ↦ U_C.ι.preimage_mono (prodIdx1_le i)))
      concreteSupportExcisionMap.chainMap.fiber.A :=
  KComplex.fibMap
    (pullbackChainMap (f := N_X.ι) (sY := sAmbientXL) rfl
      (concreteCoverSystem.cover (1, 1)) curveCover curveUnionIndex unionOuter_le)
    (pullbackChainMap (f := ambientXL.homOfLE (inf_le_left : U_C ⊓ N_X ≤ U_C))
      (sY := U_C.ι ≫ sAmbientXL) (by rw [← Category.assoc, Scheme.homOfLE_ι]; rfl)
      (concreteComplementCoverSystem.cover (1, 1))
      (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers)
      unionProdIndex union_complementCover_le)
    (pullbackChainMap_square (f₁ := N_X.ι) (f₂ := U_C.ι)
      (g₁ := ambientXL.homOfLE (inf_le_right : U_C ⊓ N_X ≤ N_X))
      (g₂ := ambientXL.homOfLE (inf_le_left : U_C ⊓ N_X ≤ U_C))
      rfl rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]; rfl)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]; rfl)
      (by rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι])
      curveCover (concreteCoverSystem.cover (1, 1))
      (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers)
      (concreteComplementCoverSystem.cover (1, 1))
      curveUnionIndex unionOuter_le
      prodIdx1 (fun i ↦ U_C.ι.preimage_mono (prodIdx1_le i))
      concreteSupportInclusion.index (concreteSupportInclusion.cover_le (1, 1))
      unionProdIndex union_complementCover_le prodIdx1_comp_unionProdIndex.symm)

private theorem unionComplementIntoVertex_over :
    ambientXL.homOfLE (inf_le_right : U_C ⊓ N_X ≤ N_X) ≫ concreteVertexStructure .union =
      (U_C ⊓ N_X).ι ≫ sAmbientXL := by
  change ambientXL.homOfLE (inf_le_right : U_C ⊓ N_X ≤ N_X) ≫ N_X.ι ≫ sAmbientXL = _
  rw [← Category.assoc, Scheme.homOfLE_ι]

private theorem unionComplementCover_eq (j : Fin (coverSize * CW.m)) :
    (concreteComplementCoverSystem.cover (1, 1)).open_ j =
      ambientXL.homOfLE (inf_le_right : U_C ⊓ N_X ≤ N_X) ⁻¹ᵁ
        concreteVertexComplement .union j := by
  change (U_C ⊓ N_X).ι ⁻¹ᵁ concreteComplementFamily j =
    ambientXL.homOfLE (inf_le_right : U_C ⊓ N_X ≤ N_X) ⁻¹ᵁ
      (N_X.ι ⁻¹ᵁ concreteComplementFamily j)
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]

private def unionFamilyToConcrete :
    KChainMap
      (KComplex.fib (ambientToComplement (concreteVertexStructure .union)
        (concreteVertexComplement .union) (concreteVertexCover .union)
        concreteComplementIndex (concreteVertexComplement_refines .union)))
      concreteSupportExcisionMap.chainMap.fiber.A :=
  KComplex.fibMap
    (ambientCoverComparison (concreteVertexStructure .union) (concreteVertexCover .union)).totMap
    (familyPullback unionComplementIntoVertex_over
      (concreteVertexComplement .union)
      (concreteComplementCoverSystem.cover (1, 1)).open_ id
      (fun j ↦ (unionComplementCover_eq j).le)).totMap
    (by
      apply KChainMap.ext
      intro z
      cases z with
      | negSucc _ => rfl
      | ofNat n =>
        apply LinearMap.ext
        intro x
        funext p q e β
        change deRhamMap (secPullback (f := ambientXL.homOfLE (inf_le_right : U_C ⊓ N_X ≤ N_X))
            (sY := concreteVertexStructure .union) unionComplementIntoVertex_over _) p
            (x p q e (concreteComplementIndex ∘ β)) =
          deRhamMap (secPullback (f := ambientXL.homOfLE (inf_le_right : U_C ⊓ N_X ≤ N_X))
            (sY := concreteVertexStructure .union) unionComplementIntoVertex_over _) p
            (deRhamSecRes (concreteVertexStructure .union) _ p (x p q e (concreteComplementIndex ∘ β)))
        exact (pullback_res unionComplementIntoVertex_over _ _ p _).symm)

private theorem unionComplementComparison_bijective :
    ∀ z, Function.Bijective
      ((complementFiberComparison (concreteVertexStructure .union)
        (concreteVertexSupportComplement .union)
        (concreteVertexComplement .union)
        (concreteVertexComplement_le .union)
        (concreteVertexComplement_isAffine .union)
        (concreteVertexComplement_covers .union)
        (concreteVertexCover .union)
        concreteComplementIndex
        (concreteVertexComplement_refines .union)).f z) := by
  intro w
  change Function.Bijective (Prod.map
    ((ambientCoverComparison (concreteVertexStructure .union) (concreteVertexCover .union)).totMap.f w)
    ((familyComplementPullback (concreteVertexStructure .union)
      (concreteVertexSupportComplement .union)
      (concreteVertexComplement .union)
      (concreteVertexComplement_le .union)
      (concreteVertexComplement_isAffine .union)
      (concreteVertexComplement_covers .union)).totMap.f (w - 1)))
  exact Function.Bijective.prodMap (by cases w <;> exact Function.bijective_id)
    (by
      cases w - 1 with
      | negSucc _ =>
        exact ⟨fun _ _ _ ↦ Subsingleton.elim (α := PUnit) _ _,
          fun _ ↦ ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩
      | ofNat m =>
        change Function.Bijective (Pi.map fun p ↦ Pi.map fun q ↦
          Pi.map fun (_ : PLift (p + q = m)) ↦ Pi.map fun β ↦
            deRhamMap (secPullback (f := (concreteVertexSupportComplement .union).ι)
              (sY := concreteVertexStructure .union) rfl (preimageInter _ _ β).le) p)
        exact Function.Bijective.piMap fun p ↦ Function.Bijective.piMap fun q ↦
          Function.Bijective.piMap fun _ ↦ Function.Bijective.piMap fun β ↦
            openDeRhamPullback_bijective_of_eq (concreteVertexStructure .union)
              (concreteVertexSupportComplement .union)
              (opensInter (concreteVertexComplement .union) β)
              ((opensInter_le _ β 0).trans (concreteVertexComplement_le .union (β 0)))
              (preimageInter _ _ β) _ p)

attribute [local implicit_reducible] concreteSupportSquareMap geometricOuterMVDiagram
  geometricSupportSquareMap in
private theorem geometricSupportSquareMap_a_eq :
    geometricSupportSquareMap.a =
      (KComplex.fibMap (KChainMap.id _) (KChainMap.id _)
        ((KChainMap.comp_id _).trans (KChainMap.id_comp _).symm)).comp
        (unionFamilyToConcrete.comp
          (inverseOfBijective
            (complementFiberComparison (concreteVertexStructure .union)
              (concreteVertexSupportComplement .union)
              (concreteVertexComplement .union)
              (concreteVertexComplement_le .union)
              (concreteVertexComplement_isAffine .union)
              (concreteVertexComplement_covers .union)
              (concreteVertexCover .union)
              concreteComplementIndex
              (concreteVertexComplement_refines .union))
            unionComplementComparison_bijective)) := rfl

private theorem geometricSupportSquareMap_a_comp :
    geometricSupportSquareMap.a.comp
        (complementFiberComparison (concreteVertexStructure .union)
          (concreteVertexSupportComplement .union)
          (concreteVertexComplement .union)
          (concreteVertexComplement_le .union)
          (concreteVertexComplement_isAffine .union)
          (concreteVertexComplement_covers .union)
          (concreteVertexCover .union)
          concreteComplementIndex
          (concreteVertexComplement_refines .union)) =
      unionFamilyToConcrete := by
  let c := complementFiberComparison (concreteVertexStructure .union)
    (concreteVertexSupportComplement .union)
    (concreteVertexComplement .union)
    (concreteVertexComplement_le .union)
    (concreteVertexComplement_isAffine .union)
    (concreteVertexComplement_covers .union)
    (concreteVertexCover .union)
    concreteComplementIndex
    (concreteVertexComplement_refines .union)
  have h1 : geometricSupportSquareMap.a.comp c =
      ((KComplex.fibMap (KChainMap.id _) (KChainMap.id _)
          ((KChainMap.comp_id _).trans (KChainMap.id_comp _).symm)).comp
        (unionFamilyToConcrete.comp (inverseOfBijective c unionComplementComparison_bijective))).comp c :=
    congrArg (fun φ : KChainMap _ _ ↦ φ.comp c) geometricSupportSquareMap_a_eq
  have h2 : KComplex.fibMap (KChainMap.id _) (KChainMap.id _)
        ((KChainMap.comp_id _).trans (KChainMap.id_comp _).symm) =
      KChainMap.id concreteSupportExcisionMap.chainMap.fiber.A :=
    fibMap_id _ _
  exact h1.trans
    ((congrArg (fun ψ : KChainMap _ _ ↦ (ψ.comp _).comp c) h2).trans
      ((congrArg (fun φ : KChainMap _ _ ↦ φ.comp c) (KChainMap.id_comp _)).trans
        ((KChainMap.comp_assoc _ _ _).trans
          ((congrArg (fun φ : KChainMap _ _ ↦ unionFamilyToConcrete.comp φ)
            (inverseOfBijective_comp c unionComplementComparison_bijective)).trans
            (KChainMap.comp_id _)))))

private theorem unionToConcrete_square :
    unionToConcreteChainMap.comp
        (complementFiberComparison sAmbientXL U_C prodInnerFamily prodInnerFamily_le
          prodInnerFamily_isAffine prodInnerFamily_covers curveCover prodIdx1 prodIdx1_le) =
      unionFamilyToConcrete.comp
        (indexedComplementFamilyFiberPullback (f := (concreteVertexOpen .union).ι) rfl
          prodInnerFamily (concreteVertexComplement .union) unionProdIndex unionProdIndex_le
          curveCover (concreteVertexCover .union) curveUnionIndex unionOuter_le
          prodIdx1 prodIdx1_le concreteComplementIndex (concreteVertexComplement_refines .union)
          prodIdx1_comp_unionProdIndex) := by
  refine fibMap_square _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · apply KChainMap.ext
    intro z
    cases z with
    | negSucc _ => rfl
    | ofNat _ => exact LinearMap.ext fun _ ↦ rfl
  · apply KChainMap.ext
    intro z
    cases z with
    | negSucc _ => rfl
    | ofNat d =>
      apply LinearMap.ext
      intro c
      funext p q e β
      change deRhamMap (secPullback (f := ambientXL.homOfLE (inf_le_left : U_C ⊓ N_X ≤ U_C))
            (sY := U_C.ι ≫ sAmbientXL) (by rw [← Category.assoc, Scheme.homOfLE_ι]) _) p
          (deRhamMap (secPullback (f := U_C.ι) (sY := sAmbientXL) rfl _) p
            (c p q e (unionProdIndex ∘ β))) =
        deRhamMap (secPullback (f := ambientXL.homOfLE (inf_le_right : U_C ⊓ N_X ≤ N_X))
            (sY := concreteVertexStructure .union) unionComplementIntoVertex_over _) p
          (deRhamMap (secPullback (f := N_X.ι) (sY := sAmbientXL) rfl _) p
            (c p q e (unionProdIndex ∘ β)))
      let hle_all : opensInter (concreteComplementCoverSystem.cover (1, 1)).open_ β ≤
          (U_C ⊓ N_X).ι ⁻¹ᵁ opensInter prodInnerFamily (unionProdIndex ∘ β) := fun x hx ↦
        (mem_opensInter _ _ _).mpr fun i ↦ by
          have hi := union_complementCover_le (β i) ((mem_opensInter _ _ _).mp hx i)
          change (ambientXL.homOfLE (inf_le_left : U_C ⊓ N_X ≤ U_C) ≫ U_C.ι) x ∈
            prodInnerFamily (unionProdIndex (β i)) at hi
          rw [Scheme.homOfLE_ι] at hi
          exact hi
      have h1 := deRhamMap_secPullback_comp (f := U_C.ι)
        (g := ambientXL.homOfLE (inf_le_left : U_C ⊓ N_X ≤ U_C)) (k := (U_C ⊓ N_X).ι)
        rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl (Scheme.homOfLE_ι _ _)
        (V := (complementCover U_C prodInnerFamily prodInnerFamily_le
          prodInnerFamily_isAffine prodInnerFamily_covers).inter (unionProdIndex ∘ β))
        (preimageInter U_C.ι prodInnerFamily (unionProdIndex ∘ β)).le
        (familyPullbackInter
          (complementCover U_C prodInnerFamily prodInnerFamily_le
            prodInnerFamily_isAffine prodInnerFamily_covers).open_
          (concreteComplementCoverSystem.cover (1, 1)).open_
          unionProdIndex union_complementCover_le β)
        hle_all p (c p q e (unionProdIndex ∘ β))
      have h2 := deRhamMap_secPullback_comp (f := N_X.ι)
        (g := ambientXL.homOfLE (inf_le_right : U_C ⊓ N_X ≤ N_X)) (k := (U_C ⊓ N_X).ι)
        rfl unionComplementIntoVertex_over rfl (Scheme.homOfLE_ι _ _)
        (V := opensInter (concreteVertexComplement .union) β)
        (familyPullbackInter prodInnerFamily (concreteVertexComplement .union)
          unionProdIndex unionProdIndex_le β)
        (familyPullbackInter (concreteVertexComplement .union)
          (concreteComplementCoverSystem.cover (1, 1)).open_ id
          (fun j ↦ (unionComplementCover_eq j).le) β)
        hle_all p (c p q e (unionProdIndex ∘ β))
      exact h1.trans h2.symm

/-! ### Step 4c: Identifying `H_dR_support_excision` with `supportMapOfCovers` -/

private theorem H_dR_support_excision_eq_supportMapOfCovers {X : Scheme} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of GenericField)) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme)) (hUVcov : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (n : ℤ) (z : H_dR_support (j := U.ι) (sX := sX) rfl hX hU n) :
    let Q := ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)
    H_dR_support_excision sX hUV hX hU hV hUVcov n z =
      supportMapOfCovers (j₁ := U.ι) (j₂ := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
        rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) hX hU hV hUVcov
        Q.CovX Q.CovU Q.CovV Q.CovUV Q.ρX Q.hρX Q.ρV Q.hρV
        (pullbackChainMap (f := V.ι) (sY := sX) rfl Q.CovV Q.CovX Q.πV Q.hπV)
        (pullbackChainMap (f := X.homOfLE (inf_le_left : U ⊓ V ≤ U)) (sY := U.ι ≫ sX)
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovU Q.πUV Q.hπUV)
        (Q.comm_sq sX) n z := rfl

/-! ### Step 4d: Unapplied bridge lemmas and main theorem `unionTransportComparison_sealed` -/

private theorem curveComplement_sup_union : U_C ⊔ N_X = ⊤ := by
  have hN : ambientToProjective ⁻¹ᵁ projectiveProjectionNeighbourhood = N_X := by
    change (ambientToProjective ⁻¹ᵁ ⨆ a : Fin 2, projectionAmbientOpen a) = _
    simp_rw [Scheme.Hom.preimage_iSup, ← X_eq_preimage]
    exact le_antisymm
      (iSup_le (Fin.cases le_sup_left (Fin.cases le_sup_right (fun i ↦ Fin.elim0 i))))
      (sup_le (le_iSup _ 0) (le_iSup _ 1))
  rw [← ambientToProjective_preimage_curveComplement, ← hN,
    ← Scheme.Hom.preimage_sup, projectiveCurveComplement_sup_projectionNeighbourhood,
    Scheme.Hom.preimage_top]

private theorem curveGlobalToConcrete_eq_excision :
    curveGlobalToConcrete =
      H_dR_support_excision sAmbientXL curveComplement_sup_union hAmbient hUC
        ⟨concreteCoverSystem.cover (1, 1)⟩ ⟨concreteComplementCoverSystem.cover (1, 1)⟩ 10 := rfl

attribute [local irreducible] sAmbientXL supportedRowFiberEquiv
  augmentationFiberToSupportEquiv indexedOuterRowPullback augSections KBicomplex.tot in
private theorem curveSupportRestrictUnion_eq_comp :
    curveSupportRestrictUnion curveRefinementIndex curveRefinementIndex_le 10 =
      ((supportedRowFiberEquiv (concreteVertexStructure .union)
          (concreteVertexComplement .union) (concreteVertexCover .union).open_
          (concreteVertexConcentrated .union) 10).trans
        (augmentationFiberToSupportEquiv (concreteVertexStructure .union)
          (concreteVertexSupportComplement .union) (concreteVertexComplement .union)
          (concreteVertexComplement_le .union) (concreteVertexComplement_isAffine .union)
          (concreteVertexComplement_covers .union) (concreteVertexCover .union)
          concreteComplementIndex (concreteVertexComplement_refines .union)
          ⟨concreteVertexCover .union⟩
          ⟨complementCover (concreteVertexSupportComplement .union) (concreteVertexComplement .union)
            (concreteVertexComplement_le .union) (concreteVertexComplement_isAffine .union)
            (concreteVertexComplement_covers .union)⟩ 10)).toLinearMap.comp
        (((indexedOuterRowPullback (sX := sAmbientXL) (f := (concreteVertexOpen .union).ι) rfl
            CW.toAmbient (concreteVertexComplement .union) vertexInnerIndex unionInner_le
            curveCover (concreteVertexCover .union) curveUnionIndex unionOuter_le).mapH 10).comp
          ((supportedRowFiberEquiv sAmbientXL CW.toAmbient curveCover.open_
              QcrGysinBTGlobalOuterConcentrated.curveCover_outerConcentrated 10).trans
            (augmentationFiberToSupportEquiv sAmbientXL U_C CW.toAmbient CW.toAmbient_le
              CW.toAmbient_isAffine CW.toAmbient_iSup curveCover curveRefinementIndex
              curveRefinementIndex_le hAmbient hUC 10)).symm.toLinearMap) := by
  delta curveSupportRestrictUnion
  apply congrArg₂ LinearMap.comp
  · apply LinearEquiv.toLinearMap_inj.mpr
    apply LinearEquiv.ext
    intro x
    rfl
  · apply congrArg₂ LinearMap.comp
    · rfl
    · apply LinearEquiv.toLinearMap_inj.mpr
      apply LinearEquiv.ext
      intro x
      rfl

private def unionSupportEquiv10 :
    (supportComplex (j := (concreteVertexSupportComplement .union).ι)
      (sX := concreteVertexStructure .union) rfl
      (concreteVertexCover .union)
      (complementCover (concreteVertexSupportComplement .union)
        (concreteVertexComplement .union) (concreteVertexComplement_le .union)
        (concreteVertexComplement_isAffine .union)
        (concreteVertexComplement_covers .union))
      concreteComplementIndex
      (fun i ↦ (concreteVertexSupportComplement .union).ι.preimage_mono
        (concreteVertexComplement_refines .union i))).H 10 ≃ₗ[GenericField]
    H_dR_support (j := (concreteVertexSupportComplement .union).ι)
      (sX := concreteVertexStructure .union) rfl
      ⟨concreteVertexCover .union⟩
      ⟨complementCover (concreteVertexSupportComplement .union)
        (concreteVertexComplement .union) (concreteVertexComplement_le .union)
        (concreteVertexComplement_isAffine .union)
        (concreteVertexComplement_covers .union)⟩ 10 :=
  H_dR_support_equiv (j := (concreteVertexSupportComplement .union).ι)
    (sX := concreteVertexStructure .union) rfl
    ⟨concreteVertexCover .union⟩
    ⟨complementCover (concreteVertexSupportComplement .union)
      (concreteVertexComplement .union) (concreteVertexComplement_le .union)
      (concreteVertexComplement_isAffine .union)
      (concreteVertexComplement_covers .union)⟩
    (concreteVertexCover .union)
    (complementCover (concreteVertexSupportComplement .union)
      (concreteVertexComplement .union) (concreteVertexComplement_le .union)
      (concreteVertexComplement_isAffine .union)
      (concreteVertexComplement_covers .union))
    concreteComplementIndex
    (fun i ↦ (concreteVertexSupportComplement .union).ι.preimage_mono
      (concreteVertexComplement_refines .union i)) 10

private def prodSupportEquiv10 :
    (supportComplex (j := U_C.ι) (sX := sAmbientXL) rfl curveCover
      (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers)
      prodIdx1 (fun i ↦ U_C.ι.preimage_mono (prodIdx1_le i))).H 10 ≃ₗ[GenericField]
    H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 :=
  H_dR_support_equiv (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC curveCover
    (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers)
    prodIdx1 (fun i ↦ U_C.ι.preimage_mono (prodIdx1_le i)) 10

attribute [local irreducible] geometricSupportSquareMap concreteSupportExcisionMap in
private theorem unionSupportTransport_eq_comp :
    unionSupportTransport 10 =
      (concreteSupportExcisionMap.globalEquiv 10).toLinearMap.comp
        ((geometricSupportSquareMap.a.mapH 10).comp
          unionSupportEquiv10.symm.toLinearMap) := by
  delta unionSupportTransport unionSupportEquiv10
  rfl

private theorem augmentationFiberToSupportEquiv_union_apply
    (y : (KComplex.fib (outerAugmentation (concreteVertexStructure .union)
      (concreteVertexComplement .union) (concreteVertexCover .union).open_)).H 10) :
    augmentationFiberToSupportEquiv (concreteVertexStructure .union)
        (concreteVertexSupportComplement .union) (concreteVertexComplement .union)
        (concreteVertexComplement_le .union) (concreteVertexComplement_isAffine .union)
        (concreteVertexComplement_covers .union) (concreteVertexCover .union)
        concreteComplementIndex (concreteVertexComplement_refines .union)
        ⟨concreteVertexCover .union⟩
        ⟨complementCover (concreteVertexSupportComplement .union) (concreteVertexComplement .union)
          (concreteVertexComplement_le .union) (concreteVertexComplement_isAffine .union)
          (concreteVertexComplement_covers .union)⟩ 10 y =
      unionSupportEquiv10
        ((complementFiberComparison (concreteVertexStructure .union)
          (concreteVertexSupportComplement .union) (concreteVertexComplement .union)
          (concreteVertexComplement_le .union) (concreteVertexComplement_isAffine .union)
          (concreteVertexComplement_covers .union) (concreteVertexCover .union)
          concreteComplementIndex (concreteVertexComplement_refines .union)).mapH 10
          (((augmentationPrismComparison_isQuasiIso (concreteVertexStructure .union)
            (concreteVertexComplement .union) (concreteVertexComplement_isAffine .union)
            (concreteVertexCover .union) concreteComplementIndex
            (concreteVertexComplement_refines .union)).equiv 10).symm y)) := rfl

private theorem augmentationFiberToSupportEquiv_prod_apply
    (y : (KComplex.fib (outerAugmentation sAmbientXL prodInnerFamily curveCover.open_)).H 10) :
    augmentationFiberToSupportEquiv sAmbientXL U_C prodInnerFamily prodInnerFamily_le
        prodInnerFamily_isAffine prodInnerFamily_covers curveCover prodIdx1 prodIdx1_le
        hAmbient hUC 10 y =
      prodSupportEquiv10
        ((complementFiberComparison_isQuasiIso sAmbientXL U_C prodInnerFamily prodInnerFamily_le
          prodInnerFamily_isAffine prodInnerFamily_covers curveCover prodIdx1 prodIdx1_le).equiv 10
          (((augmentationPrismComparison_isQuasiIso sAmbientXL prodInnerFamily prodInnerFamily_isAffine
            curveCover prodIdx1 prodIdx1_le).equiv 10).symm y)) := rfl

private theorem unionToConcrete_supportMapOfCovers_apply
    (z : CurveGlobalSupport) :
    concreteSupportExcisionMap.globalEquiv 10
        (unionToConcreteChainMap.mapH 10 (prodSupportEquiv10.symm z)) =
      supportMapOfCovers (j₁ := U_C.ι) (j₂ := ambientXL.homOfLE (inf_le_right : U_C ⊓ N_X ≤ N_X))
        rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]; rfl)
        hAmbient hUC ⟨concreteCoverSystem.cover (1, 1)⟩ ⟨concreteComplementCoverSystem.cover (1, 1)⟩
        curveCover
        (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers)
        (concreteCoverSystem.cover (1, 1)) (concreteComplementCoverSystem.cover (1, 1))
        prodIdx1 (fun i ↦ U_C.ι.preimage_mono (prodIdx1_le i))
        concreteSupportInclusion.index (concreteSupportInclusion.cover_le (1, 1))
        (pullbackChainMap (f := N_X.ι) (sY := sAmbientXL) rfl
          (concreteCoverSystem.cover (1, 1)) curveCover curveUnionIndex unionOuter_le)
        (pullbackChainMap (f := ambientXL.homOfLE (inf_le_left : U_C ⊓ N_X ≤ U_C))
          (sY := U_C.ι ≫ sAmbientXL) (by rw [← Category.assoc, Scheme.homOfLE_ι]; rfl)
          (concreteComplementCoverSystem.cover (1, 1))
          (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers)
          unionProdIndex union_complementCover_le)
        (pullbackChainMap_square (f₁ := N_X.ι) (f₂ := U_C.ι)
          (g₁ := ambientXL.homOfLE (inf_le_right : U_C ⊓ N_X ≤ N_X))
          (g₂ := ambientXL.homOfLE (inf_le_left : U_C ⊓ N_X ≤ U_C))
          rfl rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]; rfl)
          (by rw [← Category.assoc, Scheme.homOfLE_ι]; rfl)
          (by rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι])
          curveCover (concreteCoverSystem.cover (1, 1))
          (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers)
          (concreteComplementCoverSystem.cover (1, 1))
          curveUnionIndex unionOuter_le
          prodIdx1 (fun i ↦ U_C.ι.preimage_mono (prodIdx1_le i))
          concreteSupportInclusion.index (concreteSupportInclusion.cover_le (1, 1))
          unionProdIndex union_complementCover_le prodIdx1_comp_unionProdIndex.symm)
        10 z := rfl

private theorem unionToConcrete_eq_curveGlobalToConcrete (z : CurveGlobalSupport) :
    concreteSupportExcisionMap.globalEquiv 10
        (unionToConcreteChainMap.mapH 10 (prodSupportEquiv10.symm z)) =
      curveGlobalToConcrete z := by
  refine (unionToConcrete_supportMapOfCovers_apply z).trans ?_
  refine Eq.trans ?_
    ((congrArg (fun e : CurveGlobalSupport ≃ₗ[GenericField] concreteSupportExcisionMap.GlobalClass 10 ↦ e z)
      curveGlobalToConcrete_eq_excision).trans
      (H_dR_support_excision_eq_supportMapOfCovers sAmbientXL curveComplement_sup_union hAmbient hUC
        ⟨concreteCoverSystem.cover (1, 1)⟩ ⟨concreteComplementCoverSystem.cover (1, 1)⟩ 10 z)).symm
  exact supportMapOfCovers_pullback_independent (j₁ := U_C.ι)
    (j₂ := ambientXL.homOfLE (inf_le_right : U_C ⊓ N_X ≤ N_X))
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]; rfl)
    (f := N_X.ι) (g := ambientXL.homOfLE (inf_le_left : U_C ⊓ N_X ≤ U_C))
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]; rfl)
    (by rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι])
    hAmbient hUC ⟨concreteCoverSystem.cover (1, 1)⟩ ⟨concreteComplementCoverSystem.cover (1, 1)⟩
    curveCover _ (complementCover U_C prodInnerFamily prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers) _
    (concreteCoverSystem.cover (1, 1)) _ (concreteComplementCoverSystem.cover (1, 1)) _
    prodIdx1 _ _ _ concreteSupportInclusion.index _ _ _
    curveUnionIndex _ unionProdIndex _ prodIdx1_comp_unionProdIndex
    _ _ _ _ (ExcisionCoverQuad.hidx _).symm _ _ 10 z

attribute [local irreducible] curveSupportRestrictUnion unionSupportTransport curveGlobalToConcrete
attribute [local irreducible] geometricSupportSquareMap concreteSupportExcisionMap
attribute [local irreducible] unionToConcreteChainMap unionFamilyToConcrete
attribute [local irreducible] indexedOuterRowPullback indexedOuterFiberPullback
attribute [local irreducible] indexedComplementFamilyFiberPullback
attribute [local irreducible] augmentationFiberToSupportEquiv supportedRowFiberEquiv
attribute [local irreducible] unionSupportEquiv10 prodSupportEquiv10
attribute [local irreducible] sAmbientXL augSections

/-- **Sealed Comparison (B), union vertex.** The retained-row restriction to the union
followed by the frozen transport equals the canonical supported excision isomorphism. -/
theorem unionTransportComparison_sealed : UnionTransportComparison := by
  intro z
  let eRowX := supportedRowFiberEquiv sAmbientXL CW.toAmbient curveCover.open_
    QcrGysinBTGlobalOuterConcentrated.curveCover_outerConcentrated 10
  let eRowY := supportedRowFiberEquiv (concreteVertexStructure .union)
    (concreteVertexComplement .union) (concreteVertexCover .union).open_
    (concreteVertexConcentrated .union) 10
  let eAugX := augmentationFiberToSupportEquiv sAmbientXL U_C CW.toAmbient CW.toAmbient_le
    CW.toAmbient_isAffine CW.toAmbient_iSup curveCover curveRefinementIndex curveRefinementIndex_le
    hAmbient hUC 10
  let eAugY := augmentationFiberToSupportEquiv (concreteVertexStructure .union)
    (concreteVertexSupportComplement .union) (concreteVertexComplement .union)
    (concreteVertexComplement_le .union) (concreteVertexComplement_isAffine .union)
    (concreteVertexComplement_covers .union) (concreteVertexCover .union)
    concreteComplementIndex (concreteVertexComplement_refines .union)
    ⟨concreteVertexCover .union⟩
    ⟨complementCover (concreteVertexSupportComplement .union) (concreteVertexComplement .union)
      (concreteVertexComplement_le .union) (concreteVertexComplement_isAffine .union)
      (concreteVertexComplement_covers .union)⟩ 10
  let eAugX'1 := augmentationFiberToSupportEquiv sAmbientXL U_C prodInnerFamily prodInnerFamily_le
    prodInnerFamily_isAffine prodInnerFamily_covers curveCover prodIdx1 prodIdx1_le
    hAmbient hUC 10
  let eAugX'2 := augmentationFiberToSupportEquiv sAmbientXL U_C prodInnerFamily prodInnerFamily_le
    prodInnerFamily_isAffine prodInnerFamily_covers curveCover prodIdx2 prodIdx2_le
    hAmbient hUC 10
  let F_row := indexedOuterRowPullback (sX := sAmbientXL) (sY := concreteVertexStructure .union)
    (f := (concreteVertexOpen .union).ι) rfl
    CW.toAmbient (concreteVertexComplement .union) vertexInnerIndex unionInner_le
    curveCover (concreteVertexCover .union) curveUnionIndex unionOuter_le
  let F_fib := indexedOuterFiberPullback (sX := sAmbientXL) (sY := concreteVertexStructure .union)
    (f := (concreteVertexOpen .union).ι) rfl
    CW.toAmbient (concreteVertexComplement .union) vertexInnerIndex unionInner_le
    curveCover (concreteVertexCover .union) curveUnionIndex unionOuter_le
  let F_fib1 := indexedOuterFiberPullback (Category.id_comp sAmbientXL)
    CW.toAmbient prodInnerFamily prodProj2 prodProj2_le curveCover curveCover id (fun _ ↦ le_rfl)
  let F_fib2 := indexedOuterFiberPullback (sX := sAmbientXL) (sY := concreteVertexStructure .union)
    (f := (concreteVertexOpen .union).ι) rfl
    prodInnerFamily (concreteVertexComplement .union) unionProdIndex unionProdIndex_le
    curveCover (concreteVertexCover .union) curveUnionIndex unionOuter_le
  -- 1. Express `curveSupportRestrictUnion ... 10 z` in terms of `F_fib`.
  have h1_raw : curveSupportRestrictUnion curveRefinementIndex curveRefinementIndex_le 10 z =
      eAugY (eRowY (F_row.mapH 10 (eRowX.symm (eAugX.symm z)))) :=
    LinearMap.congr_fun curveSupportRestrictUnion_eq_comp z
  have h1 : curveSupportRestrictUnion curveRefinementIndex curveRefinementIndex_le 10 z =
      eAugY (F_fib.mapH 10 (eAugX.symm z)) := by
    refine h1_raw.trans (congrArg eAugY ?_)
    rw [← supportedRowFiberEquiv_indexedPullback (sX := sAmbientXL)
      (sY := concreteVertexStructure .union) (f := (concreteVertexOpen .union).ι) rfl
      CW.toAmbient (concreteVertexComplement .union) vertexInnerIndex unionInner_le
      curveCover (concreteVertexCover .union) curveUnionIndex unionOuter_le
      QcrGysinBTGlobalOuterConcentrated.curveCover_outerConcentrated
      (concreteVertexConcentrated .union) 10 (eRowX.symm (eAugX.symm z)),
      LinearEquiv.apply_symm_apply]
  -- 2. Factor `F_fib = F_fib2 ∘ F_fib1`, identify `F_fib1 (eAugX.symm z) = eAugX'2.symm z`,
  --    and replace `eAugX'2.symm z` with `eAugX'1.symm z` by `augmentationFiberToSupportEquiv_index_independent`.
  have h2a : F_fib.mapH 10 (eAugX.symm z) = F_fib2.mapH 10 (F_fib1.mapH 10 (eAugX.symm z)) :=
    (mapH_triangle F_fib1 F_fib2 F_fib
      (indexedOuterFiberPullback_comp_left_id (sX := sAmbientXL)
        (sY := concreteVertexStructure .union) (f := (concreteVertexOpen .union).ι) rfl
        CW.toAmbient prodInnerFamily (concreteVertexComplement .union)
        prodProj2 prodProj2_le unionProdIndex unionProdIndex_le vertexInnerIndex unionInner_le
        prodProj2_comp_unionProdIndex curveCover (concreteVertexCover .union)
        curveUnionIndex unionOuter_le) 10 (eAugX.symm z)).symm
  have h2b : F_fib1.mapH 10 (eAugX.symm z) = eAugX'2.symm z := by
    apply eAugX'2.injective
    rw [LinearEquiv.apply_symm_apply, innerRefinement_augEquiv_eq 10 (eAugX.symm z),
      LinearEquiv.apply_symm_apply]
  have h2c : eAugX'2.symm z = eAugX'1.symm z := by
    apply eAugX'1.injective
    rw [LinearEquiv.apply_symm_apply,
      augmentationFiberToSupportEquiv_index_independent sAmbientXL U_C prodInnerFamily
        prodInnerFamily_le prodInnerFamily_isAffine prodInnerFamily_covers curveCover
        prodIdx1 prodIdx2 prodIdx1_le prodIdx2_le hAmbient hUC 10 (eAugX'2.symm z),
      LinearEquiv.apply_symm_apply]
  -- 3. Push `F_fib2 (eAugX'1.symm z)` through `eAugY` and `unionSupportTransport 10`.
  let cX' := (complementFiberComparison_isQuasiIso sAmbientXL U_C prodInnerFamily prodInnerFamily_le
    prodInnerFamily_isAffine prodInnerFamily_covers curveCover prodIdx1 prodIdx1_le).equiv 10
  let pX' := ((augmentationPrismComparison_isQuasiIso sAmbientXL prodInnerFamily prodInnerFamily_isAffine
    curveCover prodIdx1 prodIdx1_le).equiv 10).symm (eAugX'1.symm z)
  have hpX' : cX' pX' = prodSupportEquiv10.symm z := by
    apply prodSupportEquiv10.injective
    rw [LinearEquiv.apply_symm_apply, ← augmentationFiberToSupportEquiv_prod_apply]
    exact eAugX'1.apply_symm_apply z
  have hT : unionSupportTransport 10 (eAugY (F_fib2.mapH 10 (eAugX'1.symm z))) =
      concreteSupportExcisionMap.globalEquiv 10
        (geometricSupportSquareMap.a.mapH 10
          (unionSupportEquiv10.symm (eAugY (F_fib2.mapH 10 (eAugX'1.symm z))))) :=
    LinearMap.congr_fun unionSupportTransport_eq_comp (eAugY (F_fib2.mapH 10 (eAugX'1.symm z)))
  have hLHS : unionSupportTransport 10
        (curveSupportRestrictUnion curveRefinementIndex curveRefinementIndex_le 10 z) =
      concreteSupportExcisionMap.globalEquiv 10
        (unionToConcreteChainMap.mapH 10 (prodSupportEquiv10.symm z)) := by
    rw [h1, h2a, h2b, h2c]
    refine hT.trans ?_
    rw [augmentationFiberToSupportEquiv_union_apply, unionSupportEquiv10.symm_apply_apply,
      indexedAugmentationPrismInverse_pullback (sX := sAmbientXL)
        (sY := concreteVertexStructure .union) (f := (concreteVertexOpen .union).ι) rfl
        prodInnerFamily (concreteVertexComplement .union) unionProdIndex unionProdIndex_le
        curveCover (concreteVertexCover .union) curveUnionIndex unionOuter_le
        prodIdx1 prodIdx1_le concreteComplementIndex (concreteVertexComplement_refines .union)
        prodIdx1_comp_unionProdIndex prodInnerFamily_isAffine (concreteVertexComplement_isAffine .union)
        10 (eAugX'1.symm z)]
    exact congrArg (concreteSupportExcisionMap.globalEquiv 10)
      ((mapH_triangle _ geometricSupportSquareMap.a unionFamilyToConcrete
          geometricSupportSquareMap_a_comp 10 _).trans
        ((mapH_square _ _ _ _ unionToConcrete_square 10 pX').symm.trans
          (congrArg (unionToConcreteChainMap.mapH 10) hpX')))
  -- 4. Identify both sides with `supportMapOfCovers` and conclude by cover-independence.
  exact hLHS.trans (unionToConcrete_eq_curveGlobalToConcrete z)

end UnionSeal

end QcrGysinBTSourceCompB
