import Proposal.QcrGysinBTSourceMVSeal

/-!
# Sealing `QcrGysinBTSourceMVSeal.OverlapTransportComparison`

The overlap vertex Gysin class and the glued overlap Gysin class are computed by two different
roofs on the affine overlap `X₀₁`:

* `vertexGlobalGysin .overlap` uses the refined complement family `concreteVertexComplement .overlap`
  (indexed by `Fin (coverSize * CW.m)`), the retained cover `overlapCover`, the smart roof, the
  fiber splitting and the inverse prism;
* `overlapGlobalGysin` pulls the frozen normal class back to the unrefined complement family
  `overlapComplementFamily`, descends along the family augmentation of the local mapping fiber,
  and uses the one-open inverse prism.

The comparison has three ingredients.

* `roof_innerRefinement`: the supported-row roof is invariant under refinement of the inner
  complement family together with the outer cover (indexed pullback of the smart roof, of the
  fiber splitting and of the mixed prism along the identity, plus invariance of the canonical
  support-cover equivalence under refinement).
* `normalClassStatement`: the two normal classes agree after indexed row pullback (naturality of
  the intersection normal chain map with an inner index map, and identification of the two
  source classes).
* `supportTransportStatement`: the frozen support transport of the overlap vertex is the canonical
  transport `curveOverlapToConcrete`.

The sign is `+1`, exactly as stated in `OverlapTransportComparison`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClass QcrGysinClassClosing
open QcrGysinBTCurveCoverMV QcrGysinBTOverlapDivisorBridge
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTHodge QcrGysinBTGlobalOuterNormal QcrGysinBTGlobalOuterFiber
open QcrGysinBTGlobalOuterUnitDone QcrGysinBTGlobalOuterUnitSeal
open QcrGysinBTGlobalOuterUnitEnd QcrGysinBTGlobalOuterMVClose QcrGysinBTGlobalOuterPrism
open QcrGysinBTGluedOverlapNormal QcrGysinBTGluedOverlapClose QcrGysinBTGluedOverlapEnd
open QcrGysinBTGlobalOuterSupport QcrGysinBTGlobalOuterRestrictSeal
open QcrGysinBTGlobalOuterMVDone QcrGysinBTGlobalOuterMVConcrete
open QcrGysinBTGlobalMVUncond
open QcrGysinBTGlobalOuterUnitClose QcrGysinBTGlobalOuterUnitFinal
open QcrGysinBTGlobalOuterSeal QcrGysinBTGlobalOuterLaws
open QcrGysinBTMVConnectingEnd QcrGysinBTCoherentEnlarge

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_support_equiv H_dR_equiv
attribute [local irreducible] KChainMap.mapH

namespace QcrGysinBTSourceCompC

/-- The vertex family of an outer Mayer--Vietoris diagram. -/
abbrev vertexOf {K : Type} [CommRing K] {v : QcrGysinBTGlobalOuterMVDone.Vertex → NormalVertex K}
    (_ : OuterMVDiagram v) : QcrGysinBTGlobalOuterMVDone.Vertex → NormalVertex K := v

/-- The frozen overlap vertex. -/
abbrev gv : NormalVertex GenericField := vertexOf geometricOuterMVDiagram .overlap

section IndexedRow

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable {m k : ℕ} (V : Fin m → X.Opens) (W : Fin k → Y.Opens)
variable (π : Fin k → Fin m) (hπ : ∀ i, W i ≤ f ⁻¹ᵁ V (π i))
variable {a b : ℕ} (P : Fin a → X.Opens) (Q : Fin b → Y.Opens)
variable (τ : Fin b → Fin a) (hτ : ∀ i, Q i ≤ f ⁻¹ᵁ P (τ i))

/-- Pullback of the retained row with an inner index map, on arbitrary outer families. -/
def idxRowPullback : KChainMap (outerSupportedRow sX V P) (outerSupportedRow sY W Q) :=
  (((indexedAugSectionsPullback hf V W π hπ).row 3).total.outer P Q τ hτ).totMap

end IndexedRow

/-! ### The overlap vertex in the spelling of the affine overlap `X₀₁` -/

/-- The refined complement family of the overlap vertex. -/
def VO : Fin (coverSize * CW.m) → X₀₁.toScheme.Opens := concreteVertexComplement .overlap

/-- The inner-to-outer index map of the overlap vertex. -/
def ρO : Fin (coverSize * CW.m) → Fin overlapCover.m := concreteComplementIndex

/-- The restricted curve immersion of the overlap vertex. -/
def iO : (iC ⁻¹ᵁ X₀₁).toScheme ⟶ X₀₁.toScheme := concreteCurveImmersion .overlap

theorem VO_inner_le (i : Fin (coverSize * CW.m)) :
    VO i ≤ (𝟙 X₀₁.toScheme) ⁻¹ᵁ overlapComplementFamily (vertexInnerIndex i) := by
  intro x hx
  exact hx.2

theorem VO_le (i : Fin (coverSize * CW.m)) : VO i ≤ curveOverlapOff :=
  concreteVertexComplement_le .overlap i

theorem VO_isAffine (i : Fin (coverSize * CW.m)) : IsAffineOpen (VO i) :=
  concreteVertexComplement_isAffine .overlap i

theorem VO_covers : ⨆ i, VO i = curveOverlapOff :=
  concreteVertexComplement_covers .overlap

theorem VO_refines (i : Fin (coverSize * CW.m)) : VO i ≤ overlapCover.open_ (ρO i) :=
  concreteVertexComplement_refines .overlap i

theorem VO_concentrated : OuterConcentrated overlapStructure VO overlapCover.open_ :=
  concreteVertexConcentrated .overlap

theorem iO_isAffine (i : Fin overlapCover.m) : IsAffineOpen (iO ⁻¹ᵁ overlapCover.open_ i) :=
  concreteSource_isAffine .overlap i

theorem iO_covers : ⨆ i, iO ⁻¹ᵁ overlapCover.open_ i = ⊤ :=
  concreteSource_covers .overlap

theorem hZO : Nonempty (FinAffineCover (iC ⁻¹ᵁ X₀₁).toScheme) := gv.hZ

/-- The transported normal data of the overlap vertex, in the overlap spelling. -/
def DO : IntersectionNormalData overlapStructure VO iO overlapCover.open_ :=
  castNormalData (vertexNormalData .overlap) overlapStructure VO iO overlapCover.open_
    rfl rfl rfl HEq.rfl rfl HEq.rfl HEq.rfl rfl HEq.rfl

/-- The overlap three-form class, in the overlap spelling of its source group. -/
def xO (θ : OverlapSource) : H_dR (iO ≫ overlapStructure) hZO 3 := overlapThreeClass θ

/-- Statement (C3): the retained normal class of the vertex is the indexed pullback of the
frozen one. -/
def NormalClassStatement : Prop :=
  ∀ θ : OverlapSource,
    HEq ((idxRowPullback (Category.id_comp overlapStructure) overlapComplementFamily VO
        vertexInnerIndex VO_inner_le overlapCover.open_ overlapCover.open_ id
        (fun _ ↦ le_rfl)).mapH 9 (overlapRowPullback.mapH 9 (overlapRetainedNormalClass θ)))
      (shiftCohomologyEquiv (outerSupportedRow overlapStructure VO overlapCover.open_) 6 3
        ((intersectionOuterNormalChainMap overlapStructure VO iO DO).mapH 3
          ((H_dR_equiv (iO ≫ overlapStructure) hZO (normalSourceCover iO_isAffine iO_covers)
            3).symm (xO θ))))

/-- Statement (D): the frozen overlap transport is the canonical isomorphism transport. -/
def SupportTransportStatement : Prop :=
  ∀ y : CurveOverlapSupport hOff, overlapSupportTransport 9 y = curveOverlapToConcrete y

end QcrGysinBTSourceCompC

namespace QcrGysinBTSourceCompC

/-! ## Generic chain-level helpers -/

section GenHelpers

variable {K : Type} [CommRing K]

theorem chain_mapH_square {A B C D : KComplex K}
    (a : KChainMap A B) (b : KChainMap B D) (c : KChainMap A C) (d : KChainMap C D)
    (h : b.comp a = d.comp c) (n : ℤ) (x : A.H n) :
    b.mapH n (a.mapH n x) = d.mapH n (c.mapH n x) :=
  (LinearMap.congr_fun (KChainMap.mapH_comp b a n) x).symm.trans
    ((congrArg (fun φ ↦ φ.mapH n x) h).trans
      (LinearMap.congr_fun (KChainMap.mapH_comp d c n) x))

theorem fib_square {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : KComplex K}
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

variable {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)

theorem forms_pullback_res {U U' : X.Opens} {T : Y.Opens}
    (hU : U' ≤ U) (h : T ≤ f ⁻¹ᵁ U') (p : ℕ) (x : deRhamSec sX U p) :
    deRhamMap (secPullback hf h) p (deRhamSecRes sX hU p x) =
      deRhamMap (secPullback hf (h.trans (f.preimage_mono hU))) p x := by
  have he := deRhamSecRes_secPullback hf hU (le_refl T) h
    (h.trans (f.preimage_mono hU)) p x
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using he.symm

theorem forms_res_pullback {U : X.Opens} {T T' : Y.Opens}
    (hT : T' ≤ T) (h : T ≤ f ⁻¹ᵁ U) (p : ℕ) (x : deRhamSec sX U p) :
    deRhamSecRes sY hT p (deRhamMap (secPullback hf h) p x) =
      deRhamMap (secPullback hf (hT.trans h)) p x := by
  have he := deRhamSecRes_secPullback hf (le_refl U) hT (hT.trans h) h p x
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using he

theorem forms_res_res_pullback {U : X.Opens} {T T' T'' : Y.Opens}
    (hT : T' ≤ T) (hT' : T'' ≤ T') (h : T ≤ f ⁻¹ᵁ U)
    (p : ℕ) (x : deRhamSec sX U p) :
    deRhamSecRes sY hT' p
        (deRhamSecRes sY hT p (deRhamMap (secPullback hf h) p x)) =
      deRhamMap (secPullback hf (hT'.trans (hT.trans h))) p x := by
  rw [forms_res_pullback, forms_res_pullback]

theorem forms_tuple_congr {k p q : ℕ} (A : Fin k → X.Opens)
    (x : cechObj sX A p q) {α β : Fin (q + 1) → Fin k} (he : α = β)
    {T : Y.Opens} (hα : T ≤ f ⁻¹ᵁ opensInter A α)
    (hβ : T ≤ f ⁻¹ᵁ opensInter A β) :
    deRhamMap (secPullback hf hα) p (x α) =
      deRhamMap (secPullback hf hβ) p (x β) := by
  subst β
  rfl

attribute [local semireducible] Sec Sec.commRing Sec.algebra in
theorem forms_pullback_comp {Z : Scheme} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {g : Z ⟶ Y} {k : Z ⟶ X}
    (hg : g ≫ sY = sZ) (hk : k ≫ sX = sZ) (hcomp : g ≫ f = k)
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
  have haux : ∀ (φ₁ φ₂ : Z ⟶ X) (_ : φ₁ = φ₂) (h₁ : W ≤ φ₁ ⁻¹ᵁ U) (h₂ : W ≤ φ₂ ⁻¹ᵁ U),
      (φ₁.appLE U W h₁).hom a = (φ₂.appLE U W h₂).hom a := by
    intro φ₁ φ₂ h h₁ h₂
    subst h
    rfl
  exact haux (g ≫ f) k hcomp _ _

end GenHelpers

/-! ## Indexed outer pullback on the smart roof and on the augmentation fiber -/

section IndexedOuterFiber

open QcrGysinBTGlobalOuterGysin

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable {m k : ℕ} (V : Fin m → X.Opens) (W : Fin k → Y.Opens)
variable (ι : Fin k → Fin m) (hι : ∀ i, W i ≤ f ⁻¹ᵁ V (ι i))

/-- Indexed pullback of the unaugmented inner complex over actual opens. -/
def idxTailSections :
    BicomplexSectionsPullback (f := f) (tailSections sX V) (tailSections sY W) where
  app {_ _} h := familyPullback hf (fixedFamily V _) (fixedFamily W _) ι
    (fun i _x hx ↦ ⟨h hx.1, hι i hx.2⟩)
  natural {_ _ _ _} hU hT h h' p q x :=
    (indexedAugSectionsPullback hf V W ι hι).natural hU hT h h' p (q + 1) x

variable (P : FinAffineCover X) (Q : FinAffineCover Y)
variable (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i))

def idxOuterTail :
    KChainMap (outerTail sX V P.open_) (outerTail sY W Q.open_) :=
  ((idxTailSections hf V W ι hι).total.outer P.open_ Q.open_ τ hτ).totMap

def idxOuterAug :
    KChainMap (outerAugComplex sX V P.open_) (outerAugComplex sY W Q.open_) :=
  ((indexedAugSectionsPullback hf V W ι hι).total.outer P.open_ Q.open_ τ hτ).totMap

def idxOuterTrunc :
    KChainMap (outerSmartTrunc sX V P.open_) (outerSmartTrunc sY W Q.open_) :=
  (((indexedAugSectionsPullback hf V W ι hι).trunc 3).total.outer P.open_ Q.open_ τ hτ).totMap

theorem idxOuterAugmentation_pullback :
    (outerAugmentation sY W Q.open_).comp (outerAmbientPullback hf P Q τ hτ) =
      (idxOuterTail hf V W ι hι P Q τ hτ).comp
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
def idxOuterFiber :
    KChainMap (KComplex.fib (outerAugmentation sX V P.open_))
      (KComplex.fib (outerAugmentation sY W Q.open_)) :=
  KComplex.fibMap (outerAmbientPullback hf P Q τ hτ)
    (idxOuterTail hf V W ι hι P Q τ hτ)
    (idxOuterAugmentation_pullback hf V W ι hι P Q τ hτ)

theorem smartIncl_idx :
    (idxOuterAug hf V W ι hι P Q τ hτ).comp (smartIncl sX V P.open_) =
      (smartIncl sY W Q.open_).comp (idxOuterTrunc hf V W ι hι P Q τ hτ) :=
  KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat _ => LinearMap.ext fun _ ↦ rfl

attribute [local semireducible] KChainMap.mapH in
theorem smartProj_idx :
    (indexedOuterRowPullback hf V W ι hι P Q τ hτ).comp (smartProj sX V P.open_) =
      (smartProj sY W Q.open_).comp (idxOuterTrunc hf V W ι hι P Q τ hτ) :=
  KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat _ => LinearMap.ext fun x ↦ funext fun r ↦ funext fun b ↦
        funext fun e ↦ funext fun α ↦ funext fun p ↦ funext fun q ↦ funext fun h ↦
          LinearMap.congr_fun (congrArg (fun φ ↦ φ.f (q : ℤ))
            (smartProjection_natural
              ((indexedAugSectionsPullback hf V W ι hι).app
                (familyPullbackInter P.open_ Q.open_ τ hτ α)) 3 p))
            (x r b e (τ ∘ α) p q h)

theorem outerRoofEquiv_idx
    (hP : OuterConcentrated sX V P.open_) (hQ : OuterConcentrated sY W Q.open_)
    (n : ℤ) (x : (outerAugComplex sX V P.open_).H n) :
    (indexedOuterRowPullback hf V W ι hι P Q τ hτ).mapH n (outerRoofEquiv sX V P.open_ hP n x) =
      outerRoofEquiv sY W Q.open_ hQ n ((idxOuterAug hf V W ι hι P Q τ hτ).mapH n x) := by
  obtain ⟨y, rfl⟩ := ((smartIncl_isQuasiIso sX V P.open_ hP) n).2 x
  exact (congrArg ((indexedOuterRowPullback hf V W ι hι P Q τ hτ).mapH n)
    (outerRoofEquiv_incl sX V P.open_ hP n y)).trans
      ((chain_mapH_square _ _ _ _ (smartProj_idx hf V W ι hι P Q τ hτ) n y).trans
        ((outerRoofEquiv_incl sY W Q.open_ hQ n
          ((idxOuterTrunc hf V W ι hι P Q τ hτ).mapH n y)).symm.trans
            (congrArg (outerRoofEquiv sY W Q.open_ hQ n)
              (chain_mapH_square _ _ _ _
                (smartIncl_idx hf V W ι hι P Q τ hτ) n y).symm)))

theorem tailExtract_idx (n : ℕ)
    (x : (outerAugBicomplex sX V P.open_).totObj (n + 1)) :
    tailExtract sY W Q.open_ n ((idxOuterAug hf V W ι hι P Q τ hτ).f (n + 1) x) =
      (idxOuterTail hf V W ι hι P Q τ hτ).f n
        (tailExtract sX V P.open_ n x) := by
  funext r b e α p q h β
  exact (map_zsmul (deRhamMap (secPullback hf _) p) ((-1 : ℤ) ^ r) _).symm

theorem outerFiberComparison_idx :
    (outerFiberComparison sY W Q.open_).comp (idxOuterAug hf V W ι hι P Q τ hτ) =
      (idxOuterFiber hf V W ι hι P Q τ hτ).comp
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
            ((idxOuterAug hf V W ι hι P Q τ hτ).f (n + 1) x)) =
          (idxOuterTail hf V W ι hι P Q τ hτ).f ((n + 1 : ℕ) - (1 : ℤ))
            ((outerTail sX V P.open_).objEq (natFiberPred n)
              (tailExtract sX V P.open_ n x))
        erw [KComplex.chainMap_objEq]
        exact congrArg ((outerTail sY W Q.open_).objEq (natFiberPred n))
          (tailExtract_idx hf V W ι hι P Q τ hτ n x)

/-- Naturality of `supportedRowFiberEquiv` under an arbitrary indexed pullback. -/
theorem supportedRowFiberEquiv_idx
    (hP : OuterConcentrated sX V P.open_) (hQ : OuterConcentrated sY W Q.open_)
    (n : ℤ) (x : (outerSupportedRow sX V P.open_).H n) :
    (idxOuterFiber hf V W ι hι P Q τ hτ).mapH n
        (supportedRowFiberEquiv sX V P.open_ hP n x) =
      supportedRowFiberEquiv sY W Q.open_ hQ n
        ((indexedOuterRowPullback hf V W ι hι P Q τ hτ).mapH n x) := by
  have hi : (outerRoofEquiv sY W Q.open_ hQ n).symm
      ((indexedOuterRowPullback hf V W ι hι P Q τ hτ).mapH n x) =
      (idxOuterAug hf V W ι hι P Q τ hτ).mapH n
        ((outerRoofEquiv sX V P.open_ hP n).symm x) := by
    have ht := congrArg (outerRoofEquiv sY W Q.open_ hQ n).symm
      (outerRoofEquiv_idx hf V W ι hι P Q τ hτ hP hQ n
        ((outerRoofEquiv sX V P.open_ hP n).symm x))
    simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using ht
  have hn := LinearMap.congr_fun (congrArg (fun φ ↦ φ.mapH n)
    (outerFiberComparison_idx hf V W ι hι P Q τ hτ))
    ((outerRoofEquiv sX V P.open_ hP n).symm x)
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hn
  exact hn.symm.trans (congrArg ((outerFiberComparison sY W Q.open_).mapH n) hi.symm)

/-! ### Indexed prism naturality when `ρ ∘ ι = τ ∘ σ` -/

theorem idxVerticalAugmentation :
    (verticalAugmentation sY W Q.open_).comp (familyPullback hf V W ι hι).totMap =
      (idxOuterTail hf V W ι hι P Q τ hτ).comp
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

theorem idxAmbientToComplement (hidx : ρ ∘ ι = τ ∘ σ) :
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
    exact (forms_res_pullback hf _ _ p _).trans
      ((forms_tuple_congr hf P.open_ (x p q e) hβ _ _).trans
        (forms_pullback_res hf _ _ p _).symm)

def idxComplementFiber (hidx : ρ ∘ ι = τ ∘ σ) :
    KChainMap (KComplex.fib (ambientToComplement sX V P ρ hρ))
      (KComplex.fib (ambientToComplement sY W Q σ hσ)) :=
  KComplex.fibMap (outerAmbientPullback hf P Q τ hτ)
    (familyPullback hf V W ι hι).totMap
    (idxAmbientToComplement hf V W ι hι P Q τ hτ ρ hρ σ hσ hidx)

theorem idxDoubleCechPrism (hidx : ρ ∘ ι = τ ∘ σ) (n : ℤ)
    (x : ((ambientSections sX).outer P.open_).tot.obj n) :
    (idxOuterTail hf V W ι hι P Q τ hτ).f (n - 1)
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
      refine (forms_pullback_res hf _ _ p _).trans ?_
      refine (forms_pullback_res hf _ _ p _).trans ?_
      symm
      refine (forms_res_res_pullback hf _ _ _ p _).trans ?_
      apply forms_tuple_congr hf P.open_ (x p (b + a + 1) _)
      funext i
      change τ (if hi : i.val < b + 1 then α ⟨i.val, hi⟩
          else σ (β ⟨i.val - (b + 1), by omega⟩)) =
        (if hi : i.val < b + 1 then τ (α ⟨i.val, hi⟩)
          else ρ (ι (β ⟨i.val - (b + 1), by omega⟩)))
      split_ifs with hi
      · rfl
      · exact (congrFun hidx (β ⟨i.val - (b + 1), by omega⟩)).symm

theorem idxPrismComparison [X.IsSeparated] [Y.IsSeparated]
    (hidx : ρ ∘ ι = τ ∘ σ) :
    (augmentationPrismComparison sY W Q σ hσ).comp
        (idxComplementFiber hf V W ι hι P Q τ hτ ρ hρ σ hσ hidx) =
      (idxOuterFiber hf V W ι hι P Q τ hτ).comp
        (augmentationPrismComparison sX V P ρ hρ) := by
  apply fiberComparisonOfHomotopy_natural
  · exact idxVerticalAugmentation hf V W ι hι P Q τ hτ
  · exact idxDoubleCechPrism hf V W ι hι P Q τ hτ ρ hρ σ hσ hidx

theorem idxPrismInverse [X.IsSeparated] [Y.IsSeparated]
    (hidx : ρ ∘ ι = τ ∘ σ)
    (hVX : ∀ i, IsAffineOpen (V i)) (hWY : ∀ i, IsAffineOpen (W i))
    (n : ℤ) (x : (KComplex.fib (outerAugmentation sX V P.open_)).H n) :
    ((augmentationPrismComparison_isQuasiIso sY W hWY Q σ hσ).equiv n).symm
        ((idxOuterFiber hf V W ι hι P Q τ hτ).mapH n x) =
      (idxComplementFiber hf V W ι hι P Q τ hτ ρ hρ σ hσ hidx).mapH n
        (((augmentationPrismComparison_isQuasiIso sX V hVX P ρ hρ).equiv n).symm x) := by
  apply ((augmentationPrismComparison_isQuasiIso sY W hWY Q σ hσ).equiv n).injective
  rw [LinearEquiv.apply_symm_apply]
  have hn := chain_mapH_square _ _ _ _
    (idxPrismComparison hf V W ι hι P Q τ hτ ρ hρ σ hσ hidx) n
    (((augmentationPrismComparison_isQuasiIso sX V hVX P ρ hρ).equiv n).symm x)
  exact (hn.trans (congrArg ((idxOuterFiber hf V W ι hι P Q τ hτ).mapH n)
    (((augmentationPrismComparison_isQuasiIso sX V hVX P ρ hρ).equiv n).apply_symm_apply x))).symm

end IndexedOuterFiber

end QcrGysinBTSourceCompC

namespace QcrGysinBTSourceCompC

/-! ## Family augmentation of the local fiber -/

section FamilyAug

variable {K : Type} [CommRing K] {Y : Scheme} {A B : SectionsComplex K Y}
variable (g : SectionsComplex.Map A B) {k : ℕ} (W : Fin k → Y.Opens)

theorem familyAug_natural :
    (g.outer W).totMap.comp (familyAugmentation A W ⊤ (fun _ ↦ le_top)) =
      (familyAugmentation B W ⊤ (fun _ ↦ le_top)).comp (g.localMap ⊤) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q e α
    cases q with
    | zero =>
      have hp : p = n := by have := e.down; omega
      subst p
      exact g.natural n _ x
    | succ q => exact map_zero (g.app p (opensInter W α))

end FamilyAug

section Ffa

variable {K : Type} [CommRing K] {Y : Scheme}
variable (s : Y ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → Y.Opens)
variable (W : FinAffineCover Y)

/-- The family augmentation of the local mapping fiber (same body as the frozen private
`familyFiberAugmentation`). -/
def ffa : KChainMap (KComplex.fib ((augmentation s V).localMap ⊤))
    (KComplex.fib (outerAugmentation s V W.open_)) :=
  KComplex.fibMap (familyAugmentation (ambientSections s) W.open_ ⊤ (fun _ ↦ le_top))
    (familyAugmentation (tailSections s V).total W.open_ ⊤ (fun _ ↦ le_top))
    (familyAug_natural (augmentation s V) W.open_)

end Ffa

theorem le_preimage_top {X Y : Scheme} (f : Y ⟶ X) (T : Y.Opens) : T ≤ f ⁻¹ᵁ ⊤ :=
  fun _ _ ↦ trivial

section AugPullback

variable {K : Type} [CommRing K] {X Y : Scheme} {f : Y ⟶ X}
variable {A : SectionsComplex K X} {B : SectionsComplex K Y}
variable (F : SectionsPullback (f := f) A B)
variable {a b : ℕ} (P : Fin a → X.Opens) (Q : Fin b → Y.Opens)
variable (τ : Fin b → Fin a) (hτ : ∀ i, Q i ≤ f ⁻¹ᵁ P (τ i))

/-- Pulling back a family augmentation is pulling back the one-open augmentation. -/
theorem familyAug_pullback_oneOpen :
    (F.outer P Q τ hτ).totMap.comp (familyAugmentation A P ⊤ (fun _ ↦ le_top)) =
      (F.outer (fun _ : Fin 1 ↦ ⊤) Q (fun _ ↦ 0) (fun i ↦ le_preimage_top f (Q i))).totMap.comp
        (oneOpenAugmentation A) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q e α
    cases q with
    | zero =>
      have hp : p = n := by have := e.down; omega
      subst p
      exact (F.natural n le_top (le_refl _) (le_preimage_top f (opensInter Q α))
          (familyPullbackInter P Q τ hτ α) x).symm.trans
        (F.natural n le_top (le_refl _) (le_preimage_top f (opensInter Q α))
          (familyPullbackInter (fun _ : Fin 1 ↦ ⊤) Q (fun _ ↦ 0)
            (fun i ↦ le_preimage_top f (Q i)) α) x)
    | succ q =>
      exact (map_zero (F.app p (familyPullbackInter P Q τ hτ α))).trans
        (map_zero (F.app p (familyPullbackInter (fun _ : Fin 1 ↦ ⊤) Q (fun _ ↦ 0)
          (fun i ↦ le_preimage_top f (Q i)) α))).symm

end AugPullback

section ChainG

variable {K : Type} [CommRing K] {Y : Scheme}
variable (s : Y ⟶ Spec (CommRingCat.of K))
variable {m k : ℕ} (V₀ : Fin m → Y.Opens) (V : Fin k → Y.Opens)
variable (π : Fin k → Fin m) (hπ : ∀ i, V i ≤ (𝟙 Y) ⁻¹ᵁ V₀ (π i))
variable (hTop : IsAffineOpen (⊤ : Y.Opens)) (Q : FinAffineCover Y)

/-- The one-open fiber augmentation, typed over the one-open cover. -/
def oneOpenFiberAug : KChainMap (KComplex.fib ((augmentation s V₀).localMap ⊤))
    (KComplex.fib (outerAugmentation s V₀ (singleOpenCover hTop).open_)) :=
  oneOpenFiberAugmentation s V₀

theorem idxFiber_ffa :
    (idxOuterFiber (Category.id_comp s) V₀ V π hπ Q Q id (fun _ ↦ le_rfl)).comp (ffa s V₀ Q) =
      (idxOuterFiber (Category.id_comp s) V₀ V π hπ (singleOpenCover hTop) Q (fun _ ↦ 0)
        (fun i ↦ le_preimage_top (𝟙 Y) (Q.open_ i))).comp (oneOpenFiberAug s V₀ hTop) :=
  show (idxOuterFiber (Category.id_comp s) V₀ V π hπ Q Q id (fun _ ↦ le_rfl)).comp (ffa s V₀ Q) =
      (idxOuterFiber (Category.id_comp s) V₀ V π hπ (singleOpenCover hTop) Q (fun _ ↦ 0)
        (fun i ↦ le_preimage_top (𝟙 Y) (Q.open_ i))).comp (oneOpenFiberAugmentation s V₀) from
  fib_square _ _ _ _ _ _ _ _ _ _ _ _
    (familyAug_pullback_oneOpen (ambientSectionsPullback (Category.id_comp s))
      Q.open_ Q.open_ id (fun _ ↦ le_rfl))
    (familyAug_pullback_oneOpen (idxTailSections (Category.id_comp s) V₀ V π hπ).total
      Q.open_ Q.open_ id (fun _ ↦ le_rfl))

end ChainG

/-! ## Inner refinement of the complement family -/

section InnerRefinement

open QcrGysinBTGlobalUnitRestrict

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
variable {m k : ℕ} (V₀ : Fin m → X.Opens) (V : Fin k → X.Opens)
variable (π : Fin k → Fin m) (hπ : ∀ i, V i ≤ (𝟙 X) ⁻¹ᵁ V₀ (π i))
variable (vle₀ : ∀ i, V₀ i ≤ U) (vaff₀ : ∀ i, IsAffineOpen (V₀ i)) (vcov₀ : ⨆ i, V₀ i = U)
variable (vle : ∀ i, V i ≤ U) (vaff : ∀ i, IsAffineOpen (V i)) (vcov : ⨆ i, V i = U)
variable (P Q : FinAffineCover X)
variable (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ (𝟙 X) ⁻¹ᵁ P.open_ (τ i))
variable (ρ₀ : Fin m → Fin P.m) (hρ₀ : ∀ i, V₀ i ≤ P.open_ (ρ₀ i))
variable (σ : Fin k → Fin Q.m) (hσ : ∀ i, V i ≤ Q.open_ (σ i))
theorem innerSupport_square (hidx : ρ₀ ∘ π = τ ∘ σ) :
    (pullbackChainMap (f := U.ι) (sY := s) rfl (complementCover U V vle vaff vcov) Q σ
        (fun i ↦ U.ι.preimage_mono (hσ i))).comp (refinementMap s P Q τ hτ) =
      (refinementMap (U.ι ≫ s) (complementCover U V₀ vle₀ vaff₀ vcov₀)
        (complementCover U V vle vaff vcov) π (fun i ↦ U.ι.preimage_mono (hπ i))).comp
        (pullbackChainMap (f := U.ι) (sY := s) rfl (complementCover U V₀ vle₀ vaff₀ vcov₀) P ρ₀
          (fun i ↦ U.ι.preimage_mono (hρ₀ i))) :=
  pullbackChainMap_square (Category.id_comp s) rfl rfl (Category.id_comp (U.ι ≫ s))
    ((Category.comp_id _).trans (Category.id_comp _).symm) P Q
    (complementCover U V₀ vle₀ vaff₀ vcov₀) (complementCover U V vle vaff vcov)
    τ hτ ρ₀ (fun i ↦ U.ι.preimage_mono (hρ₀ i)) σ (fun i ↦ U.ι.preimage_mono (hσ i))
    π (fun i ↦ U.ι.preimage_mono (hπ i)) hidx.symm

attribute [local semireducible] Sec Sec.commRing Sec.algebra in
theorem innerComplementFiber_comm (hidx : ρ₀ ∘ π = τ ∘ σ) :
    (KComplex.fibMap (refinementMap s P Q τ hτ)
        (refinementMap (U.ι ≫ s) (complementCover U V₀ vle₀ vaff₀ vcov₀)
          (complementCover U V vle vaff vcov) π (fun i ↦ U.ι.preimage_mono (hπ i)))
        (innerSupport_square s U V₀ V π hπ vle₀ vaff₀ vcov₀ vle vaff vcov P Q τ hτ
          ρ₀ hρ₀ σ hσ hidx)).comp
      (complementFiberComparison s U V₀ vle₀ vaff₀ vcov₀ P ρ₀ hρ₀) =
    (complementFiberComparison s U V vle vaff vcov Q σ hσ).comp
      (idxComplementFiber (Category.id_comp s) V₀ V π hπ P Q τ hτ ρ₀ hρ₀ σ hσ hidx) := by
  refine fib_square _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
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
      change deRhamMap (secPullback (f := 𝟙 U.toScheme) (Category.id_comp (U.ι ≫ s)) _) p
          (deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) p (c p q e (π ∘ β))) =
        deRhamMap (secPullback (f := U.ι) (sY := s) rfl _) p
          (deRhamMap (secPullback (f := 𝟙 X) (Category.id_comp s) _) p
            (c p q e (π ∘ β)))
      exact (forms_pullback_comp (f := U.ι) (g := 𝟙 U.toScheme) (k := U.ι)
        rfl (Category.id_comp _) rfl (Category.id_comp U.ι) _ _
        (familyPullbackInter V₀ (complementCover U V vle vaff vcov).open_ π
          (fun i ↦ U.ι.preimage_mono (hπ i)) β) p _).trans
        (forms_pullback_comp (f := 𝟙 X) (g := U.ι) (k := U.ι)
          (Category.id_comp _) rfl rfl (Category.comp_id U.ι) _ _ _ p _).symm

/-- `augmentationFiberToSupportEquiv` is invariant under simultaneous refinement of the
complement family and of the ambient cover, on the same scheme. -/
theorem augFTS_innerRefinement [X.IsSeparated] (hidx : ρ₀ ∘ π = τ ∘ σ)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)) (n : ℤ)
    (x : (KComplex.fib (outerAugmentation s V₀ P.open_)).H n) :
    augmentationFiberToSupportEquiv s U V vle vaff vcov Q σ hσ hX hU n
        ((idxOuterFiber (Category.id_comp s) V₀ V π hπ P Q τ hτ).mapH n x) =
      augmentationFiberToSupportEquiv s U V₀ vle₀ vaff₀ vcov₀ P ρ₀ hρ₀ hX hU n x := by
  have hp := idxPrismInverse (Category.id_comp s) V₀ V π hπ P Q τ hτ ρ₀ hρ₀ σ hσ hidx
    vaff₀ vaff n x
  have hc := chain_mapH_square _ _ _ _
    (innerComplementFiber_comm s U V₀ V π hπ vle₀ vaff₀ vcov₀ vle vaff vcov P Q τ hτ
      ρ₀ hρ₀ σ hσ hidx) n
    (((augmentationPrismComparison_isQuasiIso s V₀ vaff₀ P ρ₀ hρ₀).equiv n).symm x)
  have hr := H_dR_support_equiv_refinement (j := U.ι) (sX := s) rfl hX hU P Q
    (complementCover U V₀ vle₀ vaff₀ vcov₀) (complementCover U V vle vaff vcov)
    ρ₀ (fun i ↦ U.ι.preimage_mono (hρ₀ i)) σ (fun i ↦ U.ι.preimage_mono (hσ i))
    τ hτ π (fun i ↦ U.ι.preimage_mono (hπ i)) hidx
    (innerSupport_square s U V₀ V π hπ vle₀ vaff₀ vcov₀ vle vaff vcov P Q τ hτ
      ρ₀ hρ₀ σ hσ hidx) n
    ((complementFiberComparison s U V₀ vle₀ vaff₀ vcov₀ P ρ₀ hρ₀).mapH n
      (((augmentationPrismComparison_isQuasiIso s V₀ vaff₀ P ρ₀ hρ₀).equiv n).symm x))
  exact (congrArg (fun z ↦ H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU Q
      (complementCover U V vle vaff vcov) σ (fun i ↦ U.ι.preimage_mono (hσ i)) n
      ((complementFiberComparison s U V vle vaff vcov Q σ hσ).mapH n z)) hp).trans
    ((congrArg (H_dR_support_equiv (j := U.ι) (sX := s) rfl hX hU Q
      (complementCover U V vle vaff vcov) σ (fun i ↦ U.ι.preimage_mono (hσ i)) n)
      hc.symm).trans hr)

end InnerRefinement

/-! ## The roof comparison -/

section RoofComparison

variable {K : Type} [CommRing K] {Y : Scheme} [Y.IsSeparated]
variable (s : Y ⟶ Spec (CommRingCat.of K)) (U : Y.Opens)
variable {m k : ℕ} (V₀ : Fin m → Y.Opens) (V : Fin k → Y.Opens)
variable (π : Fin k → Fin m) (hπ : ∀ i, V i ≤ (𝟙 Y) ⁻¹ᵁ V₀ (π i))
variable (vle₀ : ∀ i, V₀ i ≤ U) (vaff₀ : ∀ i, IsAffineOpen (V₀ i)) (vcov₀ : ⨆ i, V₀ i = U)
variable (vle : ∀ i, V i ≤ U) (vaff : ∀ i, IsAffineOpen (V i)) (vcov : ⨆ i, V i = U)
variable (hTop : IsAffineOpen (⊤ : Y.Opens)) (Q : FinAffineCover Y)
variable (σ : Fin k → Fin Q.m) (hσ : ∀ i, V i ≤ Q.open_ (σ i))
variable (hc₀ : OuterConcentrated s V₀ Q.open_) (hc : OuterConcentrated s V Q.open_)
variable (hX : Nonempty (FinAffineCover Y)) (hU : Nonempty (FinAffineCover U.toScheme))

/-- Retained row class to supported cohomology, through the smart roof and inverse prism. -/
def roofToSupport (N : ℤ) (c : (outerSupportedRow s V Q.open_).H N) :
    H_dR_support (j := U.ι) (sX := s) rfl hX hU N :=
  augmentationFiberToSupportEquiv s U V vle vaff vcov Q σ hσ hX hU N
    (supportedRowFiberEquiv s V Q.open_ hc N c)

/-- Local fiber class to supported cohomology through the one-open inverse prism. -/
def oneOpenSupport (N : ℤ) (u : (KComplex.fib ((augmentation s V₀).localMap ⊤)).H N) :
    H_dR_support (j := U.ι) (sX := s) rfl hX hU N :=
  augmentationFiberToSupportEquiv s U V₀ vle₀ vaff₀ vcov₀ (singleOpenCover hTop)
    (fun _ ↦ 0) (fun _ ↦ le_top) hX hU N ((oneOpenFiberAug s V₀ hTop).mapH N u)

theorem roof_innerRefinement (N : ℤ) (c₀ : (outerSupportedRow s V₀ Q.open_).H N)
    (u : (KComplex.fib ((augmentation s V₀).localMap ⊤)).H N)
    (hu : (ffa s V₀ Q).mapH N u = supportedRowFiberEquiv s V₀ Q.open_ hc₀ N c₀) :
    roofToSupport s U V vle vaff vcov Q σ hσ hc hX hU N
        ((idxRowPullback (Category.id_comp s) V₀ V π hπ Q.open_ Q.open_ id
          (fun _ ↦ le_rfl)).mapH N c₀) =
      oneOpenSupport s U V₀ vle₀ vaff₀ vcov₀ hTop hX hU N u := by
  have h2 := supportedRowFiberEquiv_idx (Category.id_comp s) V₀ V π hπ Q Q id
    (fun _ ↦ le_rfl) hc₀ hc N c₀
  have hG := chain_mapH_square _ _ _ _ (idxFiber_ffa s V₀ V π hπ hTop Q) N u
  have hR := augFTS_innerRefinement s U V₀ V π hπ vle₀ vaff₀ vcov₀ vle vaff vcov
    (singleOpenCover hTop) Q (fun _ ↦ 0) (fun i ↦ le_preimage_top (𝟙 Y) (Q.open_ i))
    (fun _ ↦ 0) (fun _ ↦ le_top)
    σ hσ rfl hX hU N ((oneOpenFiberAug s V₀ hTop).mapH N u)
  exact (congrArg (augmentationFiberToSupportEquiv s U V vle vaff vcov Q σ hσ hX hU N)
    (h2.symm.trans ((congrArg _ hu.symm).trans hG))).trans hR

end RoofComparison

end QcrGysinBTSourceCompC

namespace QcrGysinBTSourceCompC

/-! ## Index and application bridges -/

section Bridges

theorem heq_family {ι : Type} {A B : ι → Type} (F : ∀ i, A i → B i) {i j : ι} (h : i = j)
    {a : A i} {b : A j} (hab : HEq a b) : HEq (F i a) (F j b) := by
  subst h
  cases hab
  rfl

theorem shift_normal_index {K : Type} [CommRing K] {S R : KComplex K}
    (Nm : KChainMap S (shiftComplex R 6)) {a b : ℤ} (h : a = b) (y : S.H a) (y' : S.H b)
    (hy : HEq y y') :
    HEq (shiftCohomologyEquiv R 6 a (Nm.mapH a y))
      (shiftCohomologyEquiv R 6 b (Nm.mapH b y')) := by
  subst h
  cases hy
  rfl

theorem quasiIso_symm_spec {K : Type} [CommRing K] {A B : KComplex K} {φ : KChainMap A B}
    (hq : φ.IsQuasiIso) (n : ℤ) (w : B.H n) : φ.mapH n ((hq.equiv n).symm w) = w :=
  (hq.equiv n).apply_symm_apply w

end Bridges

section GysinUnfold

variable {K : Type} [CommRing K] {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
variable {m : ℕ} (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U)
variable (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
variable (W : FinAffineCover X) (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
variable {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}

theorem gysin_unfold (D : IntersectionNormalData s V iZ W.open_)
    (hW : OuterConcentrated s V W.open_)
    (haff : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W.open_ i))
    (hZcov : ⨆ i, iZ ⁻¹ᵁ W.open_ i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)) (n : ℕ)
    (x : H_dR (iZ ≫ s) hZ n) :
    QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData s U V hVle hV hcov W ρ hρ
        D hW haff hZcov hX hU n x =
      roofToSupport s U V hVle hV hcov W ρ hρ hW hX hU (n + 6)
        (shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 n
          ((intersectionOuterNormalChainMap s V iZ D).mapH n
            ((H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haff hZcov) n).symm x))) := rfl

end GysinUnfold

/-! ## The overlap vertex -/

/-- The overlap vertex Gysin map, spelled on the affine overlap. -/
def GO : H_dR (iO ≫ overlapStructure) hZO 3 →ₗ[GenericField]
    H_dR_support (j := curveOverlapOff.ι) (sX := overlapStructure) rfl overlapAmbientCover hOff
      ((3 : ℕ) + 6) :=
  QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData (hZ := hZO)
    overlapStructure curveOverlapOff VO VO_le VO_isAffine VO_covers overlapCover ρO VO_refines
    DO VO_concentrated iO_isAffine iO_covers overlapAmbientCover hOff 3

theorem vertexGysin_eq_GO : vertexGlobalGysin .overlap 3 = GO := rfl

theorem xO_eq (θ : OverlapSource) : xO θ = overlapThreeClass θ := rfl

theorem GO_unfold (θ : OverlapSource) :
    GO (overlapThreeClass θ) =
      roofToSupport overlapStructure curveOverlapOff VO VO_le VO_isAffine VO_covers overlapCover
        ρO VO_refines VO_concentrated overlapAmbientCover hOff ((3 : ℕ) + 6)
        (shiftCohomologyEquiv (outerSupportedRow overlapStructure VO overlapCover.open_) 6 (3 : ℕ)
          ((intersectionOuterNormalChainMap overlapStructure VO iO DO).mapH (3 : ℕ)
            ((H_dR_equiv (iO ≫ overlapStructure) hZO (normalSourceCover iO_isAffine iO_covers)
              3).symm (overlapThreeClass θ)))) :=
  gysin_unfold overlapStructure curveOverlapOff VO VO_le VO_isAffine VO_covers overlapCover
    ρO VO_refines DO VO_concentrated iO_isAffine iO_covers overlapAmbientCover hOff 3
    (overlapThreeClass θ)

/-- The frozen one-open roof, with its private witnesses abstracted. -/
theorem overlapSupported_spec :
    ∃ (_inst : X₀₁.toScheme.IsSeparated) (hTop : IsAffineOpen (⊤ : X₀₁.toScheme.Opens))
      (φ : KChainMap (KComplex.fib ((augmentation overlapStructure overlapComplementFamily).localMap ⊤))
        (KComplex.fib (outerAugmentation overlapStructure overlapComplementFamily overlapCover.open_)))
      (_ : φ = ffa overlapStructure overlapComplementFamily overlapCover) (hq : φ.IsQuasiIso),
      ∀ x : (outerSupportedRow overlapStructure overlapComplementFamily overlapCover.open_).H 9,
        overlapSupportedRowToSupport x =
          oneOpenSupport overlapStructure curveOverlapOff overlapComplementFamily
            overlapComplementFamily_le overlapComplementFamily_isAffine
            overlapComplementFamily_covers hTop overlapAmbientCover hOff 9
            ((hq.equiv 9).symm (supportedRowFiberEquiv overlapStructure overlapComplementFamily
              overlapCover.open_ overlap_outerConcentrated 9 x)) :=
  ⟨_, _, _, by exact rfl, _, fun _ ↦ rfl⟩

theorem overlapGysin_eq (hN : NormalClassStatement) (θ : OverlapSource) :
    vertexGlobalGysin .overlap 3 (overlapThreeClass θ) = overlapGlobalGysin θ := by
  obtain ⟨inst, hTop, φ, hφ, hq, hS⟩ := overlapSupported_spec
  subst hφ
  have h1 := congrArg (fun L ↦ L (overlapThreeClass θ)) vertexGysin_eq_GO
  have h3 := heq_family (fun N c ↦ roofToSupport overlapStructure curveOverlapOff VO VO_le
      VO_isAffine VO_covers overlapCover ρO VO_refines VO_concentrated overlapAmbientCover hOff N c)
    (show ((3 : ℕ) : ℤ) + 6 = 9 from rfl)
    ((shift_normal_index (intersectionOuterNormalChainMap overlapStructure VO iO DO)
      (show ((3 : ℕ) : ℤ) = 3 from rfl) _ _
      (heq_of_eq (congrArg (H_dR_equiv (iO ≫ overlapStructure) hZO
        (normalSourceCover iO_isAffine iO_covers) 3).symm (xO_eq θ).symm))).trans (hN θ).symm)
  have h4 := roof_innerRefinement overlapStructure curveOverlapOff overlapComplementFamily VO
    vertexInnerIndex VO_inner_le overlapComplementFamily_le overlapComplementFamily_isAffine
    overlapComplementFamily_covers VO_le VO_isAffine VO_covers hTop overlapCover ρO VO_refines
    overlap_outerConcentrated VO_concentrated overlapAmbientCover hOff 9
    (overlapRowPullback.mapH 9 (overlapRetainedNormalClass θ)) _ (quasiIso_symm_spec hq 9 _)
  exact h1.trans ((GO_unfold θ).trans ((eq_of_heq h3).trans (h4.trans (hS _).symm)))

theorem overlapTransportComparison_of (hN : NormalClassStatement)
    (hD : SupportTransportStatement) : QcrGysinBTSourceMVSeal.OverlapTransportComparison :=
  fun θ ↦ (congrArg (fun z ↦ overlapSupportTransport 9 z) (overlapGysin_eq hN θ)).trans
    (hD (overlapGlobalGysin θ))

end QcrGysinBTSourceCompC
