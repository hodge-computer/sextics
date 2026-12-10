import Proposal.QcrGysinBTSourceCompCRed

/-!
# Sealing `QcrGysinBTSourceCompC.NormalClassStatement`

We prove `QcrGysinBTSourceCompC.NormalClassStatement`: on the affine overlap `X₀₁`, the indexed
row pullback of the frozen overlap retained normal class agrees with the degree-three intersection
normal class of the overlap vertex.

The proof combines four ingredients:
1. Composition of the same-index row pullback `overlapRowPullback` with the inner-index refinement
   `idxRowPullback` (`rowPullback_comp`).
2. Chain-level naturality of `intersectionOuterNormalChainMap` under an indexed geometric pullback
   of transported intersection normal data (`normalNat_transport`, `normalNat_cast2`,
   `normalNat_O`).
3. Identification of the pulled-back augmented source class with the overlap three-form class
   `xO θ` (`srcClass_transport`, `omega_heq`, `xO_heq`, `srcClass_O`).
4. Final assembly matching `overlapRetainedNormalClass` to `mvOuterNormalMap` via
   `overlapRetainedNormalClass_eq` and `shiftCohomologyEquiv_natural`.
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
open QcrGysinBTSourceCompC

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_support_equiv H_dR_equiv
attribute [local irreducible] KChainMap.mapH

namespace QcrGysinBTSourceCompCN

/-! ## Composition of same-index and indexed row pullbacks -/

section FormsComp

variable {K : Type} [CommRing K] {A B C : Scheme}
variable {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
variable {sC : C ⟶ Spec (CommRingCat.of K)}
variable {f : B ⟶ A} {g : C ⟶ B} {k : C ⟶ A}
variable (hf : f ≫ sA = sB) (hg : g ≫ sB = sC) (hk : k ≫ sA = sC)
variable (hcomp : g ≫ f = k)

private theorem appLE_congr {X Y : Scheme} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U)
    (x : Γ(Y, U)) : (f.appLE U V hf).hom x = (g.appLE U V hg).hom x := by
  subst g
  rfl

include hcomp in
attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem formsPullback_comp {U : A.Opens} {T : B.Opens} {R : C.Opens}
    (hT : T ≤ f ⁻¹ᵁ U) (hR : R ≤ g ⁻¹ᵁ T) (hR' : R ≤ k ⁻¹ᵁ U)
    (p : ℕ) (x : deRhamSec sA U p) :
    deRhamMap (secPullback hg hR) p (deRhamMap (secPullback hf hT) p x) =
      deRhamMap (secPullback hk hR') p x := by
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun φ ↦ deRhamMap φ p x)
  apply AlgHom.ext
  intro a
  change (f.appLE _ _ _ ≫ g.appLE _ _ _).hom a = (k.appLE _ _ _).hom a
  rw [Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr hcomp _ _ _ _ a

variable {m n : ℕ} (V : Fin m → A.Opens) (W : Fin m → B.Opens) (R : Fin n → C.Opens)
variable (ρ : Fin n → Fin m)
variable (hV : ∀ i, W i ≤ f ⁻¹ᵁ V i)
variable (hW : ∀ i, R i ≤ g ⁻¹ᵁ W (ρ i)) (hR : ∀ i, R i ≤ k ⁻¹ᵁ V (ρ i))

include hcomp in
private theorem column_comp {U : A.Opens} {T : B.Opens} {S : C.Opens}
    (hT : T ≤ f ⁻¹ᵁ U) (hS : S ≤ g ⁻¹ᵁ T) (hS' : S ≤ k ⁻¹ᵁ U) (p : ℕ) :
    ((indexedAugFixedPullback hg W R ρ hW hS).colMap p).comp
        ((augFixedPullback hf V W hV hT).colMap p) =
      (indexedAugFixedPullback hk V R ρ hR hS').colMap p := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat q =>
    apply LinearMap.ext
    intro x
    cases q with
    | zero => exact formsPullback_comp hf hg hk hcomp hT hS hS' p x
    | succ q =>
      funext β
      exact formsPullback_comp hf hg hk hcomp
        (familyPullbackInter (fixedFamily V U) (fixedFamily W T) id
          (fun i _x hx ↦ ⟨hT hx.1, hV i hx.2⟩) (ρ ∘ β))
        (familyPullbackInter (fixedFamily W T) (fixedFamily R S) ρ
          (fun i _x hx ↦ ⟨hS hx.1, hW i hx.2⟩) β)
        (familyPullbackInter (fixedFamily V U) (fixedFamily R S) ρ
          (fun i _x hx ↦ ⟨hS' hx.1, hR i hx.2⟩) β) p (x (ρ ∘ β))

include hcomp in
private theorem row_comp {U : A.Opens} {T : B.Opens} {S : C.Opens}
    (hT : T ≤ f ⁻¹ᵁ U) (hS : S ≤ g ⁻¹ᵁ T) (hS' : S ≤ k ⁻¹ᵁ U)
    (a : ℕ) (x : (cohomologyRow (augFixedBicomplex sA V U) 3).totObj a) :
    (cohomologyRowMap (indexedAugFixedPullback hg W R ρ hW hS) 3).totMap.f a
        ((cohomologyRowMap (augFixedPullback hf V W hV hT) 3).totMap.f a x) =
      (cohomologyRowMap (indexedAugFixedPullback hk V R ρ hR hS') 3).totMap.f a x := by
  funext p q e β
  have he := congrArg (fun φ ↦ φ.mapH 3)
    (column_comp hf hg hk hcomp V W R ρ hV hW hR hT hS hS' p)
  simp only [KChainMap.mapH_comp] at he
  exact LinearMap.congr_fun he (x p q e β)

variable {a b c : ℕ} (P : Fin a → A.Opens) (Q : Fin b → B.Opens) (S : Fin c → C.Opens)
variable (τ₁ : Fin b → Fin a) (hτ₁ : ∀ i, Q i ≤ f ⁻¹ᵁ P (τ₁ i))
variable (τ₂ : Fin c → Fin b) (hτ₂ : ∀ i, S i ≤ g ⁻¹ᵁ Q (τ₂ i))
variable (τ : Fin c → Fin a) (hτ : ∀ i, S i ≤ k ⁻¹ᵁ P (τ i))

include hcomp in
/-- Composition of a same-index row pullback with an indexed row pullback. -/
theorem rowPullback_comp (hτe : τ₁ ∘ τ₂ = τ) :
    (idxRowPullback hg W R ρ hW Q S τ₂ hτ₂).comp
        ((((augSectionsPullback hf V W hV).row 3).total.outer P Q τ₁ hτ₁).totMap) =
      idxRowPullback hk V R ρ hR P S τ hτ := by
  subst hτe
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext r s e α
    exact row_comp hf hg hk hcomp V W R ρ hV hW hR
      (familyPullbackInter P Q τ₁ hτ₁ (τ₂ ∘ α)) (familyPullbackInter Q S τ₂ hτ₂ α)
      (familyPullbackInter P S (τ₁ ∘ τ₂) hτ α) r (x r s e (τ₁ ∘ τ₂ ∘ α))

end FormsComp

/-! ## Generic chain-level naturality of the intersection normal map -/

section FamilyNormal

variable {K : Type} [CommRing K] {X Y ZX ZY : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable {m k : ℕ} (V : Fin m → X.Opens) (W : Fin k → Y.Opens)
variable (ρ : Fin k → Fin m) (hV : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i))
variable {a b : ℕ} (P : Fin a → X.Opens) (Q : Fin b → Y.Opens)
variable (τ : Fin b → Fin a) (hτ : ∀ i, Q i ≤ f ⁻¹ᵁ P (τ i))
variable {iX : ZX ⟶ X} {iY : ZY ⟶ Y} {g : ZY ⟶ ZX}
variable (hsq : g ≫ iX = iY ≫ f) (hg : g ≫ (iX ≫ sX) = iY ≫ sY)
variable (DX : IntersectionNormalData sX V iX P)
variable (DY : IntersectionNormalData sY W iY Q)

/-- Geometric pullback on indexed source families which need not be covers. -/
def srcFamilyPullback :
    KBicomplexHom (familyBicomplex (iX ≫ sX) (fun i ↦ iX ⁻¹ᵁ P i))
      (familyBicomplex (iY ≫ sY) (fun i ↦ iY ⁻¹ᵁ Q i)) :=
  familyPullback hg _ _ τ (fun i ↦ sourceOpenPullback hsq (hτ i))

private theorem srcFamilyComparison_pullback :
    (sourceFamilyComparison sY iY Q).totMap.comp (srcFamilyPullback P Q τ hτ hsq hg).totMap =
      ((sourceSectionsPullback hsq hg).outer P Q τ hτ).totMap.comp
        (sourceFamilyComparison sX iX P).totMap := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q e α
    change deRhamSecRes (iY ≫ sY) _ p (deRhamMap (secPullback hg _) p (x p q e (τ ∘ α))) =
      deRhamMap (secPullback hg _) p (deRhamSecRes (iX ≫ sX) _ p (x p q e (τ ∘ α)))
    exact deRhamSecRes_secPullback hg _ _ _ _ p _

private theorem idxNormalTargetOuter_pullback :
    (((((indexedAugSectionsPullback hf V W ρ hV).row 3).total.outer P Q τ hτ).shiftRow 6).totMap).comp
        (normalTargetOuter sX V P).totMap =
      (normalTargetOuter sY W Q).totMap.comp
        ((indexedNormalTargetPullback hf V W ρ hV).outer P Q τ hτ).totMap :=
  KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat _ => rfl

/-- Compatibility of intersection normal data with the indexed geometric pullbacks. -/
def NormalCompat : Prop :=
  ∀ a' b' (α : Fin (b' + 1) → Fin b) η,
    DY.map a' b' α ((sourceSectionsPullback hsq hg).app a'
      (familyPullbackInter P Q τ hτ α) η) =
      (indexedNormalTargetPullback hf V W ρ hV).app a'
        (familyPullbackInter P Q τ hτ α) (DX.map a' b' (τ ∘ α) η)

private theorem idxNormalOuter_pullback (hN : NormalCompat hf V W ρ hV P Q τ hτ hsq hg DX DY) :
    ((indexedNormalTargetPullback hf V W ρ hV).outer P Q τ hτ).totMap.comp
        DX.outerBicomplexMap.totMap =
      DY.outerBicomplexMap.totMap.comp
        ((sourceSectionsPullback hsq hg).outer P Q τ hτ).totMap := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext a' b' e α
    exact (hN a' b' α (x a' b' e (τ ∘ α))).symm

/-- The chain-level naturality statement, as a motive for presentation changes. -/
def NormalNat : Prop :=
  (QcrGysinBTGlobalOuterGysin.shiftChainMap (idxRowPullback hf V W ρ hV P Q τ hτ) 6).comp
      (intersectionOuterNormalChainMap sX V iX DX) =
    (intersectionOuterNormalChainMap sY W iY DY).comp
      (srcFamilyPullback P Q τ hτ hsq hg).totMap

theorem normalNat_of_compat (hN : NormalCompat hf V W ρ hV P Q τ hτ hsq hg DX DY) :
    NormalNat hf V W ρ hV P Q τ hτ hsq hg DX DY := by
  dsimp only [NormalNat, intersectionOuterNormalChainMap, idxRowPullback]
  rw [← KChainMap.comp_assoc, ← KChainMap.comp_assoc, ← KChainMap.comp_assoc,
    QcrGysinBTGlobalOuterGysin.shiftRowIncl_natural]
  rw [KChainMap.comp_assoc (shiftRowIncl (((augSections sY W).row 3).total.outer Q) 6),
    idxNormalTargetOuter_pullback]
  simp only [KChainMap.comp_assoc]
  apply congrArg (fun φ ↦
    (shiftRowIncl (((augSections sY W).row 3).total.outer Q) 6).comp
      ((normalTargetOuter sY W Q).totMap.comp φ))
  rw [← KChainMap.comp_assoc,
    idxNormalOuter_pullback hf V W ρ hV P Q τ hτ hsq hg DX DY hN,
    KChainMap.comp_assoc, ← srcFamilyComparison_pullback P Q τ hτ hsq hg]

end FamilyNormal

section Transported

variable {K : Type} [CommRing K] {X Y ZX ZY : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable {m k : ℕ} (V : Fin m → X.Opens) (W : Fin k → Y.Opens)
variable (ρ : Fin k → Fin m) (hV : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i))
variable {a : ℕ} (P : Fin a → X.Opens) (Q : Fin a → Y.Opens)
variable (hPQ : ∀ i, Q i ≤ f ⁻¹ᵁ P i)
variable {iX : ZX ⟶ X} {iY : ZY ⟶ Y} {g : ZY ⟶ ZX}
variable (hsq : g ≫ iX = iY ≫ f) (hg : g ≫ (iX ≫ sX) = iY ≫ sY)
variable (hback : ∀ b c (α : Fin (b + 1) → Fin a) (β : Fin (c + 1) → Fin a),
  opensInter Q β ≤ opensInter Q α → opensInter P β ≤ opensInter P α)
variable (hbij : ∀ a' b (α : Fin (b + 1) → Fin a),
  Function.Bijective ((sourceSectionsPullback hsq hg).app a' (familyPullbackInter P Q id hPQ α)))
variable (DX : IntersectionNormalData sX V iX P)

private theorem ofBijective_symm_apply {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] (φ : M →ₗ[K] N) (h : Function.Bijective φ) (x : M) :
    (LinearEquiv.ofBijective φ h).symm (φ x) = x :=
  (LinearEquiv.ofBijective φ h).symm_apply_apply x

/-- Data transported through invertible source pullbacks is compatible by construction. -/
theorem normalNat_transport :
    NormalNat hf V W ρ hV P Q id hPQ hsq hg DX
      (transportIntersectionSectionData (sourceSectionsPullback hsq hg)
        (indexedNormalTargetPullback hf V W ρ hV) P Q hPQ hback hbij DX) := by
  apply normalNat_of_compat
  intro a' b' α η
  exact congrArg (fun y ↦ (indexedNormalTargetPullback hf V W ρ hV).app a'
      (familyPullbackInter P Q id hPQ α) (DX.map a' b' α y))
    (ofBijective_symm_apply _ (hbij a' b' α) η)

end Transported

/-! ## Presentation casts for `NormalNat` and `castNormalData` -/

section Cast

private theorem castNormalData_heq {K : Type} {c c' : CommRing K} {X Z X' Z' : Scheme}
    {s : X ⟶ Spec (@CommRingCat.of K c)} {m k : ℕ} {V : Fin m → X.Opens} {i : Z ⟶ X}
    {P : Fin k → X.Opens} (D : @IntersectionNormalData K c X Z s m V i k P)
    (s' : X' ⟶ Spec (@CommRingCat.of K c')) {m' : ℕ} (V' : Fin m' → X'.Opens) (i' : Z' ⟶ X')
    {k' : ℕ} (P' : Fin k' → X'.Opens)
    (hc : c = c') (hX : X = X') (hZ : Z = Z') (hs : HEq s s') (hm : m = m') (hV : HEq V V')
    (hi : HEq i i') (hk : k = k') (hP : HEq P P') :
    HEq D (castNormalData D s' V' i' P' hc hX hZ hs hm hV hi hk hP) := by
  subst hc hX hZ hm hk
  cases hs
  cases hV
  cases hi
  cases hP
  exact HEq.rfl

/-- The naturality motive through two successive presentation changes of the target data. -/
private theorem normalNat_cast2 {K : Type} {c c₁ c' : CommRing K}
    {X Y ZX ZY Y₁ ZY₁ Y' ZY' : Scheme}
    {sX : X ⟶ Spec (@CommRingCat.of K c)} {sY : Y ⟶ Spec (@CommRingCat.of K c)}
    {f : Y ⟶ X} {hf : f ≫ sX = sY}
    {m k : ℕ} {V : Fin m → X.Opens} {W : Fin k → Y.Opens}
    {ρ : Fin k → Fin m} {hV : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i)}
    {a b : ℕ} {P : Fin a → X.Opens} {Q : Fin b → Y.Opens}
    {τ : Fin b → Fin a} {hτ : ∀ i, Q i ≤ f ⁻¹ᵁ P (τ i)}
    {iX : ZX ⟶ X} {iY : ZY ⟶ Y} {g : ZY ⟶ ZX}
    {hsq : g ≫ iX = iY ≫ f} {hg : g ≫ (iX ≫ sX) = iY ≫ sY}
    {DX : @IntersectionNormalData K c X ZX sX m V iX a P}
    {DY : @IntersectionNormalData K c Y ZY sY k W iY b Q}
    (h : @NormalNat K c X Y ZX ZY sX sY f hf m k V W ρ hV a b P Q τ hτ iX iY g hsq hg DX DY)
    {s₁ : Y₁ ⟶ Spec (@CommRingCat.of K c₁)} {k₁ : ℕ} {W₁ : Fin k₁ → Y₁.Opens}
    {i₁ : ZY₁ ⟶ Y₁} {b₁ : ℕ} {Q₁ : Fin b₁ → Y₁.Opens}
    {e1 : c = c₁} {e2 : Y = Y₁} {e3 : ZY = ZY₁} {e4 : HEq sY s₁} {e5 : k = k₁}
    {e6 : HEq W W₁} {e7 : HEq iY i₁} {e8 : b = b₁} {e9 : HEq Q Q₁}
    (sX' : X ⟶ Spec (@CommRingCat.of K c')) {sY' : Y' ⟶ Spec (@CommRingCat.of K c')}
    (f' : Y' ⟶ X) (hf' : f' ≫ sX' = sY')
    {k' : ℕ} {W' : Fin k' → Y'.Opens} (ρ' : Fin k' → Fin m)
    (hV' : ∀ i, W' i ≤ f' ⁻¹ᵁ V (ρ' i))
    {b' : ℕ} {Q' : Fin b' → Y'.Opens} (τ' : Fin b' → Fin a)
    (hτ' : ∀ i, Q' i ≤ f' ⁻¹ᵁ P (τ' i))
    {iY' : ZY' ⟶ Y'} (g' : ZY' ⟶ ZX)
    (hsq' : g' ≫ iX = iY' ≫ f') (hg' : g' ≫ (iX ≫ sX') = iY' ≫ sY')
    (DX' : @IntersectionNormalData K c' X ZX sX' m V iX a P)
    {d1 : c₁ = c'} {d2 : Y₁ = Y'} {d3 : ZY₁ = ZY'} {d4 : HEq s₁ sY'} {d5 : k₁ = k'}
    {d6 : HEq W₁ W'} {d7 : HEq i₁ iY'} {d8 : b₁ = b'} {d9 : HEq Q₁ Q'}
    (hsX : HEq sX sX') (hff : HEq f f') (hρ : HEq ρ ρ') (hτe : HEq τ τ') (hgg : HEq g g')
    (hDX : HEq DX DX') :
    @NormalNat K c' X Y' ZX ZY' sX' sY' f' hf' m k' V W' ρ' hV' a b' P Q' τ' hτ' iX iY' g'
      hsq' hg' DX'
      (castNormalData (castNormalData DY s₁ W₁ i₁ Q₁ e1 e2 e3 e4 e5 e6 e7 e8 e9)
        sY' W' iY' Q' d1 d2 d3 d4 d5 d6 d7 d8 d9) := by
  subst e1 e2 e3 e5 e8
  cases e4
  cases e6
  cases e7
  cases e9
  subst d1 d2 d3 d5 d8
  cases d4
  cases d6
  cases d7
  cases d9
  cases hsX
  cases hff
  cases hρ
  cases hτe
  cases hgg
  cases hDX
  exact h

private theorem normalMap_heq_cast {K : Type} {c c' : CommRing K} {X Z : Scheme}
    {s : X ⟶ Spec (@CommRingCat.of K c)} {s' : X ⟶ Spec (@CommRingCat.of K c')}
    {m k : ℕ} {V : Fin m → X.Opens} {i : Z ⟶ X} {P : Fin k → X.Opens}
    (D : @IntersectionNormalData K c X Z s m V i k P)
    (hc : c = c') (hs : HEq s s') :
    HEq (@intersectionOuterNormalChainMap K c X Z s m V i k P D)
      (@intersectionOuterNormalChainMap K c' X Z s' m V i k P
        (castNormalData D s' V i P hc rfl rfl hs rfl HEq.rfl HEq.rfl rfl HEq.rfl)) := by
  subst hc
  cases hs
  exact HEq.rfl

end Cast

/-! ## Generic source class comparison -/

section SourceClass

variable {K : Type} [CommRing K] {S : Scheme} (s : S ⟶ Spec (CommRingCat.of K)) (U : S.Opens)

private theorem top_le_ι : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun x _ ↦ x.property

private theorem mkH_congr (C : KComplex K) (n : ℤ) (x y : C.obj n) (h : x = y)
    (hx : C.d n x = 0) (hy : C.d n y = 0) : C.mkH n x hx = C.mkH n y hy := by
  subst h
  rfl

variable {k : ℕ} (W : Fin k → S.Opens) (hWU : ∀ i, W i ≤ U)
variable (T : Fin k → U.toScheme.Opens) (hWT : ∀ i, T i ≤ U.ι ⁻¹ᵁ W i)
variable (haff : ∀ i, IsAffineOpen (T i)) (hcov : ⨆ i, T i = ⊤)
variable (C₀ : FinAffineCover U.toScheme)
variable (ρ : Fin k → Fin C₀.m) (hρ : ∀ i, T i ≤ C₀.open_ (ρ i))
variable (ω : deRhamSec s U 3) (θc : ClosedCech (U.ι ≫ s) C₀ 3 0)
variable (hθ : θc.val = cechAug (U.ι ≫ s) C₀.open_ ⊤ (fun _ ↦ le_top) 3
  (deRhamMap (secPullback (f := U.ι) rfl (top_le_ι U)) 3 ω))

include hθ in
private theorem srcCochain_eq :
    (familyPullback (rfl : U.ι ≫ s = U.ι ≫ s) W T id hWT).totMap.f 3
        ((familyAugmentation (ambientSections s) W U hWU).f 3 ω) =
      (refinementMap (U.ι ≫ s) C₀ ⟨k, T, haff, hcov⟩ ρ hρ).f 3 θc.toTotal := by
  funext p q e α
  have hR := refinementMap_apply (U.ι ≫ s) C₀ ⟨k, T, haff, hcov⟩ ρ hρ 3 p q e θc.toTotal α
  refine Eq.trans ?_ hR.symm
  cases q with
  | zero =>
    have hd : p + 0 = 3 := e.down
    have hp : p = 3 := by omega
    subst hp
    have hS : θc.toTotal 3 0 e (ρ ∘ α) = θc.val (ρ ∘ α) :=
      congrFun ((cechDeRhamBicomplex (U.ι ≫ s) C₀).totSingle_self rfl θc.val) (ρ ∘ α)
    rw [hS, hθ]
    exact ((deRhamSecRes_comp_apply (U.ι ≫ s) _ _ 3 _).trans
      (deRhamSecRes_secPullback (f := U.ι) rfl _ _ _ _ 3 ω)).symm
  | succ q =>
    have hd : p + (q + 1) = 3 := e.down
    have hS : θc.toTotal p (q + 1) e = 0 :=
      dite_eq_right (fun h ↦ absurd h (by omega))
    rw [hS]
    exact (map_zero (deRhamMap (secPullback (f := U.ι) rfl
      (familyPullbackInter W T id hWT α)) p)).trans (map_zero _).symm

end SourceClass

section SourceClassCore

variable {K : Type} [CommRing K]

private theorem mapH_heq {A B B' : KComplex K} (hB : B = B')
    (Φ : KChainMap A B) (Φ' : KChainMap A B')
    (hΦ : HEq Φ Φ') (n : ℤ) (x : A.H n) : HEq (Φ.mapH n x) (Φ'.mapH n x) := by
  subst hB
  cases hΦ
  rfl

private theorem family_eq_cech {Y : Scheme} (t : Y ⟶ Spec (CommRingCat.of K)) {k : ℕ}
    (T : Fin k → Y.Opens) (haff : ∀ i, IsAffineOpen (T i)) (hcov : ⨆ i, T i = ⊤) :
    (familyBicomplex t T).tot = cechDeRhamComplex t ⟨k, T, haff, hcov⟩ :=
  congrArg KBicomplex.tot (rfl : familyBicomplex t T = cechDeRhamBicomplex t ⟨k, T, haff, hcov⟩)

/-- Cover independence of an augmented class, with every complex in Čech spelling. -/
private theorem srcClass_core {Y : Scheme} [Y.IsSeparated] (t : Y ⟶ Spec (CommRingCat.of K))
    (hZ : Nonempty (FinAffineCover Y)) (C₀ C : FinAffineCover Y)
    (ρ : Fin C.m → Fin C₀.m) (hρ : ∀ i, C.open_ i ≤ C₀.open_ (ρ i))
    {A : KComplex K} (Φ : KChainMap A (cechDeRhamComplex t C)) (a : A.obj 3)
    (hcl : A.d 3 a = 0) (θc : ClosedCech t C₀ 3 0)
    (hΦ : Φ.f 3 a = (refinementMap t C₀ C ρ hρ).f 3 θc.toTotal) :
    Φ.mapH 3 (A.mkH 3 a hcl) =
      (H_dR_equiv t hZ C 3).symm (H_dR_equiv t hZ C₀ 3 θc.toTotalClass) := by
  refine (KChainMap.mapH_mkH Φ 3 a hcl).trans ?_
  apply (H_dR_equiv t hZ C 3).injective
  rw [LinearEquiv.apply_symm_apply]
  have he := LinearEquiv.congr_fun (H_dR_equiv_comp_coverIso t hZ C₀ C 3) θc.toTotalClass
  refine Eq.trans ?_ he
  change H_dR_equiv t hZ C 3 _ = H_dR_equiv t hZ C 3 (coverIso t C₀ C 3 θc.toTotalClass)
  apply congrArg
  have hr := LinearMap.congr_fun (refinementMap_mapH_eq_coverIso t C₀ C ρ hρ 3) θc.toTotalClass
  refine Eq.trans ?_ hr
  refine Eq.trans ?_ (KChainMap.mapH_mkH _ _ _ _).symm
  exact mkH_congr _ _ _ _ hΦ _ _

end SourceClassCore

section SourceClassTransport

variable {K : Type} [CommRing K] {S : Scheme}

private theorem srcClass_generic (s : S ⟶ Spec (CommRingCat.of K)) (U : S.Opens)
    [U.toScheme.IsSeparated] (hZ : Nonempty (FinAffineCover U.toScheme))
    (C₀ : FinAffineCover U.toScheme) (j₀ : Fin C₀.m) (hj : ∀ V, V ≤ C₀.open_ j₀)
    (ω : deRhamSec s U 3) (θc : ClosedCech (U.ι ≫ s) C₀ 3 0)
    (hθ : θc.val = cechAug (U.ι ≫ s) C₀.open_ ⊤ (fun _ ↦ le_top) 3
      (deRhamMap (secPullback (f := U.ι) rfl (top_le_ι U)) 3 ω))
    {k : ℕ} (W : Fin k → S.Opens) (hWU : ∀ i, W i ≤ U)
    (T : Fin k → U.toScheme.Opens) (hWT : ∀ i, T i ≤ U.ι ⁻¹ᵁ W i)
    (haff : ∀ i, IsAffineOpen (T i)) (hcov : ⨆ i, T i = ⊤)
    (hcl : (familyBicomplex s W).tot.d 3
      ((familyAugmentation (ambientSections s) W U hWU).f 3 ω) = 0) :
    HEq ((familyPullback (rfl : U.ι ≫ s = U.ι ≫ s) W T id hWT).totMap.mapH 3
        ((familyBicomplex s W).tot.mkH 3
          ((familyAugmentation (ambientSections s) W U hWU).f 3 ω) hcl))
      ((H_dR_equiv (U.ι ≫ s) hZ ⟨k, T, haff, hcov⟩ 3).symm
        (H_dR_equiv (U.ι ≫ s) hZ C₀ 3 θc.toTotalClass)) :=
  (mapH_heq (family_eq_cech (U.ι ≫ s) T haff hcov)
    (familyPullback (rfl : U.ι ≫ s = U.ι ≫ s) W T id hWT).totMap
    (familyPullback (rfl : U.ι ≫ s = U.ι ≫ s) W T id hWT).totMap HEq.rfl 3 _).trans
    (heq_of_eq (srcClass_core (U.ι ≫ s) hZ C₀ ⟨k, T, haff, hcov⟩ (fun _ ↦ j₀) (fun i ↦ hj (T i))
      (familyPullback (rfl : U.ι ≫ s = U.ι ≫ s) W T id hWT).totMap
      ((familyAugmentation (ambientSections s) W U hWU).f 3 ω) hcl θc
      (srcCochain_eq s U W hWU T hWT haff hcov C₀ (fun _ ↦ j₀) (fun i ↦ hj (T i)) ω θc hθ)))

/-- The source class comparison, with the open, both structure maps, the form and the
class given up to propositional equality. -/
private theorem srcClass_transport (s₀ : S ⟶ Spec (CommRingCat.of K)) (U₀ : S.Opens)
    [U₀.toScheme.IsSeparated] (hZ₀ : Nonempty (FinAffineCover U₀.toScheme))
    (C₀ : FinAffineCover U₀.toScheme) (j₀ : Fin C₀.m) (hj : ∀ V, V ≤ C₀.open_ j₀)
    (ω₀ : deRhamSec s₀ U₀ 3) (θc : ClosedCech (U₀.ι ≫ s₀) C₀ 3 0)
    (hθ : θc.val = cechAug (U₀.ι ≫ s₀) C₀.open_ ⊤ (fun _ ↦ le_top) 3
      (deRhamMap (secPullback (f := U₀.ι) rfl (top_le_ι U₀)) 3 ω₀))
    (s : S ⟶ Spec (CommRingCat.of K)) (hs : s = s₀) (U : S.Opens) (hU : U = U₀)
    [U.toScheme.IsSeparated]
    (t : U.toScheme ⟶ Spec (CommRingCat.of K)) (ht : U.ι ≫ s = t)
    (hZ : Nonempty (FinAffineCover U.toScheme))
    {k : ℕ} (W : Fin k → S.Opens) (hWU : ∀ i, W i ≤ U)
    (T : Fin k → U.toScheme.Opens) (hWT : ∀ i, T i ≤ U.ι ⁻¹ᵁ W i)
    (haff : ∀ i, IsAffineOpen (T i)) (hcov : ⨆ i, T i = ⊤)
    (ω : deRhamSec s U 3) (hω : HEq ω ω₀)
    (hcl : (familyBicomplex s W).tot.d 3
      ((familyAugmentation (ambientSections s) W U hWU).f 3 ω) = 0)
    (x : H_dR t hZ 3) (hx : HEq x (H_dR_equiv (U₀.ι ≫ s₀) hZ₀ C₀ 3 θc.toTotalClass)) :
    HEq ((familyPullback ht W T id hWT).totMap.mapH 3
        ((familyBicomplex s W).tot.mkH 3
          ((familyAugmentation (ambientSections s) W U hWU).f 3 ω) hcl))
      ((H_dR_equiv t hZ ⟨k, T, haff, hcov⟩ 3).symm x) := by
  subst hs hU ht
  cases hω
  cases hx
  exact srcClass_generic s U hZ C₀ j₀ hj ω θc hθ W hWU T hWT haff hcov hcl

end SourceClassTransport

/-! ## Specialization to the affine overlap `X₀₁` -/

section OverlapWorld

/-- The ambient intersection normal data in the default coefficient presentation. -/
private def DA : IntersectionNormalData sAmbientXL CW.toAmbient iC (restrictedFamily .overlap) :=
  castNormalData (QcrGysinBTGlobalNormalInst.mvNormalData .overlap) sAmbientXL CW.toAmbient iC
    (restrictedFamily .overlap) rfl rfl rfl HEq.rfl rfl HEq.rfl HEq.rfl rfl HEq.rfl

private theorem hfO : X₀₁.ι ≫ sAmbientXL = overlapStructure := rfl

private theorem VO_amb_le (i : Fin (coverSize * CW.m)) :
    VO i ≤ X₀₁.ι ⁻¹ᵁ CW.toAmbient (vertexInnerIndex i) := by
  intro x hx
  exact hx.2

private theorem PO_le (i : Fin overlapCover.m) :
    overlapCover.open_ i ≤ X₀₁.ι ⁻¹ᵁ restrictedFamily .overlap (id i) := le_rfl

/-- The inclusion of the curve overlap into the generic curve. -/
private def gO : (iC ⁻¹ᵁ X₀₁).toScheme ⟶ QcrCurveIncidence.genericCurveScheme := (iC ⁻¹ᵁ X₀₁).ι

private theorem hsqO : gO ≫ iC = iO ≫ X₀₁.ι := (concreteCurveImmersion_fac .overlap).symm

private theorem hgO : gO ≫ (iC ≫ sAmbientXL) = iO ≫ overlapStructure := by
  rw [← Category.assoc, hsqO, Category.assoc]

private theorem hgN : (iC ⁻¹ᵁ concreteVertexOpen .overlap).ι ≫ (iC ≫ normalBase) =
    concreteCurveImmersion .overlap ≫ ((concreteVertexOpen .overlap).ι ≫ normalBase) := by
  rw [← Category.assoc, ← concreteCurveImmersion_fac, Category.assoc]

private theorem hVN (i : Fin (coverSize * CW.m)) :
    concreteVertexComplement .overlap i ≤
      (concreteVertexOpen .overlap).ι ⁻¹ᵁ CW.toAmbient (vertexInnerIndex i) := by
  intro x hx
  exact hx.2

private theorem normalNat_O :
    NormalNat hfO CW.toAmbient VO vertexInnerIndex VO_amb_le (restrictedFamily .overlap)
      overlapCover.open_ id PO_le hsqO hgO DA DO :=
  normalNat_cast2
    (@normalNat_transport GenericField _ _ _ _ _ normalBase _ (concreteVertexOpen .overlap).ι rfl
      _ _ CW.toAmbient (concreteVertexComplement .overlap) vertexInnerIndex hVN _
      (restrictedFamily .overlap) (concreteVertexCover .overlap).open_ (fun _ ↦ le_rfl)
      iC (concreteCurveImmersion .overlap) _
      (concreteCurveImmersion_fac .overlap).symm hgN _ _
      (QcrGysinBTGlobalNormalInst.mvNormalData .overlap))
    sAmbientXL X₀₁.ι hfO vertexInnerIndex VO_amb_le id PO_le gO hsqO hgO DA
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (castNormalData_heq _ _ _ _ _ rfl rfl rfl HEq.rfl rfl HEq.rfl HEq.rfl rfl HEq.rfl)

private theorem eq_mpr_heq {α β : Type} (h : α = β) (a : β) : HEq (h.mpr a) a := by
  subst h
  exact HEq.rfl

private theorem classTransport_heq {τ : Type}
    (G : ∀ (U : QcrCurveIncidence.genericCurveScheme.Opens)
      (_ : U = QcrTraceForm.curveOpen0 ⊓ QcrTraceForm.curveOpen1)
      (hZ : Nonempty (FinAffineCover U.toScheme)) (_ : τ),
      H_dR (U.ι ≫ QcrTraceForm.curveToK) hZ 3)
    (U : QcrCurveIncidence.genericCurveScheme.Opens)
    (hU : U = QcrTraceForm.curveOpen0 ⊓ QcrTraceForm.curveOpen1)
    (hZ : Nonempty (FinAffineCover U.toScheme))
    (hZ₀ : Nonempty (FinAffineCover (QcrTraceForm.curveOpen0 ⊓ QcrTraceForm.curveOpen1).toScheme))
    (θ : τ) : HEq (G U hU hZ θ) (G _ rfl hZ₀ θ) := by
  subst hU
  rfl

private theorem id_heq' {α : Type} (a : α) : HEq (@id α a) a := HEq.rfl

private theorem xO_heq (θ : OverlapSource) :
    HEq (xO θ) (QcrGysinBTCurveMVSign.curveOverlapThreeClass θ) := by
  unfold xO overlapThreeClass
  refine (id_heq' _).trans ?_
  refine (eq_mpr_heq _ _).trans ?_
  refine (eq_mpr_heq _ _).trans ?_
  refine (id_heq' _).trans ?_
  exact classTransport_heq _ _ overlap_preimage _
    ⟨QcrGysinBTCurveMVSign.curveMVQuad.CovUV⟩ θ

private theorem deRhamSec_commRing_eq {K : Type} {X : Scheme} {p : ℕ}
    {rK₁ rK₂ : CommRing K} (hrK : rK₁ = rK₂)
    {s₁ : X ⟶ Spec (@CommRingCat.of K rK₁)} {s₂ : X ⟶ Spec (@CommRingCat.of K rK₂)}
    (hs : HEq s₁ s₂) {O₁ O₂ : X.Opens} (hO : O₁ = O₂) :
    @deRhamSec K rK₁ X s₁ O₁ p = @deRhamSec K rK₂ X s₂ O₂ p := by
  subst hrK
  cases hs
  subst hO
  rfl

private theorem sec_heq_of_eq {K : Type} {X : Scheme}
    {rK₁ rK₂ : CommRing K} (hrK : rK₁ = rK₂)
    {s₁ : X ⟶ Spec (@CommRingCat.of K rK₁)} {s₂ : X ⟶ Spec (@CommRingCat.of K rK₂)}
    (hs : HEq s₁ s₂) {O₁ O₂ : X.Opens} (hO : O₁ = O₂) :
    @Sec K rK₁ X s₁ O₁ = @Sec K rK₂ X s₂ O₂ := by
  subst hrK
  cases hs
  subst hO
  rfl

private theorem sec_commRing_heq {K : Type} {X : Scheme}
    {rK₁ rK₂ : CommRing K} (hrK : rK₁ = rK₂)
    {s₁ : X ⟶ Spec (@CommRingCat.of K rK₁)} {s₂ : X ⟶ Spec (@CommRingCat.of K rK₂)}
    (hs : HEq s₁ s₂) {O₁ O₂ : X.Opens} (hO : O₁ = O₂) :
    HEq (@Sec.commRing K rK₁ X s₁ O₁) (@Sec.commRing K rK₂ X s₂ O₂) := by
  subst hrK
  cases hs
  subst hO
  rfl

private theorem sec_algebra_heq {K : Type} {X : Scheme}
    {rK₁ rK₂ : CommRing K} (hrK : rK₁ = rK₂)
    {s₁ : X ⟶ Spec (@CommRingCat.of K rK₁)} {s₂ : X ⟶ Spec (@CommRingCat.of K rK₂)}
    (hs : HEq s₁ s₂) {O₁ O₂ : X.Opens} (hO : O₁ = O₂) :
    HEq (@Sec.algebra K rK₁ X s₁ O₁) (@Sec.algebra K rK₂ X s₂ O₂) := by
  subst hrK
  cases hs
  subst hO
  rfl

/-- A restricted opaque transport of an identity map acts as the identity; every instance
is a variable, so no instance presentation is ever compared under a coercion. -/
private theorem restrict_transport_heq
    {K : Type} {sK : Semiring K}
    {A : Type} {mA : AddCommMonoid A} {MA : @Module K A sK mA}
    {B : Type} {mB : AddCommMonoid B} {MB : @Module K B sK mB}
    (g : @LinearMap K K sK sK (@RingHom.id K sK.toNonAssocSemiring) A B mA mB MA MB)
    (s : {F : @LinearMap K K sK sK (@RingHom.id K sK.toNonAssocSemiring) A B mA mB MA MB //
      F = g})
    (r : @LinearMap K K sK sK (@RingHom.id K sK.toNonAssocSemiring) B B mB mB MB MB)
    (hr : r = @LinearMap.id K B sK mB MB)
    (hg : HEq g (@LinearMap.id K A sK mA MA))
    (hB : B = A) (hm : HEq mB mA) (hM : HEq MB MA) (a : A) :
    HEq ((@LinearMap.comp K K K A B B sK sK sK mA mB mB MA MB MB
      (@RingHom.id K sK.toNonAssocSemiring) (@RingHom.id K sK.toNonAssocSemiring)
      (@RingHom.id K sK.toNonAssocSemiring) RingHomCompTriple.ids r s.val) a) a := by
  subst hB
  cases hm
  cases hM
  cases hg
  subst hr
  obtain ⟨F, hF⟩ := s
  subst hF
  rfl

private theorem omega_heq (θ : OverlapSource) :
    HEq (overlapSourceRestrict (le_refl X₀₁) θ) θ := by
  refine restrict_transport_heq QcrGysinBTGlobalNormalInst.overlapSourceTransport _ _
    (deRhamSecRes_id (iC ≫ normalBase) (iC ⁻¹ᵁ X₀₁) 3) ?_ ?_ ?_ ?_ θ
  · unfold QcrGysinBTGlobalNormalInst.overlapSourceTransport
    exact (eq_mpr_heq _ _).trans (eq_mpr_heq _ _)
  · exact deRhamSec_commRing_eq rfl (heq_of_eq QcrGysinBT.iC_comp_sAmbientXL) overlap_preimage
  · congr 1
    · exact sec_heq_of_eq rfl (heq_of_eq QcrGysinBT.iC_comp_sAmbientXL) overlap_preimage
    · exact sec_commRing_heq rfl (heq_of_eq QcrGysinBT.iC_comp_sAmbientXL) overlap_preimage
    · exact sec_algebra_heq rfl (heq_of_eq QcrGysinBT.iC_comp_sAmbientXL) overlap_preimage
  · congr 1
    · exact sec_heq_of_eq rfl (heq_of_eq QcrGysinBT.iC_comp_sAmbientXL) overlap_preimage
    · exact sec_commRing_heq rfl (heq_of_eq QcrGysinBT.iC_comp_sAmbientXL) overlap_preimage
    · exact sec_algebra_heq rfl (heq_of_eq QcrGysinBT.iC_comp_sAmbientXL) overlap_preimage

private theorem srcClass_O (θ : OverlapSource) :
    HEq ((srcFamilyPullback (restrictedFamily .overlap) overlapCover.open_ id PO_le hsqO
        hgO).totMap.mapH 3 (overlapSourceClass θ))
      ((H_dR_equiv (iO ≫ overlapStructure) hZO (normalSourceCover iO_isAffine iO_covers)
        3).symm (xO θ)) :=
  srcClass_transport QcrTraceForm.curveToK (QcrTraceForm.curveOpen0 ⊓ QcrTraceForm.curveOpen1)
    ⟨QcrGysinBTCurveMVSign.curveMVQuad.CovUV⟩ QcrGysinBTCurveMVSign.curveMVQuad.CovUV
    ⟨0, Nat.one_pos⟩ (fun _ x _ ↦ x.property)
    θ (QcrGysinBTCurveMVSign.curveOverlapThreeCocycle QcrGysinBTCurveMVSign.curveMVQuad.CovUV θ)
    rfl
    (iC ≫ sAmbientXL) QcrGysinBT.iC_comp_sAmbientXL (iC ⁻¹ᵁ X₀₁) overlap_preimage
    (iO ≫ overlapStructure) hgO hZO
    (fun i ↦ iC ⁻¹ᵁ restrictedFamily .overlap i) (fun _ ↦ iC.preimage_mono inf_le_left)
    (fun i ↦ iO ⁻¹ᵁ overlapCover.open_ i) (fun i ↦ sourceOpenPullback hsqO (PO_le i))
    iO_isAffine iO_covers
    (overlapSourceRestrict le_rfl θ) (omega_heq θ) (overlapSourceCochain_closed θ)
    (xO θ) (xO_heq θ)

/-! ## Final glue sealing `NormalClassStatement` -/

private theorem mvOuterNormalMap_eq_DA :
    QcrGysinBTGlobalNormalInst.mvOuterNormalMap .overlap =
      intersectionOuterNormalChainMap sAmbientXL CW.toAmbient iC DA :=
  eq_of_heq (normalMap_heq_cast (QcrGysinBTGlobalNormalInst.mvNormalData .overlap) rfl HEq.rfl)

private theorem overlapIdxRowPullback_comp :
    (idxRowPullback (Category.id_comp overlapStructure) overlapComplementFamily VO
        vertexInnerIndex VO_inner_le overlapCover.open_ overlapCover.open_ id
        (fun _ ↦ le_rfl)).comp overlapRowPullback =
      idxRowPullback hfO CW.toAmbient VO vertexInnerIndex VO_amb_le
        (restrictedFamily .overlap) overlapCover.open_ id PO_le :=
  rowPullback_comp hfO (Category.id_comp overlapStructure) hfO (Category.id_comp X₀₁.ι)
    CW.toAmbient overlapComplementFamily VO vertexInnerIndex
    (fun _ ↦ le_rfl) VO_inner_le VO_amb_le
    (restrictedFamily .overlap) overlapCover.open_ overlapCover.open_
    id PO_le id (fun _ ↦ le_rfl) id PO_le rfl

/-- Sealed proof of statement (C3): on the affine overlap `X₀₁`, the indexed row pullback of
the frozen overlap retained normal class agrees with the overlap vertex intersection normal
class. -/
theorem normalClassStatement_sealed : QcrGysinBTSourceCompC.NormalClassStatement := by
  intro θ
  let ΦO := idxRowPullback hfO CW.toAmbient VO vertexInnerIndex VO_amb_le
    (restrictedFamily .overlap) overlapCover.open_ id PO_le
  have h1 :
      (idxRowPullback (Category.id_comp overlapStructure) overlapComplementFamily VO
          vertexInnerIndex VO_inner_le overlapCover.open_ overlapCover.open_ id
          (fun _ ↦ le_rfl)).mapH 9 (overlapRowPullback.mapH 9 (overlapRetainedNormalClass θ)) =
        ΦO.mapH 9 (overlapRetainedNormalClass θ) := by
    have hc := LinearMap.congr_fun
      (KChainMap.mapH_comp
        (idxRowPullback (Category.id_comp overlapStructure) overlapComplementFamily VO
          vertexInnerIndex VO_inner_le overlapCover.open_ overlapCover.open_ id
          (fun _ ↦ le_rfl))
        overlapRowPullback 9)
      (overlapRetainedNormalClass θ)
    exact hc.symm.trans (congrArg (fun φ ↦ φ.mapH 9 (overlapRetainedNormalClass θ))
      overlapIdxRowPullback_comp)
  have h2 :
      ΦO.mapH 9 (overlapRetainedNormalClass θ) =
        ΦO.mapH ((3 : ℤ) + (6 : ℕ))
          (shiftCohomologyEquiv
            (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap)) 6 3
            ((intersectionOuterNormalChainMap sAmbientXL CW.toAmbient iC DA).mapH 3
              (overlapSourceClass θ))) := by
    refine congrArg (ΦO.mapH 9) ((overlapRetainedNormalClass_eq θ).trans ?_)
    exact congrArg
      (shiftCohomologyEquiv
        (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap)) 6 3)
      (congrArg (fun φ ↦ φ.mapH 3 (overlapSourceClass θ)) mvOuterNormalMap_eq_DA)
  have h3 :
      ΦO.mapH ((3 : ℤ) + (6 : ℕ))
          (shiftCohomologyEquiv
            (outerSupportedRow sAmbientXL CW.toAmbient (restrictedFamily .overlap)) 6 3
            ((intersectionOuterNormalChainMap sAmbientXL CW.toAmbient iC DA).mapH 3
              (overlapSourceClass θ))) =
        shiftCohomologyEquiv (outerSupportedRow overlapStructure VO overlapCover.open_) 6 3
          ((QcrGysinBTGlobalOuterGysin.shiftChainMap ΦO 6).mapH 3
            ((intersectionOuterNormalChainMap sAmbientXL CW.toAmbient iC DA).mapH 3
              (overlapSourceClass θ))) :=
    (QcrGysinBTGlobalOuterGysin.shiftCohomologyEquiv_natural ΦO 6 3
      ((intersectionOuterNormalChainMap sAmbientXL CW.toAmbient iC DA).mapH 3
        (overlapSourceClass θ))).symm
  have h4 :
      (QcrGysinBTGlobalOuterGysin.shiftChainMap ΦO 6).mapH 3
          ((intersectionOuterNormalChainMap sAmbientXL CW.toAmbient iC DA).mapH 3
            (overlapSourceClass θ)) =
        (intersectionOuterNormalChainMap overlapStructure VO iO DO).mapH 3
          ((srcFamilyPullback (restrictedFamily .overlap) overlapCover.open_ id PO_le hsqO
            hgO).totMap.mapH 3 (overlapSourceClass θ)) :=
    chain_mapH_square
      (intersectionOuterNormalChainMap sAmbientXL CW.toAmbient iC DA)
      (QcrGysinBTGlobalOuterGysin.shiftChainMap ΦO 6)
      (srcFamilyPullback (restrictedFamily .overlap) overlapCover.open_ id PO_le hsqO hgO).totMap
      (intersectionOuterNormalChainMap overlapStructure VO iO DO)
      normalNat_O 3 (overlapSourceClass θ)
  have h5 :
      (srcFamilyPullback (restrictedFamily .overlap) overlapCover.open_ id PO_le hsqO
          hgO).totMap.mapH 3 (overlapSourceClass θ) =
        (H_dR_equiv (iO ≫ overlapStructure) hZO (normalSourceCover iO_isAffine iO_covers)
          3).symm (xO θ) :=
    eq_of_heq (srcClass_O θ)
  exact heq_of_eq (h1.trans (h2.trans (h3.trans
    (congrArg (shiftCohomologyEquiv (outerSupportedRow overlapStructure VO overlapCover.open_) 6 3)
      (h4.trans
        (congrArg ((intersectionOuterNormalChainMap overlapStructure VO iO DO).mapH 3) h5))))))

end OverlapWorld

end QcrGysinBTSourceCompCN
