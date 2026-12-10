import Proposal.QcrGysinBTGlobalOuterMV
import Proposal.QcrGysinBTGlobalNormalInst

/-!
# Intersection normal maps on the projection Mayer–Vietoris square

The geometric diagram is obtained independently of normal coefficients.
The normal square below uses the unconditional intersection normal data.
-/

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrTraceFormInstance
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterMVClose QcrGysinBTGlobalOuterRestrictSeal
open QcrGysinBTGlobalOuterMVDone QcrGysinBTGlobalOuterMVConcrete
open QcrGysinBTGlobalOuterMVFinal QcrGysinBTGlobalOuterMVEnd
open QcrGysinBTGlobalEnlargeDet QcrGysinBTGlobalOuterNormal
open QcrGysinBTCurveCoverMV

namespace QcrGysinBTGlobalMVUncond

attribute [local instance 2000] CommRing.toCommSemiring CommSemiring.toSemiring CommRing.toRing

attribute [local irreducible] Sec Sec.commRing Sec.algebra KChainMap.mapH
attribute [local irreducible] H_dR H_dR_support KComplex.boundariesInCycles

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

section IndexedPullback

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable {m k : ℕ} (V : Fin m → X.Opens) (W : Fin k → Y.Opens)
variable (ρ : Fin k → Fin m) (hρ : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i))
variable {U : X.Opens} {T : Y.Opens} (hU : T ≤ f ⁻¹ᵁ U)

/-- Geometric pullback of an augmented column with an explicit inner index map. -/
def indexedAugFixedPullback :
    KBicomplexHom (augFixedBicomplex sX V U) (augFixedBicomplex sY W T) where
  map p q := match q with
    | 0 => deRhamMap (secPullback hf hU) p
    | q + 1 => (familyPullback hf (fixedFamily V U) (fixedFamily W T) ρ
        (fun i _x hx ↦ ⟨hU hx.1, hρ i hx.2⟩)).map p q
  commH p q x := by
    exact match q with
    | 0 => deRhamMap_diff _ p x
    | q + 1 => (familyPullback hf (fixedFamily V U) (fixedFamily W T) ρ
        (fun i _x hx ↦ ⟨hU hx.1, hρ i hx.2⟩)).commH p q x
  commV p q x := by
    cases q with
    | zero =>
      funext α
      exact (deRhamSecRes_secPullback hf
        (opensInter_le (fixedFamily V U) (ρ ∘ α) 0 |>.trans inf_le_left)
        (opensInter_le (fixedFamily W T) α 0 |>.trans inf_le_left)
        (familyPullbackInter (fixedFamily V U) (fixedFamily W T) ρ
          (fun i _x hx ↦ ⟨hU hx.1, hρ i hx.2⟩) α) hU p x).symm
    | succ q =>
      exact (familyPullback hf (fixedFamily V U) (fixedFamily W T) ρ
        (fun i _x hx ↦ ⟨hU hx.1, hρ i hx.2⟩)).commV p q x

/-- Indexed inner pullback commutes with restriction of the outer open. -/
def indexedAugSectionsPullback :
    BicomplexSectionsPullback (f := f) (augSections sX V) (augSections sY W) where
  app {_ _} h := indexedAugFixedPullback hf V W ρ hρ h
  natural {U U' T T'} hU hT h h' p q x := by
    cases q with
    | zero => exact deRhamSecRes_secPullback hf hU hT h' h p x
    | succ q =>
      funext β
      exact deRhamSecRes_secPullback hf
        (refinementInter (fixedFamily V U) (fixedFamily V U') id
          (fun i ↦ inf_le_inf_right (V i) hU) (ρ ∘ β))
        (refinementInter (fixedFamily W T) (fixedFamily W T') id
          (fun i ↦ inf_le_inf_right (W i) hT) β)
        (familyPullbackInter (fixedFamily V U') (fixedFamily W T') ρ
          (fun i _x hx ↦ ⟨h' hx.1, hρ i hx.2⟩) β)
        (familyPullbackInter (fixedFamily V U) (fixedFamily W T) ρ
          (fun i _x hx ↦ ⟨h hx.1, hρ i hx.2⟩) β) p (x (ρ ∘ β))

/-- Indexed pullback on the retained normal target, including its displacement. -/
def indexedNormalTargetPullback :
    SectionsPullback (f := f) (normalTarget sX V) (normalTarget sY W) where
  app a {_ _} h := (((indexedAugSectionsPullback hf V W ρ hρ).row 3).total).app (6 + a) h
  comm a {_ _} h x := (((indexedAugSectionsPullback hf V W ρ hρ).row 3).total).comm (6 + a) h x
  natural a {_ _ _ _} hU hT h h' x :=
    (((indexedAugSectionsPullback hf V W ρ hρ).row 3).total).natural (6 + a) hU hT h h' x

def indexedOuterRowPullback (P : FinAffineCover X) (Q : FinAffineCover Y)
    (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i)) :=
  (((indexedAugSectionsPullback hf V W ρ hρ).row 3).total.outer P.open_ Q.open_ τ hτ).totMap

private theorem indexedNormalTargetOuter_pullback (P : FinAffineCover X) (Q : FinAffineCover Y)
    (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i)) :
    (((((indexedAugSectionsPullback hf V W ρ hρ).row 3).total.outer
      P.open_ Q.open_ τ hτ).shiftRow 6).totMap).comp
        (normalTargetOuter sX V P.open_).totMap =
      (normalTargetOuter sY W Q.open_).totMap.comp
        ((indexedNormalTargetPullback hf V W ρ hρ).outer P.open_ Q.open_ τ hτ).totMap := by
  exact KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat _ => rfl

end IndexedPullback

section PullbackComposition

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
private theorem formsPullback_comp_res {U U' : A.Opens} {T : B.Opens} {R : C.Opens}
    (hU : U' ≤ U) (hT : T ≤ f ⁻¹ᵁ U) (hR : R ≤ g ⁻¹ᵁ T) (hR' : R ≤ k ⁻¹ᵁ U')
    (p : ℕ) (x : deRhamSec sA U p) :
    deRhamMap (secPullback hg hR) p (deRhamMap (secPullback hf hT) p x) =
      deRhamMap (secPullback hk hR') p (deRhamSecRes sA hU p x) := by
  have hc : deRhamMap (secPullback hg hR) p (deRhamMap (secPullback hf hT) p x) =
      deRhamMap (secPullback hk (hR'.trans (k.preimage_mono hU))) p x := by
    rw [← deRhamMap_comp_apply]
    apply congrArg (fun φ ↦ deRhamMap φ p x)
    apply AlgHom.ext
    intro a
    change (f.appLE _ _ _ ≫ g.appLE _ _ _).hom a = (k.appLE _ _ _).hom a
    rw [Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr hcomp _ _ _ _ a
  exact hc.trans (by
    simpa only [deRhamSecRes_id, LinearMap.id_apply] using
      deRhamSecRes_secPullback hk hU (le_refl R) hR'
        (hR'.trans (k.preimage_mono hU)) p x)

variable {m n : ℕ} (V : Fin m → A.Opens) (W : Fin n → B.Opens) (R : Fin n → C.Opens)
variable (ρ : Fin n → Fin m)
variable (hV : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i))
variable (hW : ∀ i, R i ≤ g ⁻¹ᵁ W i) (hR : ∀ i, R i ≤ k ⁻¹ᵁ V (ρ i))

include hcomp in
private theorem indexedColumn_comp_res {U U' : A.Opens} {T : B.Opens} {S : C.Opens}
    (hU : U' ≤ U) (hT : T ≤ f ⁻¹ᵁ U) (hS : S ≤ g ⁻¹ᵁ T) (hS' : S ≤ k ⁻¹ᵁ U') (p : ℕ) :
    ((indexedAugFixedPullback hg W R id hW hS).colMap p).comp
        ((indexedAugFixedPullback hf V W ρ hV hT).colMap p) =
      ((indexedAugFixedPullback hk V R ρ hR hS').colMap p).comp
        ((augFixedBicomplexRes sA V hU).colMap p) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat q =>
    apply LinearMap.ext
    intro x
    cases q with
    | zero => exact formsPullback_comp_res hf hg hk hcomp hU hT hS hS' p x
    | succ q =>
      funext β
      exact formsPullback_comp_res hf hg hk hcomp
        (refinementInter (fixedFamily V U) (fixedFamily V U') id
          (fun i ↦ inf_le_inf_right (V i) hU) (ρ ∘ β))
        (familyPullbackInter (fixedFamily V U) (fixedFamily W T) ρ
          (fun i _x hx ↦ ⟨hT hx.1, hV i hx.2⟩) β)
        (familyPullbackInter (fixedFamily W T) (fixedFamily R S) id
          (fun i _x hx ↦ ⟨hS hx.1, hW i hx.2⟩) β)
        (familyPullbackInter (fixedFamily V U') (fixedFamily R S) ρ
          (fun i _x hx ↦ ⟨hS' hx.1, hR i hx.2⟩) β) p (x (ρ ∘ β))

include hcomp in
private theorem indexedRow_comp_res {U U' : A.Opens} {T : B.Opens} {S : C.Opens}
    (hU : U' ≤ U) (hT : T ≤ f ⁻¹ᵁ U) (hS : S ≤ g ⁻¹ᵁ T) (hS' : S ≤ k ⁻¹ᵁ U')
    (a : ℕ) (x : (cohomologyRow (augFixedBicomplex sA V U) 3).totObj a) :
    (cohomologyRowMap (indexedAugFixedPullback hg W R id hW hS) 3).totMap.f a
        ((cohomologyRowMap (indexedAugFixedPullback hf V W ρ hV hT) 3).totMap.f a x) =
      (cohomologyRowMap (indexedAugFixedPullback hk V R ρ hR hS') 3).totMap.f a
        ((cohomologyRowMap (augFixedBicomplexRes sA V hU) 3).totMap.f a x) := by
  funext p q e β
  have he := congrArg (fun φ ↦ φ.mapH 3)
    (indexedColumn_comp_res hf hg hk hcomp V W R ρ hV hW hR hU hT hS hS' p)
  simp only [KChainMap.mapH_comp] at he
  exact LinearMap.congr_fun he (x p q e β)

include hcomp in
/-- The retained-row pullbacks compose, in the form used by section pullbacks. -/
private theorem normalTargetPullback_comp_res {U U' : A.Opens} {T : B.Opens} {S : C.Opens}
    (hU : U' ≤ U) (hT : T ≤ f ⁻¹ᵁ U) (hS : S ≤ g ⁻¹ᵁ T) (hS' : S ≤ k ⁻¹ᵁ U')
    (a : ℕ) (x : ((normalTarget sA V).sections a).obj U) :
    (normalTargetPullback hg W R hW).app a hS
        ((indexedNormalTargetPullback hf V W ρ hV).app a hT x) =
      (indexedNormalTargetPullback hk V R ρ hR).app a hS'
        (((normalTarget sA V).sections a).res hU x) :=
  indexedRow_comp_res hf hg hk hcomp V W R ρ hV hW hR hU hT hS hS' (6 + a) x

end PullbackComposition

section SourcePullbackComposition

variable {K : Type} [CommRing K] {X Y Y' ZX ZY ZY' : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {sY' : Y' ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} {r : Y' ⟶ Y} {f' : Y' ⟶ X}
variable {iX : ZX ⟶ X} {iY : ZY ⟶ Y} {iY' : ZY' ⟶ Y'}
variable {g : ZY ⟶ ZX} {q : ZY' ⟶ ZY} {g' : ZY' ⟶ ZX}
variable (hsq : g ≫ iX = iY ≫ f) (hg : g ≫ (iX ≫ sX) = iY ≫ sY)
variable (hsqr : q ≫ iY = iY' ≫ r) (hgr : q ≫ (iY ≫ sY) = iY' ≫ sY')
variable (hsq' : g' ≫ iX = iY' ≫ f') (hg' : g' ≫ (iX ≫ sX) = iY' ≫ sY')
variable (hcomp : q ≫ g = g')

include hcomp in
/-- The source pullbacks compose, in the form used by section pullbacks. -/
private theorem sourceSectionsPullback_comp_res {U U' : X.Opens} {T : Y.Opens} {T' : Y'.Opens}
    (hU : U' ≤ U) (hT : T ≤ f ⁻¹ᵁ U) (hT' : T' ≤ r ⁻¹ᵁ T) (hU' : T' ≤ f' ⁻¹ᵁ U')
    (a : ℕ) (x : ((sourceSectionsComplex sX iX).sections a).obj U) :
    (sourceSectionsPullback hsqr hgr).app a hT' ((sourceSectionsPullback hsq hg).app a hT x) =
      (sourceSectionsPullback hsq' hg').app a hU'
        (((sourceSectionsComplex sX iX).sections a).res hU x) :=
  formsPullback_comp_res hg hgr hg' hcomp (iX.preimage_mono hU) (sourceOpenPullback hsq hT)
    (sourceOpenPullback hsqr hT') (sourceOpenPullback hsq' hU') a x

end SourcePullbackComposition

section IntersectionTransport

variable {K : Type} [CommRing K]

private theorem inverseNaturality {A B C E : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup E]
    [Module K A] [Module K B] [Module K C] [Module K E]
    (e : A ≃ₗ[K] B) (f : C ≃ₗ[K] E) (u : A →ₗ[K] C) (v : B →ₗ[K] E)
    (h : ∀ x, v (e x) = f (u x)) (x : B) :
    f.symm (v x) = u (e.symm x) := by
  apply f.injective
  simpa only [LinearEquiv.apply_symm_apply] using h (e.symm x)

private theorem transportedSquare {A B C E L M N O : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup E]
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
    [Module K A] [Module K B] [Module K C] [Module K E]
    [Module K L] [Module K M] [Module K N] [Module K O]
    (e : A ≃ₗ[K] B) (f : C ≃ₗ[K] E) (r : A →ₗ[K] C) (s : B →ₗ[K] E)
    (D : A →ₗ[K] L) (D' : C →ₗ[K] M) (P : L →ₗ[K] N) (Q : M →ₗ[K] O)
    (t : L →ₗ[K] M) (u : N →ₗ[K] O)
    (hs : ∀ x, s (e x) = f (r x)) (ht : ∀ x, u (P x) = Q (t x))
    (hD : ∀ x, D' (r x) = t (D x)) (x : B) :
    Q (D' (f.symm (s x))) = u (P (D (e.symm x))) := by
  rw [inverseNaturality e f r s hs, hD, ← ht]

/-- Reindex intersection data along a propositional equality of index families.

`IntersectionSectionData` is an abbreviation, so a definitional change of its index family is
only checked after unfolding to sections; this cast keeps that comparison at the two leaves. -/
def castIntersectionData {X : Scheme} {A B : SectionsComplex K X} {p q : ℕ}
    {P : Fin p → X.Opens} (D : IntersectionSectionData A B P) (Q : Fin q → X.Opens)
    (hp : p = q) (hP : HEq P Q) : IntersectionSectionData A B Q := by
  subst hp
  cases hP
  exact D

variable {X Y : Scheme} {f : Y ⟶ X}
variable {A B : SectionsComplex K X} {C E : SectionsComplex K Y}
variable (F : SectionsPullback (f := f) A C) (G : SectionsPullback (f := f) B E)
variable {k : ℕ} (W : Fin k → X.Opens) (T : Fin k → Y.Opens)
variable (hWT : ∀ i, T i ≤ f ⁻¹ᵁ W i)
variable (hback : ∀ b c (α : Fin (b + 1) → Fin k) (β : Fin (c + 1) → Fin k),
  opensInter T β ≤ opensInter T α → opensInter W β ≤ opensInter W α)
variable (hbij : ∀ a b (α : Fin (b + 1) → Fin k),
  Function.Bijective (F.app a (familyPullbackInter W T id hWT α)))

private def sourceSlotEquiv (a b : ℕ) (α : Fin (b + 1) → Fin k) :=
  LinearEquiv.ofBijective (F.app a (familyPullbackInter W T id hWT α)) (hbij a b α)

/-- Transport intersection data through invertible source pullbacks. -/
def transportIntersectionSectionData (D : IntersectionSectionData A B W) :
    IntersectionSectionData C E T where
  map a b α := (G.app a (familyPullbackInter W T id hWT α)).comp
    ((D.map a b α).comp (sourceSlotEquiv F W T hWT hbij a b α).symm.toLinearMap)
  diff a b α η := by
    let e := sourceSlotEquiv F W T hWT hbij a b α
    let e' := sourceSlotEquiv F W T hWT hbij (a + 1) b α
    have hi : e'.symm (C.d a (opensInter T α) η) =
        A.d a (opensInter W α) (e.symm η) :=
      inverseNaturality e e' (A.d a _) (C.d a _)
        (fun x ↦ (F.comm a (familyPullbackInter W T id hWT α) x).symm) η
    exact (G.comm a (familyPullbackInter W T id hWT α) (D.map a b α (e.symm η))).symm.trans
      ((congrArg (G.app (a + 1) (familyPullbackInter W T id hWT α))
        (D.diff a b α (e.symm η))).trans
          (congrArg (fun x ↦ G.app (a + 1) (familyPullbackInter W T id hWT α)
            (D.map (a + 1) b α x)) hi.symm))
  res a b c α β h η := by
    let e := sourceSlotEquiv F W T hWT hbij a b α
    let e' := sourceSlotEquiv F W T hWT hbij a c β
    have hi : e'.symm ((C.sections a).res h η) =
        (A.sections a).res (hback b c α β h) (e.symm η) :=
      inverseNaturality e e' ((A.sections a).res (hback b c α β h))
        ((C.sections a).res h)
        (F.natural a (hback b c α β h) h
          (familyPullbackInter W T id hWT α) (familyPullbackInter W T id hWT β)) η
    exact (congrArg (fun x ↦ G.app a (familyPullbackInter W T id hWT β)
      (D.map a c β x)) hi).trans
        ((congrArg (G.app a (familyPullbackInter W T id hWT β))
          (D.res a b c α β (hback b c α β h) (e.symm η))).trans
            (G.natural a (hback b c α β h) h (familyPullbackInter W T id hWT α)
              (familyPullbackInter W T id hWT β) (D.map a b α (e.symm η))).symm)

private theorem transportIntersectionSectionData_refinement {l : ℕ} (P : Fin l → X.Opens)
    (ρ : Fin k → Fin l) (hρ : ∀ i, W i ≤ P (ρ i))
    (D : IntersectionSectionData A B P) (D' : IntersectionSectionData A B W)
    (hPT : ∀ i, T i ≤ f ⁻¹ᵁ P (ρ i))
    (hD : D.Compatible D' ρ hρ) (a b : ℕ) (α : Fin (b + 1) → Fin k) η :
    (transportIntersectionSectionData F G W T hWT hback hbij D').map a b α
        (F.app a (familyPullbackInter P T ρ hPT α) η) =
      G.app a (familyPullbackInter P T ρ hPT α) (D.map a b (ρ ∘ α) η) := by
  let hA := refinementInter P W ρ hρ α
  let hVia := familyPullbackInter W T id hWT α
  let hDirect := familyPullbackInter P T ρ hPT α
  let e := sourceSlotEquiv F W T hWT hbij a b α
  have hs : F.app a hDirect η = F.app a hVia ((A.sections a).res hA η) := by
    simpa only [(C.sections a).res_id] using
      F.natural a hA (le_refl (opensInter T α)) hDirect hVia η
  have hi : e.symm (F.app a hDirect η) = (A.sections a).res hA η := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hs
  change G.app a hVia (D'.map a b α (e.symm (F.app a hDirect η))) = _
  rw [hi, hD a b α η]
  have ht : G.app a hDirect (D.map a b (ρ ∘ α) η) =
      G.app a hVia ((B.sections a).res hA (D.map a b (ρ ∘ α) η)) := by
    simpa only [(E.sections a).res_id] using
      G.natural a hA (le_refl (opensInter T α)) hDirect hVia (D.map a b (ρ ∘ α) η)
  exact ht.symm

/-- Two transports along compatible pullbacks commute with restriction. -/
private theorem transportIntersectionSectionData_restrict
    {Y' : Scheme} {f' : Y' ⟶ X} {r : Y' ⟶ Y} {C' E' : SectionsComplex K Y'}
    (F' : SectionsPullback (f := f') A C') (G' : SectionsPullback (f := f') B E')
    (S : SectionsPullback (f := r) C C') (R : SectionsPullback (f := r) E E')
    (W' : Fin k → X.Opens) (T' : Fin k → Y'.Opens)
    (hWT' : ∀ i, T' i ≤ f' ⁻¹ᵁ W' i)
    (hback' : ∀ b c (α : Fin (b + 1) → Fin k) (β : Fin (c + 1) → Fin k),
      opensInter T' β ≤ opensInter T' α → opensInter W' β ≤ opensInter W' α)
    (hbij' : ∀ a b (α : Fin (b + 1) → Fin k),
      Function.Bijective (F'.app a (familyPullbackInter W' T' id hWT' α)))
    (hW : ∀ i, W' i ≤ W i) (hT : ∀ i, T' i ≤ r ⁻¹ᵁ T i)
    (D : IntersectionSectionData A B W) (D' : IntersectionSectionData A B W')
    (hD : D.Compatible D' id hW)
    (hS : ∀ a b (α : Fin (b + 1) → Fin k) x,
      S.app a (familyPullbackInter T T' id hT α)
          (F.app a (familyPullbackInter W T id hWT α) x) =
        F'.app a (familyPullbackInter W' T' id hWT' α)
          ((A.sections a).res (refinementInter W W' id hW α) x))
    (hR : ∀ a b (α : Fin (b + 1) → Fin k) x,
      R.app a (familyPullbackInter T T' id hT α)
          (G.app a (familyPullbackInter W T id hWT α) x) =
        G'.app a (familyPullbackInter W' T' id hWT' α)
          ((B.sections a).res (refinementInter W W' id hW α) x))
    (a b : ℕ) (α : Fin (b + 1) → Fin k) η :
    (transportIntersectionSectionData F' G' W' T' hWT' hback' hbij' D').map a b α
        (S.app a (familyPullbackInter T T' id hT α) η) =
      R.app a (familyPullbackInter T T' id hT α)
        ((transportIntersectionSectionData F G W T hWT hback hbij D).map a b (id ∘ α) η) :=
  transportedSquare (sourceSlotEquiv F W T hWT hbij a b α)
    (sourceSlotEquiv F' W' T' hWT' hbij' a b α)
    ((A.sections a).res (refinementInter W W' id hW α))
    (S.app a (familyPullbackInter T T' id hT α))
    (D.map a b α) (D'.map a b α)
    (G.app a (familyPullbackInter W T id hWT α)) (G'.app a (familyPullbackInter W' T' id hWT' α))
    ((B.sections a).res (refinementInter W W' id hW α))
    (R.app a (familyPullbackInter T T' id hT α))
    (hS a b α) (hR a b α) (hD a b α) η

end IntersectionTransport

section Geometry

-- Zero coefficients instantiate only the coefficient-independent geometric fields.
-- The actual normal map is assembled separately from `mvNormalData`.
private def zeroNormalData {K : Type} [CommRing K] {X Z : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (i : Z ⟶ X) (hZ : Nonempty (FinAffineCover Z)) {k : ℕ} (W : Fin k → X.Opens) :
    CoherentNormalData s V i hZ W where
  map _ _ := 0
  diff _ _ _ := (map_zero _).trans rfl
  res _ {_ _} _ _ := (map_zero _).symm

private theorem zeroNormalData_rowSlot {K : Type} [CommRing K] {X Z : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (i : Z ⟶ X) (hZ : Nonempty (FinAffineCover Z)) {k : ℕ} (W : Fin k → X.Opens)
    (a : ℕ) (U : X.Opens) (x : deRhamSec (i ≫ s) (i ⁻¹ᵁ U) a) :
    (zeroNormalData s V i hZ W).rowSlot a U x = 0 := by
  exact map_zero ((rowInsert (augFixedBicomplex s V U) (a + 3) (6 + a) (by omega)).comp
    (augCoherentEquiv s V (a + 3) U).symm.toLinearMap)

private def geometryCoefficients (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    ConcreteNormalData v :=
  zeroNormalData (concreteVertexStructure v) (concreteVertexComplement v)
    (concreteCurveImmersion v) ⟨concreteSourceCover v⟩ (concreteVertexCover v).open_

private theorem geometryCompatible {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
    (h : concreteVertexOpen w ≤ concreteVertexOpen v) :
    concreteNormalCompatible h geometryCoefficients := by
  intro a U T hT x
  dsimp only [geometryCoefficients]
  rw [zeroNormalData_rowSlot, zeroNormalData_rowSlot]
  exact map_zero _

private theorem geometryCompatibility : ConcreteNormalCompatibility geometryCoefficients where
  left := geometryCompatible (v := .union) (w := .left) le_sup_left
  right := geometryCompatible (v := .union) (w := .right) le_sup_right
  overlap_left := geometryCompatible (v := .left) (w := .overlap) inf_le_left
  overlap_right := geometryCompatible (v := .right) (w := .overlap) inf_le_right

/-- The frozen eight-square geometry, with no coefficient hypotheses. -/
def geometricOuterMVDiagram : OuterMVDiagram (concreteMVVertex geometryCoefficients) :=
  concreteOuterMVDiagram geometryCoefficients geometryCompatibility

/-- The frozen comparison to canonical supported excision, without hypotheses. -/
def geometricSupportSquareMap :
    geometricOuterMVDiagram.support.square.Map concreteSupportExcisionMap.chainMap.fiber :=
  concreteSupportSquareMap geometryCoefficients geometryCompatibility

end Geometry

section VertexTransport

-- The projection diagram and the normal coefficients use two presentations of
-- `CommRing GenericField`, and `IntersectionSectionData` is an abbreviation: a mismatch in
-- its parameters is only resolved after unfolding to sections.  This section is therefore
-- phrased over `normalBase` throughout, with the coefficient presentation of `normalBase` as
-- the synthesized one; the two presentations meet in `castNormalData` and at chain-map level.
attribute [local instance 2000] Field.toCommRing

private theorem openDeRhamPullback_bijective_over {K : Type} [CommRing K] {S : Scheme}
    (s : S ⟶ Spec (CommRingCat.of K)) (N U : S.Opens) (hU : U ≤ N)
    {t : N.toScheme ⟶ Spec (CommRingCat.of K)} (ht : N.ι ≫ s = t)
    {T : N.toScheme.Opens} (he : T = N.ι ⁻¹ᵁ U) (h : T ≤ N.ι ⁻¹ᵁ U) (a : ℕ) :
    Function.Bijective (deRhamMap (secPullback ht h) a) := by
  subst t
  exact openDeRhamPullback_bijective_of_eq s N U hU he h a

private theorem vertexSource_over (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    (iC ⁻¹ᵁ concreteVertexOpen v).ι ≫ (iC ≫ normalBase) =
      concreteCurveImmersion v ≫ concreteVertexStructure v := by
  rw [← Category.assoc, ← concreteCurveImmersion_fac, Category.assoc]
  rfl

private theorem vertexSourceBase_over (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    Scheme.Opens.ι _ ≫ (iC ≫ normalBase) =
      concreteCurveImmersion v ≫ ((concreteVertexOpen v).ι ≫ normalBase) :=
  vertexSource_over v

private theorem ambientRestriction_over {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
    (h : concreteVertexOpen w ≤ concreteVertexOpen v) :
    concreteAmbientRestriction h ≫ ((concreteVertexOpen v).ι ≫ normalBase) =
      (concreteVertexOpen w).ι ≫ normalBase :=
  concreteAmbientRestriction_over h

private theorem curveRestriction_over {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
    (h : concreteVertexOpen w ≤ concreteVertexOpen v) :
    concreteCurveRestriction h ≫
        (concreteCurveImmersion v ≫ ((concreteVertexOpen v).ι ≫ normalBase)) =
      concreteCurveImmersion w ≫ ((concreteVertexOpen w).ι ≫ normalBase) :=
  concreteCurveRestriction_over h

private def vertexSourcePullback (v : QcrGysinBTGlobalOuterMVDone.Vertex) :=
  sourceSectionsPullback (iY := concreteCurveImmersion v)
    (concreteCurveImmersion_fac v).symm (vertexSourceBase_over v)

/-- The complement refinement retains the original complement index as second factor. -/
def vertexInnerIndex (i : Fin (coverSize * CW.m)) : Fin CW.m :=
  (finProdFinEquiv.symm i).2

private theorem vertexInner_le (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (i : Fin (coverSize * CW.m)) :
    concreteVertexComplement v i ≤ (concreteVertexOpen v).ι ⁻¹ᵁ CW.toAmbient (vertexInnerIndex i) := by
  intro x hx
  exact hx.2

private def vertexTargetPullback (v : QcrGysinBTGlobalOuterMVDone.Vertex) :=
  indexedNormalTargetPullback (sX := normalBase) (f := (concreteVertexOpen v).ι) rfl
    CW.toAmbient (concreteVertexComplement v) vertexInnerIndex (vertexInner_le v)

/-- The cover of a vertex, indexed by `Fin coverSize` for all four vertices at once. -/
private def vertexOpens (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    Fin coverSize → (concreteVertexOpen v).toScheme.Opens :=
  (concreteVertexCover v).open_

private theorem vertexOuter_le (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (i : Fin coverSize) :
    vertexOpens v i ≤
      (concreteVertexOpen v).ι ⁻¹ᵁ restrictedFamily (concreteCoverVertex v) i := le_rfl

private theorem vertexInter_le (v : QcrGysinBTGlobalOuterMVDone.Vertex) {b : ℕ}
    (α : Fin (b + 1) → Fin coverSize) :
    opensInter (restrictedFamily (concreteCoverVertex v)) α ≤ concreteVertexOpen v :=
  (opensInter_le _ α 0).trans (inf_le_left.trans (concreteVertexOpen_eq v).ge)

private theorem vertexInter_reflect (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (b c : ℕ) (α : Fin (b + 1) → Fin coverSize) (β : Fin (c + 1) → Fin coverSize)
    (h : opensInter (vertexOpens v) β ≤ opensInter (vertexOpens v) α) :
    opensInter (restrictedFamily (concreteCoverVertex v)) β ≤
      opensInter (restrictedFamily (concreteCoverVertex v)) α := by
  change opensInter (fun i ↦ (concreteVertexOpen v).ι ⁻¹ᵁ
    restrictedFamily (concreteCoverVertex v) i) β ≤
      opensInter (fun i ↦ (concreteVertexOpen v).ι ⁻¹ᵁ
        restrictedFamily (concreteCoverVertex v) i) α at h
  rw [preimageInter, preimageInter] at h
  intro x hx
  exact @h ⟨x, vertexInter_le v β hx⟩ hx

private theorem vertexSourceInter_eq (v : QcrGysinBTGlobalOuterMVDone.Vertex) {b : ℕ}
    (α : Fin (b + 1) → Fin coverSize) :
    concreteCurveImmersion v ⁻¹ᵁ opensInter (vertexOpens v) α =
      (iC ⁻¹ᵁ concreteVertexOpen v).ι ⁻¹ᵁ
        (iC ⁻¹ᵁ opensInter (restrictedFamily (concreteCoverVertex v)) α) := by
  change concreteCurveImmersion v ⁻¹ᵁ opensInter
    (fun i ↦ (concreteVertexOpen v).ι ⁻¹ᵁ restrictedFamily (concreteCoverVertex v) i) α = _
  rw [preimageInter, ← Scheme.Hom.comp_preimage, concreteCurveImmersion_fac,
    Scheme.Hom.comp_preimage]

private theorem vertexSource_bijective (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (a b : ℕ) (α : Fin (b + 1) → Fin coverSize) :
    Function.Bijective ((vertexSourcePullback v).app a
      (familyPullbackInter (restrictedFamily (concreteCoverVertex v))
        (vertexOpens v) id (vertexOuter_le v) α)) := by
  exact openDeRhamPullback_bijective_over (iC ≫ normalBase)
    (iC ⁻¹ᵁ concreteVertexOpen v)
    (iC ⁻¹ᵁ opensInter (restrictedFamily (concreteCoverVertex v)) α)
    (iC.preimage_mono (vertexInter_le v α)) (vertexSourceBase_over v)
    (vertexSourceInter_eq v α) _ a

/-- The transported intersection data, indexed by `Fin coverSize` like its ambient source. -/
private def vertexCoreData (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    IntersectionNormalData ((concreteVertexOpen v).ι ≫ normalBase) (concreteVertexComplement v)
      (concreteCurveImmersion v) (vertexOpens v) :=
  transportIntersectionSectionData (vertexSourcePullback v) (vertexTargetPullback v)
    (restrictedFamily (concreteCoverVertex v)) (vertexOpens v) (vertexOuter_le v)
    (vertexInter_reflect v) (vertexSource_bijective v)
    (QcrGysinBTGlobalNormalInst.mvNormalData (concreteCoverVertex v))

/-- Transport intersection normal data along propositional equalities of every parameter,
including the presentation of the coefficient ring.

`IntersectionNormalData` is an abbreviation: a definitional change of a parameter is only
checked after unfolding to sections, whereas these equalities are checked at the leaves. -/
def castNormalData {K : Type} {c c' : CommRing K} {X Z X' Z' : Scheme}
    {s : X ⟶ Spec (@CommRingCat.of K c)} {m k : ℕ} {V : Fin m → X.Opens} {i : Z ⟶ X}
    {P : Fin k → X.Opens} (D : @IntersectionNormalData K c X Z s m V i k P)
    (s' : X' ⟶ Spec (@CommRingCat.of K c')) {m' : ℕ} (V' : Fin m' → X'.Opens) (i' : Z' ⟶ X')
    {k' : ℕ} (P' : Fin k' → X'.Opens)
    (hc : c = c') (hX : X = X') (hZ : Z = Z') (hs : HEq s s') (hm : m = m') (hV : HEq V V')
    (hi : HEq i i') (hk : k = k') (hP : HEq P P') :
    @IntersectionNormalData K c' X' Z' s' m' V' i' k' P' := by
  subst hc hX hZ hm hk
  cases hs
  cases hV
  cases hi
  cases hP
  exact D

/-- The unconditional intersection normal data on each actual open vertex scheme, in the
presentation of the frozen geometric vertex. -/
def vertexNormalData (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    IntersectionNormalData (concreteMVVertex geometryCoefficients v).s
      (concreteMVVertex geometryCoefficients v).V (concreteMVVertex geometryCoefficients v).i
      (concreteMVVertex geometryCoefficients v).P.open_ :=
  castNormalData (vertexCoreData v) (concreteMVVertex geometryCoefficients v).s
    (concreteMVVertex geometryCoefficients v).V (concreteMVVertex geometryCoefficients v).i
    (concreteMVVertex geometryCoefficients v).P.open_ rfl rfl rfl HEq.rfl rfl HEq.rfl HEq.rfl rfl HEq.rfl

private theorem ambientVertex_refinement {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
    (h : concreteVertexOpen w ≤ concreteVertexOpen v) (i : Fin coverSize) :
    restrictedFamily (concreteCoverVertex w) i ≤ restrictedFamily (concreteCoverVertex v) i :=
  restrictedFamily_refinement
    (((concreteVertexOpen_eq w).ge.trans h).trans (concreteVertexOpen_eq v).le) i

private theorem vertexOpens_restrict {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
    (h : concreteVertexOpen w ≤ concreteVertexOpen v) (i : Fin coverSize) :
    vertexOpens w i ≤ concreteAmbientRestriction h ⁻¹ᵁ vertexOpens v i :=
  concreteCover_restrict h i

private theorem vertexCoreData_compatible {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
    (h : concreteVertexOpen w ≤ concreteVertexOpen v)
    (a b : ℕ) (α : Fin (b + 1) → Fin coverSize) η :
    (vertexCoreData w).map a b α
        ((sourceSectionsPullback (iX := concreteCurveImmersion v) (iY := concreteCurveImmersion w)
            (concreteRestriction_square h) (curveRestriction_over h)).app a
          (familyPullbackInter (vertexOpens v) (vertexOpens w) id (vertexOpens_restrict h) α) η) =
      (normalTargetPullback (ambientRestriction_over h)
        (concreteVertexComplement v) (concreteVertexComplement w) (concreteComplement_restrict h)).app a
          (familyPullbackInter (vertexOpens v) (vertexOpens w) id (vertexOpens_restrict h) α)
          ((vertexCoreData v).map a b (id ∘ α) η) :=
  transportIntersectionSectionData_restrict (vertexSourcePullback v) (vertexTargetPullback v)
    (restrictedFamily (concreteCoverVertex v)) (vertexOpens v) (vertexOuter_le v)
    (vertexInter_reflect v) (vertexSource_bijective v)
    (vertexSourcePullback w) (vertexTargetPullback w)
    (sourceSectionsPullback (iX := concreteCurveImmersion v) (iY := concreteCurveImmersion w)
      (concreteRestriction_square h) (curveRestriction_over h))
    (normalTargetPullback (ambientRestriction_over h)
      (concreteVertexComplement v) (concreteVertexComplement w) (concreteComplement_restrict h))
    (restrictedFamily (concreteCoverVertex w)) (vertexOpens w) (vertexOuter_le w)
    (vertexInter_reflect w) (vertexSource_bijective w)
    (ambientVertex_refinement h) (vertexOpens_restrict h)
    (QcrGysinBTGlobalNormalInst.mvNormalData (concreteCoverVertex v))
    (QcrGysinBTGlobalNormalInst.mvNormalData (concreteCoverVertex w))
    (regularIntersectionNormalData_compatible QcrGysinBTGlobalNormalInst.ambientMatrixInvariant
      (restrictedFamily (concreteCoverVertex v)) (restrictedFamily (concreteCoverVertex w))
      (fun _ α ↦ restrictedInter_isAffine (concreteCoverVertex v) α)
      (fun _ α ↦ restrictedInter_isAffine (concreteCoverVertex w) α)
      (fun _ α ↦ restrictedInter_regular_data (concreteCoverVertex v) α)
      (fun _ α ↦ restrictedInter_regular_data (concreteCoverVertex w) α)
      id (ambientVertex_refinement h))
    (fun a _ α x ↦ sourceSectionsPullback_comp_res (iY := concreteCurveImmersion v)
      (iY' := concreteCurveImmersion w) (concreteCurveImmersion_fac v).symm
      (vertexSourceBase_over v) (concreteRestriction_square h) (curveRestriction_over h)
      (concreteCurveImmersion_fac w).symm (vertexSourceBase_over w)
      (Scheme.homOfLE_ι _ (iC.preimage_mono h))
      (refinementInter (restrictedFamily (concreteCoverVertex v))
        (restrictedFamily (concreteCoverVertex w)) id (ambientVertex_refinement h) α)
      (familyPullbackInter (restrictedFamily (concreteCoverVertex v))
        (vertexOpens v) id (vertexOuter_le v) α)
      (familyPullbackInter (vertexOpens v) (vertexOpens w) id (vertexOpens_restrict h) α)
      (familyPullbackInter (restrictedFamily (concreteCoverVertex w))
        (vertexOpens w) id (vertexOuter_le w) α) a x)
    (fun a _ α x ↦ normalTargetPullback_comp_res (sA := normalBase) rfl (ambientRestriction_over h)
      rfl (Scheme.homOfLE_ι _ h) CW.toAmbient (concreteVertexComplement v)
      (concreteVertexComplement w) vertexInnerIndex (vertexInner_le v)
      (concreteComplement_restrict h) (vertexInner_le w)
      (refinementInter (restrictedFamily (concreteCoverVertex v))
        (restrictedFamily (concreteCoverVertex w)) id (ambientVertex_refinement h) α)
      (familyPullbackInter (restrictedFamily (concreteCoverVertex v))
        (vertexOpens v) id (vertexOuter_le v) α)
      (familyPullbackInter (vertexOpens v) (vertexOpens w) id (vertexOpens_restrict h) α)
      (familyPullbackInter (restrictedFamily (concreteCoverVertex w))
        (vertexOpens w) id (vertexOuter_le w) α) a x)
    a b α η

end VertexTransport

section NormalChainPullback

variable {K : Type} [CommRing K] {X Y ZX ZY : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable {m : ℕ} (V : Fin m → X.Opens) (W : Fin m → Y.Opens)
variable (hV : ∀ i, W i ≤ f ⁻¹ᵁ V i)
variable (P : FinAffineCover X) (Q : FinAffineCover Y)
variable (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i))
variable {iX : ZX ⟶ X} {iY : ZY ⟶ Y} {g : ZY ⟶ ZX}
variable (hsq : g ≫ iX = iY ≫ f) (hg : g ≫ (iX ≫ sX) = iY ≫ sY)
variable (DX : IntersectionNormalData sX V iX P.open_)
variable (DY : IntersectionNormalData sY W iY Q.open_)
variable (hN : ∀ a b (α : Fin (b + 1) → Fin Q.m) η,
  DY.map a b α ((sourceSectionsPullback hsq hg).app a
    (familyPullbackInter P.open_ Q.open_ τ hτ α) η) =
    (normalTargetPullback hf V W hV).app a (familyPullbackInter P.open_ Q.open_ τ hτ α)
      (DX.map a b (τ ∘ α) η))

include hN in
private theorem intersectionNormalOuter_pullback :
    ((normalTargetPullback hf V W hV).outer P.open_ Q.open_ τ hτ).totMap.comp
        DX.outerBicomplexMap.totMap =
      DY.outerBicomplexMap.totMap.comp
        ((sourceSectionsPullback hsq hg).outer P.open_ Q.open_ τ hτ).totMap := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext a b e α
    exact (hN a b α (x a b e (τ ∘ α))).symm

include hN in
/-- Strict geometric naturality needs normal coefficients only on intersections. -/
theorem intersectionOuterNormalChainMap_pullback :
    (QcrGysinBTGlobalOuterGysin.shiftChainMap (outerRowPullback hf V W hV P Q τ hτ) 6).comp
        (intersectionOuterNormalChainMap sX V iX DX) =
      (intersectionOuterNormalChainMap sY W iY DY).comp
        (sourceFamilyPullback P Q τ hτ hsq hg).totMap := by
  dsimp only [intersectionOuterNormalChainMap, outerRowPullback]
  rw [← KChainMap.comp_assoc, ← KChainMap.comp_assoc, ← KChainMap.comp_assoc,
    QcrGysinBTGlobalOuterGysin.shiftRowIncl_natural]
  rw [KChainMap.comp_assoc (shiftRowIncl (((augSections sY W).row 3).total.outer Q.open_) 6),
    normalTargetOuter_pullback]
  simp only [KChainMap.comp_assoc]
  apply congrArg (fun φ ↦
    (shiftRowIncl (((augSections sY W).row 3).total.outer Q.open_) 6).comp
      ((normalTargetOuter sY W Q.open_).totMap.comp φ))
  rw [← KChainMap.comp_assoc,
    intersectionNormalOuter_pullback hf V W hV P Q τ hτ hsq hg DX DY hN,
    KChainMap.comp_assoc, ← sourceFamilyComparison_pullback P Q τ hτ hsq hg]

/-- The same naturality, for data indexed by families propositionally equal to the covers. -/
private theorem intersectionOuterNormalChainMap_pullback_cast {p q : ℕ}
    (P' : Fin p → X.Opens) (Q' : Fin q → Y.Opens) (τ' : Fin q → Fin p)
    (hτ' : ∀ i, Q' i ≤ f ⁻¹ᵁ P' (τ' i))
    (hp : p = P.m) (hP : HEq P' P.open_) (hq : q = Q.m) (hQ : HEq Q' Q.open_) (hτe : HEq τ' τ)
    (DX' : IntersectionNormalData sX V iX P') (DY' : IntersectionNormalData sY W iY Q')
    (hN' : ∀ a b (α : Fin (b + 1) → Fin q) η,
      DY'.map a b α ((sourceSectionsPullback hsq hg).app a
        (familyPullbackInter P' Q' τ' hτ' α) η) =
        (normalTargetPullback hf V W hV).app a (familyPullbackInter P' Q' τ' hτ' α)
          (DX'.map a b (τ' ∘ α) η)) :
    (QcrGysinBTGlobalOuterGysin.shiftChainMap (outerRowPullback hf V W hV P Q τ hτ) 6).comp
        (intersectionOuterNormalChainMap sX V iX (castIntersectionData DX' P.open_ hp hP)) =
      (intersectionOuterNormalChainMap sY W iY (castIntersectionData DY' Q.open_ hq hQ)).comp
        (sourceFamilyPullback P Q τ hτ hsq hg).totMap := by
  subst hp hq
  cases hP
  cases hQ
  cases hτe
  exact intersectionOuterNormalChainMap_pullback hf V W hV P Q τ hτ hsq hg DX' DY' hN'

end NormalChainPullback

section IndexedNormalChainPullback

variable {K : Type} [CommRing K] {X Y ZX ZY : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable {m k : ℕ} (V : Fin m → X.Opens) (W : Fin k → Y.Opens)
variable (ρ : Fin k → Fin m) (hV : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i))
variable (P : FinAffineCover X) (Q : FinAffineCover Y)
variable (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i))
variable {iX : ZX ⟶ X} {iY : ZY ⟶ Y} {g : ZY ⟶ ZX}
variable (hsq : g ≫ iX = iY ≫ f) (hg : g ≫ (iX ≫ sX) = iY ≫ sY)
variable (DX : IntersectionNormalData sX V iX P.open_)
variable (DY : IntersectionNormalData sY W iY Q.open_)
variable (hN : ∀ a b (α : Fin (b + 1) → Fin Q.m) η,
  DY.map a b α ((sourceSectionsPullback hsq hg).app a
    (familyPullbackInter P.open_ Q.open_ τ hτ α) η) =
    (indexedNormalTargetPullback hf V W ρ hV).app a
      (familyPullbackInter P.open_ Q.open_ τ hτ α) (DX.map a b (τ ∘ α) η))

include hN in
private theorem indexedIntersectionNormalOuter_pullback :
    ((indexedNormalTargetPullback hf V W ρ hV).outer P.open_ Q.open_ τ hτ).totMap.comp
        DX.outerBicomplexMap.totMap =
      DY.outerBicomplexMap.totMap.comp
        ((sourceSectionsPullback hsq hg).outer P.open_ Q.open_ τ hτ).totMap := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext a b e α
    exact (hN a b α (x a b e (τ ∘ α))).symm

include hN in
private theorem indexedIntersectionOuterNormalChainMap_pullback :
    (QcrGysinBTGlobalOuterGysin.shiftChainMap (indexedOuterRowPullback hf V W ρ hV P Q τ hτ) 6).comp
        (intersectionOuterNormalChainMap sX V iX DX) =
      (intersectionOuterNormalChainMap sY W iY DY).comp
        (sourceFamilyPullback P Q τ hτ hsq hg).totMap := by
  dsimp only [intersectionOuterNormalChainMap, indexedOuterRowPullback]
  rw [← KChainMap.comp_assoc, ← KChainMap.comp_assoc, ← KChainMap.comp_assoc,
    QcrGysinBTGlobalOuterGysin.shiftRowIncl_natural]
  rw [KChainMap.comp_assoc (shiftRowIncl (((augSections sY W).row 3).total.outer Q.open_) 6),
    indexedNormalTargetOuter_pullback]
  simp only [KChainMap.comp_assoc]
  apply congrArg (fun φ ↦
    (shiftRowIncl (((augSections sY W).row 3).total.outer Q.open_) 6).comp
      ((normalTargetOuter sY W Q.open_).totMap.comp φ))
  rw [← KChainMap.comp_assoc,
    indexedIntersectionNormalOuter_pullback hf V W ρ hV P Q τ hτ hsq hg DX DY hN,
    KChainMap.comp_assoc, ← sourceFamilyComparison_pullback P Q τ hτ hsq hg]

/-- The indexed naturality, for target data on a family propositionally equal to the cover. -/
private theorem indexedIntersectionOuterNormalChainMap_pullback_cast {q : ℕ}
    (Q' : Fin q → Y.Opens) (τ' : Fin q → Fin P.m) (hτ' : ∀ i, Q' i ≤ f ⁻¹ᵁ P.open_ (τ' i))
    (hq : q = Q.m) (hQ : HEq Q' Q.open_) (hτe : HEq τ' τ)
    (DY' : IntersectionNormalData sY W iY Q')
    (hN' : ∀ a b (α : Fin (b + 1) → Fin q) η,
      DY'.map a b α ((sourceSectionsPullback hsq hg).app a
        (familyPullbackInter P.open_ Q' τ' hτ' α) η) =
        (indexedNormalTargetPullback hf V W ρ hV).app a
          (familyPullbackInter P.open_ Q' τ' hτ' α) (DX.map a b (τ' ∘ α) η)) :
    (QcrGysinBTGlobalOuterGysin.shiftChainMap (indexedOuterRowPullback hf V W ρ hV P Q τ hτ) 6).comp
        (intersectionOuterNormalChainMap sX V iX DX) =
      (intersectionOuterNormalChainMap sY W iY (castIntersectionData DY' Q.open_ hq hQ)).comp
        (sourceFamilyPullback P Q τ hτ hsq hg).totMap := by
  subst hq
  cases hQ
  cases hτe
  exact indexedIntersectionOuterNormalChainMap_pullback hf V W ρ hV P Q τ hτ hsq hg DX DY' hN'

end IndexedNormalChainPullback

section NormalSquareGysin

attribute [local implicit_reducible] SquareOn.square SquareMapLaws.map
  QcrGysinBTGlobalOuterMVSeal.shiftSixSquare

variable {K : Type} [CommRing K]

private theorem normalClass_pullback {A B R S : KComplex K}
    (f : KChainMap A B) (r : KChainMap R S)
    (F : KChainMap A (shiftComplex R 6)) (G : KChainMap B (shiftComplex S 6))
    (h : (QcrGysinBTGlobalOuterGysin.shiftChainMap r 6).comp F = G.comp f)
    (n : ℤ) (x : A.H n) :
    r.mapH (n + 6) (shiftCohomologyEquiv R 6 n (F.mapH n x)) =
      shiftCohomologyEquiv S 6 n (G.mapH n (f.mapH n x)) := by
  have hn := congrArg (fun φ ↦ φ.mapH n x) h
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hn
  exact (QcrGysinBTGlobalOuterGysin.shiftCohomologyEquiv_natural r 6 n (F.mapH n x)).symm.trans
    (congrArg (shiftCohomologyEquiv S 6 n) hn)

private def normalFiberGysin (v : NormalVertex K)
    (F : KChainMap v.source (shiftComplex v.row 6)) (n : ℕ) :=
  (supportedRowFiberEquiv v.s v.V v.P.open_ v.concentrated (n + 6)).toLinearMap.comp
    ((shiftCohomologyEquiv v.row 6 n).toLinearMap.comp (F.mapH n))

private def normalGlobalGysin (v : NormalVertex K)
    (F : KChainMap v.source (shiftComplex v.row 6)) (n : ℕ) :
    v.sourceClass n →ₗ[K] v.supportClass (n + 6) :=
  (v.augmentationSupportEquiv (n + 6)).toLinearMap.comp
    ((normalFiberGysin v F n).comp (v.sourceEquiv n).symm.toLinearMap)

private theorem intersectionGysin_eq_normalGlobalGysin (v : NormalVertex K)
    (D : IntersectionNormalData v.s v.V v.i v.P.open_) (n : ℕ) :
    QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData (hZ := v.hZ) v.s v.U v.V
      v.vle v.vaff v.vcov v.P v.ρ v.hρ D v.concentrated v.zaff v.zcov v.hX v.hU n =
      normalGlobalGysin v (intersectionOuterNormalChainMap v.s v.V v.i D) n := rfl

private def normalRowSupportEquiv (v : NormalVertex K) (n : ℤ) :
    v.row.H n ≃ₗ[K] v.supportClass n :=
  (supportedRowFiberEquiv v.s v.V v.P.open_ v.concentrated n).trans
    (v.augmentationSupportEquiv n)

private def rowSupportPullback (v w : NormalVertex K) (R : KChainMap v.row w.row) (n : ℤ) :
    v.supportClass n →ₗ[K] w.supportClass n :=
  (normalRowSupportEquiv w n).toLinearMap.comp
    ((R.mapH n).comp (normalRowSupportEquiv v n).symm.toLinearMap)

private theorem normalGlobalGysin_apply (v : NormalVertex K)
    (F : KChainMap v.source (shiftComplex v.row 6)) (n : ℕ) (α : v.sourceClass n) :
    normalGlobalGysin v F n α = normalRowSupportEquiv v (n + 6)
      (shiftCohomologyEquiv v.row 6 n (F.mapH n ((v.sourceEquiv n).symm α))) := rfl

private theorem normalGlobalGysin_restrict_row (v w : NormalVertex K)
    (f : KChainMap v.source w.source) (R : KChainMap v.row w.row)
    (F : KChainMap v.source (shiftComplex v.row 6)) (G : KChainMap w.source (shiftComplex w.row 6))
    (hN : (QcrGysinBTGlobalOuterGysin.shiftChainMap R 6).comp F = G.comp f)
    (n : ℕ) (r : v.sourceClass n →ₗ[K] w.sourceClass n)
    (hr : ∀ α, f.mapH n ((v.sourceEquiv n).symm α) = (w.sourceEquiv n).symm (r α))
    (α : v.sourceClass n) :
    rowSupportPullback v w R (n + 6) (normalGlobalGysin v F n α) =
      normalGlobalGysin w G n (r α) := by
  rw [normalGlobalGysin_apply, normalGlobalGysin_apply]
  change normalRowSupportEquiv w (n + 6)
    (R.mapH (n + 6) ((normalRowSupportEquiv v (n + 6)).symm
      (normalRowSupportEquiv v (n + 6)
        (shiftCohomologyEquiv v.row 6 n (F.mapH n ((v.sourceEquiv n).symm α)))))) = _
  rw [LinearEquiv.symm_apply_apply]
  apply congrArg (normalRowSupportEquiv w (n + 6))
  exact (normalClass_pullback f R F G hN n ((v.sourceEquiv n).symm α)).trans
    (congrArg (fun y ↦ shiftCohomologyEquiv w.row 6 n (G.mapH n y)) (hr α))

private def transportSupportClass (v : NormalVertex K) {C : KComplex K}
    (q : KChainMap v.support C) (n : ℤ) {A : Type} [AddCommGroup A] [Module K A]
    (e : C.H n ≃ₗ[K] A) : v.supportClass n →ₗ[K] A :=
  e.toLinearMap.comp ((q.mapH n).comp (v.supportEquiv n).symm.toLinearMap)

variable {v : QcrGysinBTGlobalOuterMVDone.Vertex → NormalVertex K} (M : OuterMVDiagram v)
variable (N : M.source.square.Map (QcrGysinBTGlobalOuterMVSeal.shiftSixSquare M.row.square))

private theorem normalFiberGysin_mv (n : ℕ) (x : (v .overlap).source.H n) :
    normalFiberGysin (v .union) N.a (n + 1)
        (mayerVietorisConnecting M.source.square M.source_excision n x) =
      mayerVietorisConnecting M.augmentation.map.fiber M.augmentation_excision (n + 6)
        (normalFiberGysin (v .overlap) N.d n x) :=
  (congrArg (supportedRowFiberEquiv (v .union).s (v .union).V
    (v .union).P.open_ (v .union).concentrated ((n : ℤ) + 6 + 1))
      (outerNormalSquareMap_mv M.source.square M.row.square N
        M.source_excision M.row_excision M.shift_excision n x)).trans
    (M.supportedRowFiberEquiv_mv (n + 6)
      (shiftCohomologyEquiv (v .overlap).row 6 n (N.d.mapH n x)))

private theorem normalGlobalGysin_fiber_apply (w : NormalVertex K)
    (F : KChainMap w.source (shiftComplex w.row 6)) (n : ℕ) (α : w.sourceClass n) :
    normalGlobalGysin w F n α =
      w.augmentationSupportEquiv (n + 6) (normalFiberGysin w F n ((w.sourceEquiv n).symm α)) := rfl

private theorem sourceConnecting_apply (n : ℕ) (α : (v .overlap).sourceClass n) :
    M.sourceConnecting n α =
      (v .union).sourceEquiv (n + 1)
        (mayerVietorisConnecting M.source.square M.source_excision n
          (((v .overlap).sourceEquiv n).symm α)) := rfl

private theorem normalGlobalGysin_mv (n : ℕ) (α : (v .overlap).sourceClass n) :
    normalGlobalGysin (v .union) N.a (n + 1) (M.sourceConnecting n α) =
      M.supportedConnecting (n + 6) (normalGlobalGysin (v .overlap) N.d n α) := by
  rw [normalGlobalGysin_fiber_apply, normalGlobalGysin_fiber_apply, sourceConnecting_apply,
    LinearEquiv.symm_apply_apply, normalFiberGysin_mv M N]
  exact M.augmentationFiberToSupportEquiv_mv (n + 6)
    (normalFiberGysin (v .overlap) N.d n (((v .overlap).sourceEquiv n).symm α))

variable {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {U V : X.Opens} {U' V' : Y.Opens}
variable {QX : ExcisionCoverQuad U V} {QY : ExcisionCoverQuad U' V'}
variable (E : SupportExcisionCoverMap sX sY QX QY)
variable (hX : U ⊔ V = ⊤) (hY : U' ⊔ V' = ⊤)

private theorem normalGlobalGysin_mv_canonical (q : M.support.square.Map E.chainMap.fiber)
    (n : ℕ) (α : (v .overlap).sourceClass n) :
    transportSupportClass (v .union) q.a ((n + 6) + 1) (E.globalEquiv ((n + 6) + 1))
        (normalGlobalGysin (v .union) N.a (n + 1) (M.sourceConnecting n α)) =
      supportedMayerVietorisConnecting E hX hY (n + 6)
        (transportSupportClass (v .overlap) q.d (n + 6) (E.overlapEquiv (n + 6))
          (normalGlobalGysin (v .overlap) N.d n α)) := by
  rw [normalGlobalGysin_mv M N]
  change E.globalEquiv ((n + 6) + 1)
    (q.a.mapH ((n + 6) + 1)
      (((v .union).supportEquiv ((n + 6) + 1)).symm
        ((v .union).supportEquiv ((n + 6) + 1)
          (mayerVietorisConnecting M.support.square M.support_excision (n + 6)
            (((v .overlap).supportEquiv (n + 6)).symm
              (normalGlobalGysin (v .overlap) N.d n α)))))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact complementFamilyFiber_mv E hX hY q M.support_excision (n + 6)
    (((v .overlap).supportEquiv (n + 6)).symm (normalGlobalGysin (v .overlap) N.d n α))

end NormalSquareGysin

section SourceClasses

variable {K : Type} [CommRing K] {X Y ZX ZY : Scheme} [ZX.IsSeparated] [ZY.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} {iX : ZX ⟶ X} {iY : ZY ⟶ Y} {g : ZY ⟶ ZX}

/-- Naturality of two cohomology comparisons, for chain maps and comparisons given on
propositionally equal presentations of the complexes.  The two presentations of a source
complex are then identified once by the kernel, instead of under every application. -/
private theorem mapH_symm_natural {A A' B B' : KComplex K} {SA SB : Type}
    [AddCommGroup SA] [Module K SA] [AddCommGroup SB] [Module K SB] {n : ℤ}
    (φ : KChainMap A B) (ψ : KChainMap A' B')
    (eA : A.H n ≃ₗ[K] SA) (eA' : A'.H n ≃ₗ[K] SA) (eB : B.H n ≃ₗ[K] SB) (eB' : B'.H n ≃ₗ[K] SB)
    (hA : A = A') (hB : B = B') (heA : HEq eA eA') (heB : HEq eB eB') (hφ : HEq φ ψ)
    (r : SA →ₗ[K] SB)
    (hr : r = eB'.toLinearMap ∘ₗ ψ.mapH n ∘ₗ eA'.symm.toLinearMap) (α : SA) :
    φ.mapH n (eA.symm α) = eB.symm (r α) := by
  subst hA hB
  cases heA
  cases heB
  cases hφ
  subst hr
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- The source comparison of a vertex is the canonical one, on the other presentation. -/
private theorem sourceEquiv_heq (v : NormalVertex K) (n : ℕ) :
    HEq (v.sourceEquiv n)
      (H_dR_equiv (v.i ≫ v.s) v.hZ (normalSourceCover v.zaff v.zcov) n) := HEq.rfl

private theorem sourceClassPullback_natural
    (P : FinAffineCover X) (Q : FinAffineCover Y) (τ : Fin Q.m → Fin P.m)
    (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i))
    (hsq : g ≫ iX = iY ≫ f) (hg : g ≫ (iX ≫ sX) = iY ≫ sY)
    (haffX : ∀ i, IsAffineOpen (iX ⁻¹ᵁ P.open_ i))
    (hsrcX : ⨆ i, iX ⁻¹ᵁ P.open_ i = ⊤)
    (haffY : ∀ i, IsAffineOpen (iY ⁻¹ᵁ Q.open_ i))
    (hsrcY : ⨆ i, iY ⁻¹ᵁ Q.open_ i = ⊤)
    (hZX : Nonempty (FinAffineCover ZX)) (hZY : Nonempty (FinAffineCover ZY)) (n : ℕ)
    (eX : (familyBicomplex (iX ≫ sX) fun i ↦ iX ⁻¹ᵁ P.open_ i).tot.H n ≃ₗ[K]
      H_dR (iX ≫ sX) hZX n)
    (heX : HEq eX (H_dR_equiv (iX ≫ sX) hZX (normalSourceCover haffX hsrcX) n))
    (eY : (familyBicomplex (iY ≫ sY) fun i ↦ iY ⁻¹ᵁ Q.open_ i).tot.H n ≃ₗ[K]
      H_dR (iY ≫ sY) hZY n)
    (heY : HEq eY (H_dR_equiv (iY ≫ sY) hZY (normalSourceCover haffY hsrcY) n))
    (α : H_dR (iX ≫ sX) hZX n) :
    (sourceFamilyPullback P Q τ hτ hsq hg).totMap.mapH n (eX.symm α) =
      eY.symm (H_dR_pullback hg hZY hZX n α) :=
  mapH_symm_natural (sourceFamilyPullback P Q τ hτ hsq hg).totMap
    (pullbackChainMap hg (normalSourceCover haffY hsrcY) (normalSourceCover haffX hsrcX)
      τ (fun i ↦ sourceOpenPullback hsq (hτ i)))
    eX (H_dR_equiv (iX ≫ sX) hZX (normalSourceCover haffX hsrcX) n)
    eY (H_dR_equiv (iY ≫ sY) hZY (normalSourceCover haffY hsrcY) n)
    rfl rfl heX heY
    (heq_of_eq (sourceFamilyPullback_eq_pullbackChainMap P Q τ hτ hsq hg haffX hsrcX haffY hsrcY))
    _ (H_dR_pullback_eq_pullbackChainMap hg hZY hZX
      (normalSourceCover haffY hsrcY) (normalSourceCover haffX hsrcX) τ
      (fun i ↦ sourceOpenPullback hsq (hτ i)) n) α

end SourceClasses

section GlobalMV

attribute [local irreducible] geometryCoefficients geometricSupportSquareMap
  normalGlobalGysin rowSupportPullback transportSupportClass H_dR_equiv concreteSupportExcisionMap
  intersectionOuterNormalChainMap
attribute [local implicit_reducible] concreteMVVertex concreteVertexCover FinAffineCover.ofOpensFamily
  concreteVertexOpen concreteCoverVertex concreteCurveImmersion concreteSourceCover normalSourceCover
  concreteSourceRestriction concreteCoverSystem

-- A notation, not an abbreviation: the four vertices must stay syntactically equal to the
-- vertices of `geometricOuterMVDiagram`, or unification unfolds both sides before comparing.
local notation "geometryVertex" => concreteMVVertex geometryCoefficients

/-- The actual normal chain map on an open vertex. -/
def vertexNormalMap (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    KChainMap (geometryVertex v).source (shiftComplex (geometryVertex v).row 6) :=
  intersectionOuterNormalChainMap (geometryVertex v).s (geometryVertex v).V (geometryVertex v).i
    (vertexNormalData v)

private theorem vertexNormalRestriction {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
    (h : concreteVertexOpen w ≤ concreteVertexOpen v) :
    (QcrGysinBTGlobalOuterGysin.shiftChainMap (concreteRowRestriction h geometryCoefficients) 6).comp
        (vertexNormalMap v) =
      (vertexNormalMap w).comp (concreteSourceRestriction h geometryCoefficients) :=
  (intersectionOuterNormalChainMap_pullback_cast (ambientRestriction_over h)
    (concreteVertexComplement v) (concreteVertexComplement w) (concreteComplement_restrict h)
    (concreteVertexCover v) (concreteVertexCover w) id (concreteCover_restrict h)
    (concreteRestriction_square h) (curveRestriction_over h)
    (vertexOpens v) (vertexOpens w) id (vertexOpens_restrict h)
    rfl HEq.rfl rfl HEq.rfl HEq.rfl
    (vertexCoreData v) (vertexCoreData w) (vertexCoreData_compatible h) :)

attribute [local irreducible] vertexNormalData
attribute [local implicit_reducible] geometricOuterMVDiagram concreteOuterMVDiagram
  SquareOn.square SquareMapLaws.map QcrGysinBTGlobalOuterMVSeal.shiftSixSquare

/-- The four unconditional normal maps on the frozen geometric source and row squares. -/
def unconditionalNormalSquareMap : geometricOuterMVDiagram.source.square.Map
    (QcrGysinBTGlobalOuterMVSeal.shiftSixSquare geometricOuterMVDiagram.row.square) where
  a := vertexNormalMap .union
  b := vertexNormalMap .left
  c := vertexNormalMap .right
  d := vertexNormalMap .overlap
  comm_f := (vertexNormalRestriction (v := .union) (w := .left) le_sup_left).symm
  comm_k := (vertexNormalRestriction (v := .right) (w := .overlap) inf_le_right).symm
  comm_g := (vertexNormalRestriction (v := .union) (w := .right) le_sup_right).symm
  comm_h := (vertexNormalRestriction (v := .left) (w := .overlap) inf_le_left).symm

attribute [local irreducible] geometricOuterMVDiagram

/-- Supported Gysin from the transported unconditional intersection data. -/
def vertexGlobalGysin (j : QcrGysinBTGlobalOuterMVDone.Vertex) (n : ℕ) :
    (geometryVertex j).sourceClass n →ₗ[GenericField] (geometryVertex j).supportClass (n + 6) :=
  QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData
    (geometryVertex j).s (geometryVertex j).U (geometryVertex j).V
    (geometryVertex j).vle (geometryVertex j).vaff (geometryVertex j).vcov
    (geometryVertex j).P (geometryVertex j).ρ (geometryVertex j).hρ
    (vertexNormalData j) (geometryVertex j).concentrated
    (geometryVertex j).zaff (geometryVertex j).zcov (geometryVertex j).hX (geometryVertex j).hU n

private theorem vertexGlobalGysin_eq (j : QcrGysinBTGlobalOuterMVDone.Vertex) (n : ℕ) :
    vertexGlobalGysin j n = normalGlobalGysin (geometryVertex j) (vertexNormalMap j) n :=
  intersectionGysin_eq_normalGlobalGysin (geometryVertex j) (vertexNormalData j) n

attribute [local irreducible] vertexGlobalGysin

/-- The positive MV law in the four vertices' canonical supported groups. -/
theorem vertexGlobalGysin_mv (n : ℕ) (α : (geometryVertex .overlap).sourceClass n) :
    vertexGlobalGysin .union (n + 1) (geometricOuterMVDiagram.sourceConnecting n α) =
      geometricOuterMVDiagram.supportedConnecting (n + 6) (vertexGlobalGysin .overlap n α) := by
  rw [vertexGlobalGysin_eq, vertexGlobalGysin_eq]
  exact normalGlobalGysin_mv geometricOuterMVDiagram unconditionalNormalSquareMap n α

/-- The union support class in the frozen canonical excision model. -/
def unionSupportTransport (n : ℤ) :=
  transportSupportClass (geometryVertex .union) geometricSupportSquareMap.a n
    (concreteSupportExcisionMap.globalEquiv n)

/-- The overlap support class in the frozen canonical excision model. -/
def overlapSupportTransport (n : ℤ) :=
  transportSupportClass (geometryVertex .overlap) geometricSupportSquareMap.d n
    (concreteSupportExcisionMap.overlapEquiv n)

-- Unfolding a definition under an application exposes its abstracted proof terms, which are
-- then compared only after normalising both maps; these unapplied forms are compared directly.
private theorem unionSupportTransport_eq (n : ℤ) :
    unionSupportTransport n =
      transportSupportClass (geometryVertex .union) geometricSupportSquareMap.a n
        (concreteSupportExcisionMap.globalEquiv n) := rfl

private theorem overlapSupportTransport_eq (n : ℤ) :
    overlapSupportTransport n =
      transportSupportClass (geometryVertex .overlap) geometricSupportSquareMap.d n
        (concreteSupportExcisionMap.overlapEquiv n) := rfl

/-- The all-degree law through the frozen canonical supported excision map. -/
theorem vertexGlobalGysin_mv_canonical (n : ℕ) (α : (geometryVertex .overlap).sourceClass n) :
    unionSupportTransport ((n + 6) + 1)
        (vertexGlobalGysin .union (n + 1) (geometricOuterMVDiagram.sourceConnecting n α)) =
      supportedMayerVietorisConnecting concreteSupportExcisionMap
        (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
        (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1)) (n + 6)
        (overlapSupportTransport (n + 6) (vertexGlobalGysin .overlap n α)) := by
  rw [vertexGlobalGysin_eq, vertexGlobalGysin_eq, unionSupportTransport_eq,
    overlapSupportTransport_eq]
  exact normalGlobalGysin_mv_canonical geometricOuterMVDiagram unconditionalNormalSquareMap
    concreteSupportExcisionMap (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
    (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1))
    geometricSupportSquareMap n α

private def overlapClassTransport (U : QcrCurveIncidence.genericCurveScheme.Opens)
    (hU : U = QcrTraceForm.curveOpen0 ⊓ QcrTraceForm.curveOpen1)
    (hZ : Nonempty (FinAffineCover U.toScheme))
    (θ : deRhamSec QcrTraceForm.curveToK
      (QcrTraceForm.curveOpen0 ⊓ QcrTraceForm.curveOpen1) 3) :
    H_dR (U.ι ≫ QcrTraceForm.curveToK) hZ 3 := by
  subst U
  exact QcrGysinBTCurveMVSign.curveOverlapThreeClass θ

/-- The overlap three-form class in the actual overlap vertex's source group. -/
def overlapThreeClass (θ : deRhamSec QcrTraceForm.curveToK
    (QcrTraceForm.curveOpen0 ⊓ QcrTraceForm.curveOpen1) 3) :
    (geometryVertex .overlap).sourceClass 3 := by
  change H_dR (concreteCurveImmersion .overlap ≫ concreteVertexStructure .overlap) _ 3
  rw [← vertexSource_over]
  rw [show iC ≫ normalBase = QcrTraceForm.curveToK from QcrGysinBT.iC_comp_sAmbientXL]
  change H_dR ((iC ⁻¹ᵁ X₀₁).ι ≫ QcrTraceForm.curveToK) _ 3
  exact overlapClassTransport _ overlap_preimage _ θ

/-- The canonical law with every degree a variable: a numeral such as `10` in place of
`3 + 6 + 1` is then matched propositionally instead of by unfolding the maps. -/
private theorem vertexGlobalGysin_mv_index (n : ℕ) (α : (geometryVertex .overlap).sourceClass n)
    (k : ℕ) (hk : n + 1 = k) (x : (geometryVertex .union).sourceClass k)
    (hx : HEq x (geometricOuterMVDiagram.sourceConnecting n α))
    (N : ℤ) (hN : (n : ℤ) + 6 + 1 = N) (a : (geometryVertex .union).supportClass N)
    (ha : HEq a (vertexGlobalGysin .union k x))
    (M : ℤ) (hM : (n : ℤ) + 6 = M) (b : (geometryVertex .overlap).supportClass M)
    (hb : HEq b (vertexGlobalGysin .overlap n α)) {C : Type} (c : C)
    (hc : HEq c (supportedMayerVietorisConnecting concreteSupportExcisionMap
      (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
      (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1)) M
      (overlapSupportTransport M b))) :
    HEq (unionSupportTransport N a) c := by
  subst hk hN hM
  cases hx
  cases ha
  cases hb
  cases hc
  exact heq_of_eq (vertexGlobalGysin_mv_canonical n α)

/-- Unconditional curve MV, with sign `+1`, from supported degree nine to ten. -/
theorem unconditionalGlobalCurveGysin_mv_three
    (θ : deRhamSec QcrTraceForm.curveToK
      (QcrTraceForm.curveOpen0 ⊓ QcrTraceForm.curveOpen1) 3) :
    unionSupportTransport 10
        (vertexGlobalGysin .union 4
          (geometricOuterMVDiagram.sourceConnecting 3 (overlapThreeClass θ))) =
      supportedMayerVietorisConnecting concreteSupportExcisionMap
        (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
        (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1)) 9
        (overlapSupportTransport 9 (vertexGlobalGysin .overlap 3 (overlapThreeClass θ))) :=
  eq_of_heq (vertexGlobalGysin_mv_index 3 (overlapThreeClass θ) 4 rfl _ HEq.rfl
    10 rfl _ HEq.rfl 9 rfl _ HEq.rfl _ HEq.rfl)

/-- The incidence-cover index underlying each projection-refined chart. -/
def curveUnionIndex (i : Fin coverSize) : Fin curveCover.m :=
  (finProdFinEquiv.symm i).2

private theorem curveUnionAmbient_le (i : Fin coverSize) :
    restrictedFamily (concreteCoverVertex .union) i ≤ curveCover.open_ (curveUnionIndex i) :=
  (inf_le_right.trans inf_le_right : restrictedFamily .union i ≤ _)

private theorem curveUnionOpens_le (i : Fin coverSize) :
    vertexOpens .union i ≤
      (concreteVertexOpen .union).ι ⁻¹ᵁ curveCover.open_ (curveUnionIndex i) :=
  (vertexOuter_le .union i).trans
    ((concreteVertexOpen .union).ι.preimage_mono (curveUnionAmbient_le i))

private theorem curveUnionOuter_le (i : Fin coverSize) :
    (concreteVertexCover .union).open_ i ≤
      (concreteVertexOpen .union).ι ⁻¹ᵁ curveCover.open_ (curveUnionIndex i) :=
  curveUnionOpens_le i

private def curveUnionSourceMap :=
  (sourceFamilyPullback curveCover (concreteVertexCover .union) curveUnionIndex curveUnionOuter_le
    (iY := concreteCurveImmersion .union)
    (concreteCurveImmersion_fac .union).symm (vertexSourceBase_over .union)).totMap

private def curveUnionRowMap :=
  indexedOuterRowPullback (sX := normalBase) (f := (concreteVertexOpen .union).ι) rfl CW.toAmbient
    (concreteVertexComplement .union) vertexInnerIndex (vertexInner_le .union)
    curveCover (concreteVertexCover .union) curveUnionIndex curveUnionOuter_le

private theorem curveUnionNormal_compatible (a b : ℕ) (α : Fin (b + 1) → Fin coverSize) η :
    (vertexCoreData .union).map a b α
        ((vertexSourcePullback .union).app a
          (familyPullbackInter curveCover.open_ (vertexOpens .union)
            curveUnionIndex curveUnionOpens_le α) η) =
      (vertexTargetPullback .union).app a
        (familyPullbackInter curveCover.open_ (vertexOpens .union)
          curveUnionIndex curveUnionOpens_le α)
        (QcrGysinBTGlobalNormalInst.curveNormalData.map a b (curveUnionIndex ∘ α) η) :=
  transportIntersectionSectionData_refinement (vertexSourcePullback .union)
    (vertexTargetPullback .union)
    (restrictedFamily (concreteCoverVertex .union)) (vertexOpens .union) (vertexOuter_le .union)
    (vertexInter_reflect .union) (vertexSource_bijective .union)
    curveCover.open_ curveUnionIndex curveUnionAmbient_le
    QcrGysinBTGlobalNormalInst.curveNormalData
    (QcrGysinBTGlobalNormalInst.mvNormalData (concreteCoverVertex .union))
    curveUnionOpens_le
    (regularIntersectionNormalData_compatible QcrGysinBTGlobalNormalInst.ambientMatrixInvariant
      curveCover.open_ (restrictedFamily (concreteCoverVertex .union))
      (fun _ α ↦ curveCover.inter_isAffine α)
      (fun _ α ↦ restrictedInter_isAffine (concreteCoverVertex .union) α)
      (fun _ α ↦ QcrGysinBTCoherentDescent.curveCover_inter_regular_data α)
      (fun _ α ↦ restrictedInter_regular_data (concreteCoverVertex .union) α)
      curveUnionIndex curveUnionAmbient_le) a b α η

attribute [local semireducible] vertexNormalData in
private theorem curveUnionNormal_pullback :
    (QcrGysinBTGlobalOuterGysin.shiftChainMap curveUnionRowMap 6).comp
        QcrGysinBTGlobalNormalInst.curveOuterNormalMap =
      (vertexNormalMap .union).comp curveUnionSourceMap :=
  (indexedIntersectionOuterNormalChainMap_pullback_cast (sX := normalBase)
    (f := (concreteVertexOpen .union).ι) rfl
    CW.toAmbient (concreteVertexComplement .union) vertexInnerIndex (vertexInner_le .union)
    curveCover (concreteVertexCover .union) curveUnionIndex curveUnionOuter_le
    (iY := concreteCurveImmersion .union)
    (concreteCurveImmersion_fac .union).symm (vertexSourceBase_over .union)
    QcrGysinBTGlobalNormalInst.curveNormalData
    (vertexOpens .union) curveUnionIndex curveUnionOpens_le rfl HEq.rfl HEq.rfl
    (vertexCoreData .union) curveUnionNormal_compatible :)

private def curveGeometryVertex (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i)) : NormalVertex GenericField where
  X := ambientXL
  Z := QcrCurveIncidence.genericCurveScheme
  sepX := inferInstance
  sepZ := inferInstance
  s := sAmbientXL
  i := iC
  hZ := QcrGysinBinding.hCurve
  U := U_C
  m := CW.m
  V := CW.toAmbient
  vle := CW.toAmbient_le
  vaff := CW.toAmbient_isAffine
  vcov := CW.toAmbient_iSup
  P := curveCover
  ρ := ρ
  hρ := hρ
  D := zeroNormalData sAmbientXL CW.toAmbient iC QcrGysinBinding.hCurve curveCover.open_
  concentrated := QcrGysinBTGlobalOuterConcentrated.curveCover_outerConcentrated
  zaff i := (curveCover.isAffine i).preimage iC
  zcov := iC.iSup_preimage_eq_top curveCover.covers
  hX := hAmbient
  hU := hUC

/-- Geometric restriction to the union, calculated in the retained-row support models. -/
def curveSupportRestrictUnion (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i)) (n : ℤ) :
    H_dR_support (j := U_C.ι) (sX := normalBase) rfl hAmbient hUC n →ₗ[GenericField]
      (geometryVertex .union).supportClass n :=
  rowSupportPullback (curveGeometryVertex ρ hρ) (geometryVertex .union) curveUnionRowMap n

/-- The ambient supported curve Gysin map from the frozen intersection data. -/
def curveGlobalGysin (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i)) (n : ℕ) :=
  QcrGysinBTGlobalNormalInst.globalGysinFromIntersectionData (hZ := QcrGysinBinding.hCurve)
    normalBase U_C CW.toAmbient CW.toAmbient_le CW.toAmbient_isAffine CW.toAmbient_iSup
    curveCover ρ hρ QcrGysinBTGlobalNormalInst.curveNormalData
    QcrGysinBTGlobalOuterConcentrated.curveCover_outerConcentrated
    (fun i ↦ (curveCover.isAffine i).preimage iC)
    (iC.iSup_preimage_eq_top curveCover.covers) hAmbient hUC n

private theorem curveGlobalGysin_eq (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i)) (n : ℕ) :
    curveGlobalGysin ρ hρ n =
      normalGlobalGysin (curveGeometryVertex ρ hρ) QcrGysinBTGlobalNormalInst.curveOuterNormalMap n :=
  intersectionGysin_eq_normalGlobalGysin (curveGeometryVertex ρ hρ)
    (castNormalData QcrGysinBTGlobalNormalInst.curveNormalData (curveGeometryVertex ρ hρ).s
      (curveGeometryVertex ρ hρ).V (curveGeometryVertex ρ hρ).i (curveGeometryVertex ρ hρ).P.open_
      rfl rfl rfl HEq.rfl rfl HEq.rfl HEq.rfl rfl HEq.rfl) n

attribute [local irreducible] curveGlobalGysin

private theorem curveGlobalGysin_restrict_union_degree (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i)) (n : ℕ)
    (α : H_dR (iC ≫ normalBase) QcrGysinBinding.hCurve n) :
    curveSupportRestrictUnion ρ hρ (n + 6) (curveGlobalGysin ρ hρ n α) =
      vertexGlobalGysin .union n
        (H_dR_pullback (vertexSource_over .union) (geometryVertex .union).hZ QcrGysinBinding.hCurve n α) := by
  rw [curveGlobalGysin_eq, vertexGlobalGysin_eq]
  exact normalGlobalGysin_restrict_row (curveGeometryVertex ρ hρ) (geometryVertex .union)
    curveUnionSourceMap curveUnionRowMap QcrGysinBTGlobalNormalInst.curveOuterNormalMap
    (vertexNormalMap .union) curveUnionNormal_pullback n
    (H_dR_pullback (vertexSource_over .union) (geometryVertex .union).hZ QcrGysinBinding.hCurve n)
    (fun β ↦ sourceClassPullback_natural curveCover (concreteVertexCover .union)
      curveUnionIndex curveUnionOuter_le (concreteCurveImmersion_fac .union).symm
      (vertexSource_over .union) (fun i ↦ (curveCover.isAffine i).preimage iC)
      (iC.iSup_preimage_eq_top curveCover.covers) (concreteSource_isAffine .union)
      (concreteSource_covers .union) QcrGysinBinding.hCurve (geometryVertex .union).hZ n
      ((curveGeometryVertex ρ hρ).sourceEquiv n) (sourceEquiv_heq (curveGeometryVertex ρ hρ) n)
      ((geometryVertex .union).sourceEquiv n) (sourceEquiv_heq (geometryVertex .union) n) β) α

/-- The restriction law with the supported degree a variable, so that the numeral `10` in
place of `4 + 6` is matched propositionally instead of by unfolding the maps. -/
private theorem curveGlobalGysin_restrict_union_index (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i)) (n : ℕ)
    (α : H_dR (iC ≫ normalBase) QcrGysinBinding.hCurve n) (N : ℤ) (hN : (n : ℤ) + 6 = N)
    (a : H_dR_support (j := U_C.ι) (sX := normalBase) rfl hAmbient hUC N)
    (ha : HEq a (curveGlobalGysin ρ hρ n α)) {C : Type} (c : C)
    (hc : HEq c (vertexGlobalGysin .union n
      (H_dR_pullback (vertexSource_over .union) (geometryVertex .union).hZ
        QcrGysinBinding.hCurve n α))) :
    HEq (curveSupportRestrictUnion ρ hρ N a) c := by
  subst hN
  cases ha
  cases hc
  exact heq_of_eq (curveGlobalGysin_restrict_union_degree ρ hρ n α)

/-- The ambient degree-four Gysin class restricts to the unconditional union class. -/
theorem curveGlobalGysin_restrict_union (ρ : Fin CW.m → Fin curveCover.m)
    (hρ : ∀ i, CW.toAmbient i ≤ curveCover.open_ (ρ i))
    (α : H_dR (iC ≫ normalBase) QcrGysinBinding.hCurve 4) :
    curveSupportRestrictUnion ρ hρ 10 (curveGlobalGysin ρ hρ 4 α) =
      vertexGlobalGysin .union 4
        (H_dR_pullback (vertexSource_over .union) (geometryVertex .union).hZ QcrGysinBinding.hCurve 4 α) :=
  eq_of_heq (curveGlobalGysin_restrict_union_index ρ hρ 4 α 10 rfl _ HEq.rfl _ HEq.rfl)

end GlobalMV

end QcrGysinBTGlobalMVUncond
