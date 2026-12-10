import Proposal.QcrGysinBTGlobalOuterRestrictMV
import Proposal.QcrGysinBTLocalToGlobalUnit
import Proposal.QcrGysinBTDivisorRoof

/-!
# Outer supported Mayer–Vietoris comparison for the global curve Gysin map

Consolidates the geometric pullback machinery for the outer supported roof,
the double-Čech prism and degree-six shift transport, the four-vertex
`OuterMVDiagram` framework, and its concrete instantiation on the projection
cover `{X₀, X₁}` of `N_X` proving `concreteGlobalCurveGysin_mv` (with sign `+1`,
including degree three transporting supported degree nine to ten).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open scoped BigOperators

/-! ## Part 1: Geometric pullback of families, sections, and the outer smart roof -/

namespace QcrGysinBTGlobalOuterMVClose

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterGysin QcrGysinBTGlobalOuterPrism
open QcrGysinBTGlobalOuterLaws QcrGysinBTGlobalOuterRestrictMV
open QcrGysinBTGlobalEnlargeDet

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KBicomplex.tot KChainMap.mapH

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)

/-- The intersection inclusion for a geometric map of finite open families. -/
theorem familyPullbackInter {m k q : ℕ} (V : Fin m → X.Opens)
    (W : Fin k → Y.Opens) (ρ : Fin k → Fin m)
    (hρ : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i)) (α : Fin (q + 1) → Fin k) :
    opensInter W α ≤ f ⁻¹ᵁ opensInter V (ρ ∘ α) := by
  intro x hx
  exact (mem_opensInter V (ρ ∘ α) (f x)).mpr
    (fun i ↦ hρ (α i) ((mem_opensInter W α x).mp hx i))

/-- Pullback on arbitrary finite open families; neither family has to cover
its ambient scheme. -/
def familyPullback {m k : ℕ} (V : Fin m → X.Opens)
    (W : Fin k → Y.Opens) (ρ : Fin k → Fin m)
    (hρ : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i)) :
    KBicomplexHom (familyBicomplex sX V) (familyBicomplex sY W) where
  map p q :=
    { toFun x α := deRhamMap (secPullback hf (familyPullbackInter V W ρ hρ α)) p
        (x (ρ ∘ α))
      map_add' _ _ := funext fun _ ↦ map_add _ _ _
      map_smul' _ _ := by funext α; exact (deRhamMap _ p).map_smul _ _ }
  commH p q x := funext fun _ ↦ deRhamMap_diff _ p (x _)
  commV p q x := by
    exact funext fun α ↦ (map_sum (deRhamMap
      (secPullback hf (familyPullbackInter V W ρ hρ α)) p) _ _).trans
        (Finset.sum_congr rfl fun i _ ↦ (map_zsmul _ _ _).trans
          (congrArg (fun z ↦ (-1 : ℤ) ^ i.val • z)
            (deRhamSecRes_secPullback hf (opensInter_le_face V (ρ ∘ α) i)
              (opensInter_le_face W α i) (familyPullbackInter V W ρ hρ α)
              (familyPullbackInter V W ρ hρ (α ∘ i.succAbove)) p (x _)).symm))

/-- A map of section complexes over a scheme morphism. The inclusions are
between actual opens in the two different schemes. -/
structure SectionsPullback (A : SectionsComplex K X) (B : SectionsComplex K Y) where
  app : ∀ p {U T}, T ≤ f ⁻¹ᵁ U → (A.sections p).obj U →ₗ[K] (B.sections p).obj T
  comm : ∀ p {U T} (h : T ≤ f ⁻¹ᵁ U) x,
    app (p + 1) h (A.d p U x) = B.d p T (app p h x)
  natural : ∀ p {U U' T T'} (hU : U' ≤ U) (hT : T' ≤ T)
    (h : T ≤ f ⁻¹ᵁ U) (h' : T' ≤ f ⁻¹ᵁ U') x,
    (B.sections p).res hT (app p h x) = app p h' ((A.sections p).res hU x)

namespace SectionsPullback

variable {A : SectionsComplex K X} {B : SectionsComplex K Y}

/-- Outer Čech pullback for a geometric map of section complexes. -/
def outer (F : SectionsPullback (f := f) A B) {m k : ℕ}
    (V : Fin m → X.Opens) (W : Fin k → Y.Opens) (ρ : Fin k → Fin m)
    (hρ : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i)) :
    KBicomplexHom (A.outer V) (B.outer W) where
  map p q :=
    { toFun x α := F.app p (familyPullbackInter V W ρ hρ α) (x (ρ ∘ α))
      map_add' _ _ := funext fun _ ↦ map_add _ _ _
      map_smul' _ _ := funext fun _ ↦ map_smul _ _ _ }
  commH p q x := funext fun _ ↦ F.comm p _ (x _)
  commV p q x := by
    funext α
    change F.app p (familyPullbackInter V W ρ hρ α)
        (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
          (A.sections p).res (opensInter_le_face V (ρ ∘ α) i) (x (ρ ∘ α ∘ i.succAbove))) =
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
        (B.sections p).res (opensInter_le_face W α i)
          (F.app p (familyPullbackInter V W ρ hρ (α ∘ i.succAbove))
            (x (ρ ∘ α ∘ i.succAbove)))
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦
      (map_zsmul _ _ _).trans (congrArg (fun z ↦ (-1 : ℤ) ^ i.val • z)
        (F.natural p (opensInter_le_face V (ρ ∘ α) i) (opensInter_le_face W α i)
          (familyPullbackInter V W ρ hρ (α ∘ i.succAbove))
          (familyPullbackInter V W ρ hρ α) (x _)).symm))

end SectionsPullback

/-- Geometric pullback of the ambient section complex. -/
def ambientSectionsPullback :
    SectionsPullback (f := f) (ambientSections sX) (ambientSections sY) where
  app p {_ _} h := deRhamMap (secPullback hf h) p
  comm p {_ _} _h x := deRhamMap_diff _ p x
  natural p {_ _ _ _} hU hT h h' x := deRhamSecRes_secPullback hf hU hT h' h p x

section FixedPullback

variable {m : ℕ} (V : Fin m → X.Opens) (W : Fin m → Y.Opens)
variable (hV : ∀ i, W i ≤ f ⁻¹ᵁ V i)
variable {U : X.Opens} {T : Y.Opens} (hU : T ≤ f ⁻¹ᵁ U)

/-- Pullback of the inner complement family over an actual open. -/
def fixedFamilyPullback :
    KBicomplexHom (familyBicomplex sX (fixedFamily V U))
      (familyBicomplex sY (fixedFamily W T)) :=
  familyPullback hf (fixedFamily V U) (fixedFamily W T) id
    (fun i _x hx ↦ ⟨hU hx.1, hV i hx.2⟩)

/-- Geometric pullback retains the augmented degree-zero slot. -/
def augFixedPullback :
    KBicomplexHom (augFixedBicomplex sX V U) (augFixedBicomplex sY W T) where
  map p q := match q with
    | 0 => deRhamMap (secPullback hf hU) p
    | q + 1 => (fixedFamilyPullback hf V W hV hU).map p q
  commH p q x := by
    exact match q with
    | 0 => deRhamMap_diff _ p x
    | q + 1 => (fixedFamilyPullback hf V W hV hU).commH p q x
  commV p q x := by
    exact match q with
    | 0 => cechPullback_cechAug hf (V := fixedFamily W T) (W := fixedFamily V U)
        (fun i _y hy ↦ ⟨hU hy.1, hV i hy.2⟩)
        (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_left) hU p x
    | q + 1 => (fixedFamilyPullback hf V W hV hU).commV p q x

end FixedPullback

/-- Pullback of a bicomplex of sections over a scheme morphism. -/
structure BicomplexSectionsPullback (A : BicomplexSections K X)
    (B : BicomplexSections K Y) where
  app : ∀ {U T}, T ≤ f ⁻¹ᵁ U → KBicomplexHom (A.obj U) (B.obj T)
  natural : ∀ {U U' T T'} (hU : U' ≤ U) (hT : T' ≤ T)
    (h : T ≤ f ⁻¹ᵁ U) (h' : T' ≤ f ⁻¹ᵁ U') p q x,
    (B.res hT).map p q ((app h).map p q x) =
      (app h').map p q ((A.res hU).map p q x)

attribute [local semireducible] KBicomplex.tot in
/-- Totalization of geometric pullback before the outer Čech direction. -/
def BicomplexSectionsPullback.total {A : BicomplexSections K X}
    {B : BicomplexSections K Y} (F : BicomplexSectionsPullback (f := f) A B) :
    SectionsPullback (f := f) A.total B.total where
  app p {_ _} h := (F.app h).totMap.f p
  comm p {_ _} h x := (LinearMap.congr_fun ((F.app h).totMap.comm p) x).symm
  natural _ {_ _ _ _} hU hT h h' x :=
    funext fun p ↦ funext fun q ↦ funext fun e ↦ F.natural hU hT h h' p q (x p q e)

namespace BicomplexSectionsPullback

variable {A : BicomplexSections K X} {B : BicomplexSections K Y}
variable (F : BicomplexSectionsPullback (f := f) A B)

/-- Truncation preserves geometric pullback. -/
def trunc (r : ℕ) : BicomplexSectionsPullback (f := f) (A.trunc r) (B.trunc r) where
  app {_ _} h := smartTruncMap (F.app h) r
  natural {_ _ _ _} hU hT h h' p q x := Subtype.ext (F.natural hU hT h h' p q x.val)

private theorem column_natural {U U' : X.Opens} {T T' : Y.Opens}
    (hU : U' ≤ U) (hT : T' ≤ T) (h : T ≤ f ⁻¹ᵁ U) (h' : T' ≤ f ⁻¹ᵁ U') (p : ℕ) :
    ((B.res hT).colMap p).comp ((F.app h).colMap p) =
      ((F.app h').colMap p).comp ((A.res hU).colMap p) := by
  exact KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat q => LinearMap.ext fun x ↦ F.natural hU hT h h' p q x

private theorem mapH_square {A B C D : KComplex K}
    (a : KChainMap A B) (b : KChainMap B D) (c : KChainMap A C) (d : KChainMap C D)
    (h : b.comp a = d.comp c) (n : ℤ) (x : A.H n) :
    b.mapH n (a.mapH n x) = d.mapH n (c.mapH n x) :=
  (LinearMap.congr_fun (KChainMap.mapH_comp b a n) x).symm.trans
    ((congrArg (fun φ ↦ φ.mapH n x) h).trans
      (LinearMap.congr_fun (KChainMap.mapH_comp d c n) x))

/-- The retained cohomology row preserves geometric pullback. -/
def row (r : ℕ) : BicomplexSectionsPullback (f := f) (A.row r) (B.row r) where
  app {_ _} h := cohomologyRowMap (F.app h) r
  natural {_ _ _ _} hU hT h h' p _ x := funext fun e ↦
    mapH_square _ _ _ _ (F.column_natural hU hT h h' p) r (x e)

end BicomplexSectionsPullback

section FixedPullbackNaturality

variable {m : ℕ} (V : Fin m → X.Opens) (W : Fin m → Y.Opens)
variable (hV : ∀ i, W i ≤ f ⁻¹ᵁ V i)

/-- The augmented pullback commutes with actual restrictions in both schemes. -/
def augSectionsPullback :
    BicomplexSectionsPullback (f := f) (augSections sX V) (augSections sY W) where
  app {_ _} h := augFixedPullback hf V W hV h
  natural {U U' T T'} hU hT h h' p q x := by
    exact match q with
    | 0 => deRhamSecRes_secPullback hf hU hT h' h p x
    | q + 1 => cechRes_cechPullback hf
        (V₁ := fixedFamily W T') (V₂ := fixedFamily W T)
        (W₁ := fixedFamily V U') (W₂ := fixedFamily V U)
        (fun _ ↦ inf_le_inf_right _ hT) (fun _ ↦ inf_le_inf_right _ hU)
        (fun i _y hy ↦ ⟨h' hy.1, hV i hy.2⟩)
        (fun i _y hy ↦ ⟨h hy.1, hV i hy.2⟩) p q x

/-- Pullback of the unaugmented inner complex over actual opens. -/
def tailSectionsPullback :
    BicomplexSectionsPullback (f := f) (tailSections sX V) (tailSections sY W) where
  app {_ _} h := fixedFamilyPullback hf V W hV h
  natural {_ _ _ _} hU hT h h' p q x :=
    (augSectionsPullback hf V W hV).natural hU hT h h' p (q + 1) x

end FixedPullbackNaturality

section OuterPullback

variable {m : ℕ} (V : Fin m → X.Opens) (W : Fin m → Y.Opens)
variable (hV : ∀ i, W i ≤ f ⁻¹ᵁ V i)
variable (P : FinAffineCover X) (Q : FinAffineCover Y)
variable (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i))

/-- Pullback of the outer augmented complex across schemes. -/
def outerAugPullback : KChainMap (outerAugComplex sX V P.open_)
    (outerAugComplex sY W Q.open_) :=
  ((augSectionsPullback hf V W hV).total.outer P.open_ Q.open_ τ hτ).totMap

/-- Pullback of the smart truncation across schemes. -/
def outerTruncPullback : KChainMap (outerSmartTrunc sX V P.open_)
    (outerSmartTrunc sY W Q.open_) :=
  (((augSectionsPullback hf V W hV).trunc 3).total.outer P.open_ Q.open_ τ hτ).totMap

/-- Pullback of the retained row across schemes. -/
def outerRowPullback : KChainMap (outerSupportedRow sX V P.open_)
    (outerSupportedRow sY W Q.open_) :=
  (((augSectionsPullback hf V W hV).row 3).total.outer P.open_ Q.open_ τ hτ).totMap

attribute [local semireducible] KBicomplex.tot in
/-- The inclusion in the supported roof commutes with geometric pullback. -/
theorem smartIncl_pullback :
    (outerAugPullback hf V W hV P Q τ hτ).comp (smartIncl sX V P.open_) =
      (smartIncl sY W Q.open_).comp (outerTruncPullback hf V W hV P Q τ hτ) := by
  exact KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat _ => LinearMap.ext fun _ ↦ rfl

attribute [local semireducible] KBicomplex.tot KChainMap.mapH in
/-- The projection in the supported roof commutes with geometric pullback. -/
theorem smartProj_pullback :
    (outerRowPullback hf V W hV P Q τ hτ).comp (smartProj sX V P.open_) =
      (smartProj sY W Q.open_).comp (outerTruncPullback hf V W hV P Q τ hτ) := by
  exact KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat _ => LinearMap.ext fun x ↦ funext fun r ↦ funext fun b ↦
        funext fun e ↦ funext fun α ↦ funext fun p ↦ funext fun q ↦ funext fun h ↦
          LinearMap.congr_fun (congrArg (fun φ ↦ φ.f (q : ℤ))
            (smartProjection_natural
              ((augSectionsPullback hf V W hV).app
                (familyPullbackInter P.open_ Q.open_ τ hτ α)) 3 p))
            (x r b e (τ ∘ α) p q h)

/-- The inverse smart roof commutes with geometric pullback. -/
theorem outerRoofEquiv_pullback
    (hP : OuterConcentrated sX V P.open_) (hQ : OuterConcentrated sY W Q.open_)
    (n : ℤ) (x : (outerAugComplex sX V P.open_).H n) :
    (outerRowPullback hf V W hV P Q τ hτ).mapH n (outerRoofEquiv sX V P.open_ hP n x) =
      outerRoofEquiv sY W Q.open_ hQ n ((outerAugPullback hf V W hV P Q τ hτ).mapH n x) := by
  obtain ⟨y, rfl⟩ := ((smartIncl_isQuasiIso sX V P.open_ hP) n).2 x
  exact (congrArg ((outerRowPullback hf V W hV P Q τ hτ).mapH n)
    (outerRoofEquiv_incl sX V P.open_ hP n y)).trans
      ((BicomplexSectionsPullback.mapH_square _ _ _ _
        (smartProj_pullback hf V W hV P Q τ hτ) n y).trans
          ((outerRoofEquiv_incl sY W Q.open_ hQ n
            ((outerTruncPullback hf V W hV P Q τ hτ).mapH n y)).symm.trans
              (congrArg (outerRoofEquiv sY W Q.open_ hQ n)
                (BicomplexSectionsPullback.mapH_square _ _ _ _
                  (smartIncl_pullback hf V W hV P Q τ hτ) n y).symm)))

end OuterPullback

end QcrGysinBTGlobalOuterMVClose

/-! ## Part 2: Geometric prism pullback, four-vertex prism, and degree-six shift -/

namespace QcrGysinBTGlobalOuterMVSeal

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterGysin QcrGysinBTGlobalOuterPrism
open QcrGysinBTGlobalOuterMVClose QcrGysinBTGlobalEnlargeDet

attribute [local irreducible] Sec Sec.commRing Sec.algebra KChainMap.mapH
attribute [local implicit_reducible] fixedFamily

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable {m : ℕ} (V : Fin m → X.Opens) (W : Fin m → Y.Opens)
variable (hV : ∀ i, W i ≤ f ⁻¹ᵁ V i)
variable (P : FinAffineCover X) (Q : FinAffineCover Y)
variable (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i))

private theorem pullback_res {U T : X.Opens} {S : Y.Opens}
    (h : T ≤ U) (hT : S ≤ f ⁻¹ᵁ T) (p : ℕ)
    (x : deRhamSec sX U p) :
    deRhamMap (secPullback hf hT) p (deRhamSecRes sX h p x) =
      deRhamMap (secPullback hf (hT.trans (f.preimage_mono h))) p x := by
  have he := deRhamSecRes_secPullback hf h (le_refl S) hT
    (hT.trans (f.preimage_mono h)) p x
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using he.symm

private theorem res_pullback {U : X.Opens} {T S : Y.Opens}
    (h : T ≤ S) (hS : S ≤ f ⁻¹ᵁ U) (p : ℕ) (x : deRhamSec sX U p) :
    deRhamSecRes sY h p (deRhamMap (secPullback hf hS) p x) =
      deRhamMap (secPullback hf (h.trans hS)) p x := by
  have he := deRhamSecRes_secPullback hf (le_refl U) h (h.trans hS) hS p x
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using he

/-- Pullback of the ambient outer complex over a scheme morphism. -/
def ambientOuterPullback : KChainMap ((ambientSections sX).outer P.open_).tot
    ((ambientSections sY).outer Q.open_).tot :=
  ((ambientSectionsPullback hf).outer P.open_ Q.open_ τ hτ).totMap

/-- Pullback of the complement double complex over a scheme morphism. -/
def tailOuterPullback : KChainMap (outerTail sX V P.open_) (outerTail sY W Q.open_) :=
  ((tailSectionsPullback hf V W hV).total.outer P.open_ Q.open_ τ hτ).totMap

private theorem pullback_tuple_res_one {p q : ℕ}
    (x : cechObj sX P.open_ p q) {α β : Fin (q + 1) → Fin P.m}
    (e : α = β) {U : X.Opens} {S T : Y.Opens}
    (hU : U ≤ opensInter P.open_ α) (hS : S ≤ T)
    (h : S ≤ f ⁻¹ᵁ U) (k : T ≤ f ⁻¹ᵁ opensInter P.open_ β) :
    deRhamMap (secPullback hf h) p (deRhamSecRes sX hU p (x α)) =
      deRhamSecRes sY hS p (deRhamMap (secPullback hf k) p (x β)) := by
  subst β
  rw [pullback_res hf, res_pullback hf]

private theorem pullback_tuple_res {p q : ℕ}
    (x : cechObj sX P.open_ p q) {α β : Fin (q + 1) → Fin P.m}
    (e : α = β) {U₁ U₂ : X.Opens} {T₀ T₁ T₂ : Y.Opens}
    (h₁ : U₁ ≤ opensInter P.open_ α) (h₂ : U₂ ≤ U₁)
    (k₁ : T₁ ≤ T₀) (k₂ : T₂ ≤ T₁)
    (h : T₂ ≤ f ⁻¹ᵁ U₂) (k : T₀ ≤ f ⁻¹ᵁ opensInter P.open_ β) :
    deRhamMap (secPullback hf h) p
        (deRhamSecRes sX h₂ p (deRhamSecRes sX h₁ p (x α))) =
      deRhamSecRes sY k₂ p (deRhamSecRes sY k₁ p
        (deRhamMap (secPullback hf k) p (x β))) := by
  subst β
  rw [pullback_res hf, pullback_res hf, res_pullback hf, res_pullback hf]

variable (ρ : Fin m → Fin P.m) (hρ : ∀ i, V i ≤ P.open_ (ρ i))
variable (σ : Fin m → Fin Q.m) (hσ : ∀ i, W i ≤ Q.open_ (σ i))

/-- The explicit diagonal-insertion prism commutes strictly with geometric
pullback when the complement-to-ambient index maps commute. -/
theorem doubleCechPrismHomotopy_pullback (hidx : ρ = τ ∘ σ) (n : ℤ)
    (x : ((ambientSections sX).outer P.open_).tot.obj n) :
    (tailOuterPullback hf V W hV P Q τ hτ).f (n - 1)
        ((doubleCechPrismHomotopy sX V P ρ hρ).h n x) =
      (doubleCechPrismHomotopy sY W Q σ hσ).h n
        ((ambientOuterPullback hf P Q τ hτ).f n x) := by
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
          deRhamSecRes sY _ p
            (deRhamMap (secPullback hf _) p (x p (b + a + 1) _ _)))
      simp only [map_zsmul]
      apply congrArg (fun z ↦ (-1 : ℤ) ^ (p + b * a + b) • z)
      apply pullback_tuple_res hf P (x p (b + a + 1) _)
      funext i
      change (if hi : i.val < b + 1 then τ (α ⟨i.val, hi⟩)
        else ρ (β ⟨i.val - (b + 1), by omega⟩)) =
        τ (if hi : i.val < b + 1 then α ⟨i.val, hi⟩
          else σ (β ⟨i.val - (b + 1), by omega⟩))
      split_ifs
      · rfl
      · exact congrFun hidx _

/-- The vertical augmentation commutes with geometric pullback. -/
theorem verticalAugmentation_pullback :
    (tailOuterPullback hf V W hV P Q τ hτ).comp
        (verticalAugmentation sX V P.open_) =
      (verticalAugmentation sY W Q.open_).comp (familyPullback hf V W id hV).totMap := by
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
      change deRhamMap (secPullback hf _) p (deRhamSecRes sX _ p (x p a h β)) =
        deRhamSecRes sY _ p (deRhamMap (secPullback hf _) p (x p a h β))
      exact (deRhamSecRes_secPullback hf
        (U₁ := opensInter (fixedFamily V (P.inter (τ ∘ α))) β)
        (V₂ := opensInter W β) _ _ _ _ p (x p a h β)).symm
    | succ b =>
      change deRhamMap (secPullback hf _) p
        (0 : deRhamSec sX (opensInter (fixedFamily V (P.inter (τ ∘ α))) β) p) = 0
      exact map_zero _

/-- The frozen horizontal augmentation also commutes with geometric pullback. -/
theorem outerAugmentation_pullback :
    (outerAugmentation sY W Q.open_).comp (ambientOuterPullback hf P Q τ hτ) =
      (tailOuterPullback hf V W hV P Q τ hτ).comp
        (outerAugmentation sX V P.open_) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext r b e α p a h β
    cases a with
    | zero =>
      have hr : r = p := by have := h.down; omega
      subst r
      exact deRhamSecRes_secPullback hf _ _ _ _ p (x p b e (τ ∘ α))
    | succ a =>
      change 0 = deRhamMap (secPullback hf _) p
        (0 : deRhamSec sX (opensInter (fixedFamily V (P.inter (τ ∘ α))) β) p)
      exact (map_zero _).symm

/-- The complement restriction is strict for compatible geometric cover maps. -/
theorem ambientToComplement_pullback (hidx : ρ = τ ∘ σ) :
    (ambientToComplement sY W Q σ hσ).comp (ambientOuterPullback hf P Q τ hτ) =
      (familyPullback hf V W id hV).totMap.comp
        (ambientToComplement sX V P ρ hρ) := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q e β
    exact (pullback_tuple_res_one hf P (x p q e)
      (congrArg (· ∘ β) hidx) _ _ _ _).symm

/-- Geometric pullback of the fiber of the complement-family restriction. -/
def complementFamilyFiberPullback (hidx : ρ = τ ∘ σ) :
    KChainMap (KComplex.fib (ambientToComplement sX V P ρ hρ))
      (KComplex.fib (ambientToComplement sY W Q σ hσ)) :=
  KComplex.fibMap (ambientOuterPullback hf P Q τ hτ)
    (familyPullback hf V W id hV).totMap
    (ambientToComplement_pullback hf V W hV P Q τ hτ ρ hρ σ hσ hidx)

/-- Geometric pullback of the outer augmentation fiber. -/
def augmentationFiberPullback :
    KChainMap (KComplex.fib (outerAugmentation sX V P.open_))
      (KComplex.fib (outerAugmentation sY W Q.open_)) :=
  KComplex.fibMap (ambientOuterPullback hf P Q τ hτ)
    (tailOuterPullback hf V W hV P Q τ hτ)
    (outerAugmentation_pullback hf V W hV P Q τ hτ)

/-- The full prism-corrected fiber comparison commutes with geometric pullback.
Both sides use the explicit correction `-H`. -/
theorem augmentationPrismComparison_pullback [X.IsSeparated] [Y.IsSeparated]
    (hidx : ρ = τ ∘ σ) :
    (augmentationPrismComparison sY W Q σ hσ).comp
        (complementFamilyFiberPullback hf V W hV P Q τ hτ ρ hρ σ hσ hidx) =
      (augmentationFiberPullback hf V W hV P Q τ hτ).comp
        (augmentationPrismComparison sX V P ρ hρ) := by
  exact fiberComparisonOfHomotopy_natural _ _ _ _ _ _ _ _ _ _ _
    (ambientToComplement_pullback hf V W hV P Q τ hτ ρ hρ σ hσ hidx)
    (verticalAugmentation_pullback hf V W hV P Q τ hτ).symm
    (outerAugmentation_pullback hf V W hV P Q τ hτ)
    (doubleCechPrismHomotopy_pullback hf V W hV P Q τ hτ ρ hρ σ hσ hidx)

/-- The signed tail coordinate commutes with geometric pullback. -/
theorem tailExtract_pullback (n : ℕ) (x : (outerAugBicomplex sX V P.open_).totObj (n + 1)) :
    tailExtract sY W Q.open_ n ((outerAugPullback hf V W hV P Q τ hτ).f (n + 1) x) =
      (tailOuterPullback hf V W hV P Q τ hτ).f n (tailExtract sX V P.open_ n x) := by
  funext r b e α a q h β
  change (-1 : ℤ) ^ r • deRhamMap (secPullback hf _) a
      (x (r + 1) b _ (τ ∘ α) a (q + 1) _ β) =
    deRhamMap (secPullback hf _) a
      ((-1 : ℤ) ^ r • x (r + 1) b _ (τ ∘ α) a (q + 1) _ β)
  exact (map_zsmul _ _ _).symm

/-- The signed augmented-total/fiber comparison commutes with geometric pullback. -/
theorem outerFiberComparison_pullback :
    (outerFiberComparison sY W Q.open_).comp (outerAugPullback hf V W hV P Q τ hτ) =
      (augmentationFiberPullback hf V W hV P Q τ hτ).comp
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
          (tailExtract sY W Q.open_ n ((outerAugPullback hf V W hV P Q τ hτ).f (n + 1) x)) =
          (tailOuterPullback hf V W hV P Q τ hτ).f (Int.ofNat (n + 1) - 1)
            ((outerTail sX V P.open_).objEq (natFiberPred n) (tailExtract sX V P.open_ n x))
        erw [chainMap_objEq]
        exact congrArg ((outerTail sY W Q.open_).objEq (natFiberPred n))
          (tailExtract_pullback hf V W hV P Q τ hτ n x)

/-- The entire retained-row/augmentation-fiber roof is geometrically natural. -/
theorem supportedRowFiberEquiv_pullback
    (hP : OuterConcentrated sX V P.open_) (hQ : OuterConcentrated sY W Q.open_)
    (n : ℤ) (x : (outerSupportedRow sX V P.open_).H n) :
    (augmentationFiberPullback hf V W hV P Q τ hτ).mapH n
        (supportedRowFiberEquiv sX V P.open_ hP n x) =
      supportedRowFiberEquiv sY W Q.open_ hQ n
        ((outerRowPullback hf V W hV P Q τ hτ).mapH n x) := by
  obtain ⟨y, rfl⟩ := (outerRoofEquiv sX V P.open_ hP n).surjective x
  change (augmentationFiberPullback hf V W hV P Q τ hτ).mapH n
      ((outerFiberComparison sX V P.open_).mapH n
        ((outerRoofEquiv sX V P.open_ hP n).symm (outerRoofEquiv sX V P.open_ hP n y))) =
    (outerFiberComparison sY W Q.open_).mapH n
      ((outerRoofEquiv sY W Q.open_ hQ n).symm _)
  rw [LinearEquiv.symm_apply_apply,
    outerRoofEquiv_pullback hf V W hV P Q τ hτ hP hQ n y,
    LinearEquiv.symm_apply_apply]
  have he := congrArg (fun φ ↦ φ.mapH n)
    (outerFiberComparison_pullback hf V W hV P Q τ hτ)
  simpa only [KChainMap.mapH_comp, LinearMap.comp_apply] using
    (LinearMap.congr_fun he y).symm

section FourVertexPrism

variable {A B C : KChainSquare K}
variable (u : A.Map B) (v : B.Map C) (w : A.Map C)
variable (Ha : KHomotopy (v.a.comp u.a) w.a)
variable (Hb : KHomotopy (v.b.comp u.b) w.b)
variable (Hc : KHomotopy (v.c.comp u.c) w.c)
variable (Hd : KHomotopy (v.d.comp u.d) w.d)
variable
  (hprism_f : ∀ n x, C.f.f (n - 1) (Ha.h n x) = Hb.h n (A.f.f n x))
  (hprism_k : ∀ n x, C.k.f (n - 1) (Hc.h n x) = Hd.h n (A.k.f n x))
  (hprism_g : ∀ n x, C.g.f (n - 1) (Ha.h n x) = Hc.h n (A.g.f n x))
  (hprism_h : ∀ n x, C.h.f (n - 1) (Hb.h n x) = Hd.h n (A.h.f n x))

/-- Four specified natural prisms give a strict morphism of vertexwise fiber
squares. Each component is `(a,b) ↦ (a,v(b)-H(a))`. -/
def prismFiberSquareMap : u.fiber.Map w.fiber where
  a := fiberComparisonOfHomotopy u.a v.a w.a Ha
  b := fiberComparisonOfHomotopy u.b v.b w.b Hb
  c := fiberComparisonOfHomotopy u.c v.c w.c Hc
  d := fiberComparisonOfHomotopy u.d v.d w.d Hd
  comm_f := fiberComparisonOfHomotopy_natural u.a v.a w.a Ha u.b v.b w.b Hb A.f B.f C.f
    u.comm_f v.comm_f w.comm_f hprism_f
  comm_k := fiberComparisonOfHomotopy_natural u.c v.c w.c Hc u.d v.d w.d Hd A.k B.k C.k
    u.comm_k v.comm_k w.comm_k hprism_k
  comm_g := fiberComparisonOfHomotopy_natural u.a v.a w.a Ha u.c v.c w.c Hc A.g B.g C.g
    u.comm_g v.comm_g w.comm_g hprism_g
  comm_h := fiberComparisonOfHomotopy_natural u.b v.b w.b Hb u.d v.d w.d Hd A.h B.h C.h
    u.comm_h v.comm_h w.comm_h hprism_h

include Hb Hc hprism_f hprism_k hprism_g hprism_h in
/-- The four-vertex corrected comparison preserves the positive MV boundary. -/
theorem prismFiberSquare_mv
    (hu : u.fiber.comparison.IsQuasiIso) (hw : w.fiber.comparison.IsQuasiIso)
    (n : ℤ) (x : (KComplex.fib u.d).H n) :
    (fiberComparisonOfHomotopy u.a v.a w.a Ha).mapH (n + 1)
        (mayerVietorisConnecting u.fiber hu n x) =
      mayerVietorisConnecting w.fiber hw n
        ((fiberComparisonOfHomotopy u.d v.d w.d Hd).mapH n x) :=
  QcrGysinBTMVImageSeal.mayerVietorisConnecting_natural
    (prismFiberSquareMap (u := u) (v := v) (w := w) Ha Hb Hc Hd hprism_f hprism_k hprism_g hprism_h) hu hw n x

include Hb Hc hprism_f hprism_k hprism_g hprism_h in
/-- Inverting the corrected comparison preserves the same positive boundary. -/
theorem prismFiberSquare_inverse_mv
    (hu : u.fiber.comparison.IsQuasiIso) (hw : w.fiber.comparison.IsQuasiIso)
    (ha : v.a.IsQuasiIso) (hd : v.d.IsQuasiIso)
    (n : ℤ) (x : (KComplex.fib w.d).H n) :
    ((fiberComparisonOfHomotopy_isQuasiIso u.a v.a w.a Ha ha).equiv (n + 1)).symm
        (mayerVietorisConnecting w.fiber hw n x) =
      mayerVietorisConnecting u.fiber hu n
        (((fiberComparisonOfHomotopy_isQuasiIso u.d v.d w.d Hd hd).equiv n).symm x) :=
  QcrGysinBTGlobalOuterRestrictMV.mayerVietorisConnecting_inverse
    (prismFiberSquareMap (u := u) (v := v) (w := w) Ha Hb Hc Hd hprism_f hprism_k hprism_g hprism_h) hu hw
    (fiberComparisonOfHomotopy_isQuasiIso u.a v.a w.a Ha ha)
    (fiberComparisonOfHomotopy_isQuasiIso u.d v.d w.d Hd hd) n x

end FourVertexPrism

attribute [local implicit_reducible] shiftComplex
attribute [local semireducible] KChainMap.mapH

/-- Shift all four vertices down by six, retaining the unsigned differential. -/
def shiftSixSquare (S : KChainSquare K) : KChainSquare K where
  A := shiftComplex S.A 6
  B := shiftComplex S.B 6
  C := shiftComplex S.C 6
  D := shiftComplex S.D 6
  f := shiftChainMap S.f 6
  g := shiftChainMap S.g 6
  h := shiftChainMap S.h 6
  k := shiftChainMap S.k 6
  comm := KChainMap.ext fun n ↦ congrArg (fun φ ↦ φ.f (n + 6)) S.comm

attribute [local implicit_reducible] shiftSixSquare

private theorem shift_objEq (C : KComplex K) (k : ℕ) {i j : ℤ}
    (h : i = j) (x : C.obj (i + k)) :
    (shiftComplex C k).objEq h x = C.objEq (congrArg (· + (k : ℤ)) h) x := by
  subst h
  rfl

private theorem shift_dEq (C : KComplex K) (k : ℕ) {i j : ℤ}
    (h : i + 1 = j) (x : C.obj (i + k)) :
    (shiftComplex C k).dEq h x = C.dEq (by omega : (i + k) + 1 = j + k) x := by
  subst h
  exact C.objEq_d _ x

/-- Mapping fibers commute with the unsigned shift, including the witness
coordinate's degree transport. -/
def shiftFiberMap {A B : KComplex K} (f : KChainMap A B) (k : ℕ) :
    KChainMap (KComplex.fib (shiftChainMap f k)) (shiftComplex (KComplex.fib f) k) where
  f n := LinearMap.prod (LinearMap.fst K (A.obj (n + k)) (B.obj ((n - 1) + k)))
    ((B.objEq (by omega : (n - 1) + k = (n + k) - 1)).toLinearMap.comp
      (LinearMap.snd K (A.obj (n + k)) (B.obj ((n - 1) + k))))
  comm n := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change ((KComplex.fib f).objEq _ ((KComplex.fib f).d (n + k)
        (x.1, B.objEq _ x.2))).1 = (shiftComplex A k).d n x.1
      rw [KComplex.fib_objEq]
      rfl
    · change ((KComplex.fib f).objEq _ ((KComplex.fib f).d (n + k)
        (x.1, B.objEq _ x.2))).2 =
        B.objEq _ ((shiftComplex B k).objEq (add_sub_cancel_right n 1).symm
          ((show (shiftComplex B k).obj n from f.f (n + k) x.1) -
            (shiftComplex B k).dEq (sub_add_cancel n 1) x.2))
      rw [KComplex.fib_objEq]
      change B.objEq _ (B.objEq _ (f.f (n + k) x.1 -
        B.dEq (sub_add_cancel (n + k) 1) (B.objEq _ x.2))) = _
      simp only [shift_objEq, shift_dEq, KComplex.dEq_objEq_apply,
        KComplex.objEq_objEq_apply]
      rw [B.objEq_d]

/-- The induced cohomology map removes the shift on the entire mapping fiber. -/
def shiftFiberH {A B : KComplex K} (f : KChainMap A B) (k : ℕ) (n : ℤ) :
    (KComplex.fib (shiftChainMap f k)).H n →ₗ[K] (KComplex.fib f).H (n + k) :=
  (shiftCohomologyEquiv (KComplex.fib f) k n).toLinearMap.comp
    ((shiftFiberMap f k).mapH n)

/-- Shift removal on a fiber preserves its ambient projection. -/
theorem shiftFiberH_proj {A B : KComplex K} (f : KChainMap A B) (k : ℕ) (n : ℤ)
    (x : (KComplex.fib (shiftChainMap f k)).H n) :
    shiftCohomologyEquiv A k n ((KComplex.fibProj (shiftChainMap f k)).mapH n x) =
      (KComplex.fibProj f).mapH (n + k) (shiftFiberH f k n x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

/-- The positive fiber boundary has no sign change under the shift by six. -/
theorem shiftFiberH_boundary {A B : KComplex K} (f : KChainMap A B) (n : ℕ)
    (x : (shiftComplex B 6).H n) :
    shiftFiberH f 6 (n + 1) (KComplex.fibBoundary (shiftChainMap f 6) n x) =
      KComplex.fibBoundary f (n + 6) (shiftCohomologyEquiv B 6 n x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    have hx : B.d (n + 6) x.val = 0 :=
      (B.objEq (by omega : ((n : ℤ) + 6) + 1 = (n + 1) + 6)).map_eq_zero_iff.mp
        (LinearMap.mem_ker.mp x.property)
    change shiftFiberH f 6 (n + 1)
      (KComplex.fibBoundary (shiftChainMap f 6) n
        ((shiftComplex B 6).mkH n x.val (LinearMap.mem_ker.mp x.property))) =
        KComplex.fibBoundary f (n + 6) (B.mkH (n + 6) x.val hx)
    rw [QcrGysinBTMVImageEnd.fibBoundary_mkH, QcrGysinBTMVImageEnd.fibBoundary_mkH]
    unfold shiftFiberH
    simp only [LinearMap.comp_apply]
    change Submodule.Quotient.mk
      (p := (KComplex.fib f).boundariesInCycles ((n + 1) + 6)) _ =
        Submodule.Quotient.mk (p := (KComplex.fib f).boundariesInCycles ((n + 1) + 6)) _
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change B.objEq _ ((shiftComplex B 6).objEq _ x.val) = B.objEq _ x.val
      rw [shift_objEq, B.objEq_objEq_apply]

/-- Shift removal intertwines the horizontal-fiber comparisons of a square. -/
theorem shiftFiberMap_comparison (S : KChainSquare K) :
    (shiftFiberMap S.k 6).comp (shiftSixSquare S).comparison =
      (shiftChainMap S.comparison 6).comp (shiftFiberMap S.f 6) := by
  apply KChainMap.ext
  intro n
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · rfl
  · exact (chainMap_objEq S.h (by omega : (n - 1) + 6 = (n + 6) - 1) x.2).symm

/-- The corresponding cohomology square commutes before inverse excision. -/
theorem shiftFiberH_comparison (S : KChainSquare K) (n : ℤ)
    (x : (KComplex.fib (shiftChainMap S.f 6)).H n) :
    shiftFiberH S.k 6 n ((shiftSixSquare S).comparison.mapH n x) =
      S.comparison.mapH (n + 6) (shiftFiberH S.f 6 n x) := by
  have he := congrArg (fun φ ↦ φ.mapH n x) (shiftFiberMap_comparison S)
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at he
  exact (congrArg (shiftCohomologyEquiv (KComplex.fib S.k) 6 n) he).trans
    (shiftCohomologyEquiv_natural S.comparison 6 n ((shiftFiberMap S.f 6).mapH n x))

/-- Removal of the degree-six shift preserves the positive MV boundary. -/
theorem mayerVietorisConnecting_shiftSix (S : KChainSquare K)
    (hS : S.comparison.IsQuasiIso) (hShift : (shiftSixSquare S).comparison.IsQuasiIso)
    (n : ℕ) (x : (shiftComplex S.D 6).H n) :
    shiftCohomologyEquiv S.A 6 (n + 1)
        (mayerVietorisConnecting (shiftSixSquare S) hShift n x) =
      mayerVietorisConnecting S hS (n + 6) (shiftCohomologyEquiv S.D 6 n x) := by
  unfold mayerVietorisConnecting
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  change shiftCohomologyEquiv S.A 6 (n + 1)
    ((KComplex.fibProj (shiftChainMap S.f 6)).mapH (n + 1)
      ((hShift.equiv (n + 1)).symm (KComplex.fibBoundary (shiftChainMap S.k 6) n x))) = _
  rw [shiftFiberH_proj]
  apply congrArg ((KComplex.fibProj S.f).mapH ((n + 6) + 1))
  apply (hS.equiv ((n + 6) + 1)).injective
  rw [LinearEquiv.apply_symm_apply]
  change S.comparison.mapH ((n + 1) + 6)
    (shiftFiberH S.f 6 (n + 1)
      ((hShift.equiv (n + 1)).symm (KComplex.fibBoundary (shiftChainMap S.k 6) n x))) = _
  rw [← shiftFiberH_comparison]
  change shiftFiberH S.k 6 (n + 1)
    ((hShift.equiv (n + 1)) ((hShift.equiv (n + 1)).symm
      (KComplex.fibBoundary (shiftChainMap S.k 6) n x))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact shiftFiberH_boundary S.k n x

/-- The scalar sign accompanying the degree-six transport is exactly positive. -/
theorem degreeSixConnectingSign : (-1 : ℤ) ^ 6 = 1 :=
  QcrGysinBTGlobalOuterLaws.degreeSixConnectingSign

/-- For a nonempty overlap, the two canonical injections into a raw sum cover
cannot give a strictly commuting index square. A shared overlap block or a
homotopy correction is necessary before applying strict-square naturality. -/
theorem sumCover_indices_ne {a b c : ℕ} (i : Fin c)
    (left : Fin c → Fin a) (right : Fin c → Fin b) :
    Fin.castAdd b ∘ left ≠ Fin.natAdd a ∘ right := by
  intro he
  have hv := congrArg Fin.val (congrFun he i)
  have hl := (left i).isLt
  change (left i).val = a + (right i).val at hv
  omega

end QcrGysinBTGlobalOuterMVSeal

/-! ## Part 3: Geometric pullback of the outer augmentation fiber and normal data -/

namespace QcrGysinBTGlobalOuterRestrictSeal

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterGysin QcrGysinBTGlobalOuterPrism
open QcrGysinBTGlobalOuterMVClose

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KBicomplex.tot KChainMap.mapH
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable {m : ℕ} (V : Fin m → X.Opens) (W : Fin m → Y.Opens)
variable (hV : ∀ i, W i ≤ f ⁻¹ᵁ V i)
variable (P : FinAffineCover X) (Q : FinAffineCover Y)
variable (τ : Fin Q.m → Fin P.m) (hτ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ P.open_ (τ i))

/-- Geometric pullback of the ambient outer complex. -/
def outerAmbientPullback :
    KChainMap ((ambientSections sX).outer P.open_).tot
      ((ambientSections sY).outer Q.open_).tot :=
  QcrGysinBTGlobalOuterMVSeal.ambientOuterPullback hf P Q τ hτ

/-- Geometric pullback of the double complex of the complement family. -/
def outerTailPullback : KChainMap (outerTail sX V P.open_) (outerTail sY W Q.open_) :=
  QcrGysinBTGlobalOuterMVSeal.tailOuterPullback hf V W hV P Q τ hτ

/-- The augmented arrow commutes with geometric pullback. -/
theorem outerAugmentation_pullback :
    (outerAugmentation sY W Q.open_).comp (outerAmbientPullback hf P Q τ hτ) =
      (outerTailPullback hf V W hV P Q τ hτ).comp
        (outerAugmentation sX V P.open_) :=
  QcrGysinBTGlobalOuterMVSeal.outerAugmentation_pullback hf V W hV P Q τ hτ

/-- Pullback on augmentation fibers, using the geometric square. -/
def outerFiberPullback :
    KChainMap (KComplex.fib (outerAugmentation sX V P.open_))
      (KComplex.fib (outerAugmentation sY W Q.open_)) :=
  QcrGysinBTGlobalOuterMVSeal.augmentationFiberPullback hf V W hV P Q τ hτ

attribute [local semireducible] KBicomplex.tot in
/-- Signed tail extraction commutes with geometric pullback. -/
theorem tailExtract_pullback (n : ℕ)
    (x : (outerAugBicomplex sX V P.open_).totObj (n + 1)) :
    tailExtract sY W Q.open_ n ((outerAugPullback hf V W hV P Q τ hτ).f (n + 1) x) =
      (outerTailPullback hf V W hV P Q τ hτ).f n
        (tailExtract sX V P.open_ n x) :=
  QcrGysinBTGlobalOuterMVSeal.tailExtract_pullback hf V W hV P Q τ hτ n x

/-- The head-and-signed-tail decomposition is geometrically natural. -/
theorem outerFiberComparison_pullback :
    (outerFiberComparison sY W Q.open_).comp (outerAugPullback hf V W hV P Q τ hτ) =
      (outerFiberPullback hf V W hV P Q τ hτ).comp
        (outerFiberComparison sX V P.open_) :=
  QcrGysinBTGlobalOuterMVSeal.outerFiberComparison_pullback hf V W hV P Q τ hτ

variable (σ : Fin m → Fin Q.m) (hσ : ∀ i, W i ≤ Q.open_ (σ i))
variable (hρ : ∀ i, V i ≤ P.open_ (τ (σ i)))

/-- The actual mixed prism is strictly natural when the inner-to-outer
index maps commute. The morphism need not be an open immersion. -/
theorem doubleCechPrismHomotopy_pullback (n : ℤ)
    (x : ((ambientSections sX).outer P.open_).tot.obj n) :
    (outerTailPullback hf V W hV P Q τ hτ).f (n - 1)
        ((doubleCechPrismHomotopy sX V P (τ ∘ σ) hρ).h n x) =
      (doubleCechPrismHomotopy sY W Q σ hσ).h n
        ((outerAmbientPullback hf P Q τ hτ).f n x) :=
  QcrGysinBTGlobalOuterMVSeal.doubleCechPrismHomotopy_pullback
    hf V W hV P Q τ hτ (τ ∘ σ) hρ σ hσ rfl n x

/-- Vertical augmentation is natural across schemes, including its zero slots. -/
theorem verticalAugmentation_pullback :
    (verticalAugmentation sY W Q.open_).comp (familyPullback hf V W id hV).totMap =
      (outerTailPullback hf V W hV P Q τ hτ).comp
        (verticalAugmentation sX V P.open_) :=
  (QcrGysinBTGlobalOuterMVSeal.verticalAugmentation_pullback hf V W hV P Q τ hτ).symm

/-- The complement-family square is strict for compatible index maps. -/
theorem ambientToComplement_pullback :
    (ambientToComplement sY W Q σ hσ).comp (outerAmbientPullback hf P Q τ hτ) =
      (familyPullback hf V W id hV).totMap.comp
        (ambientToComplement sX V P (τ ∘ σ) hρ) :=
  QcrGysinBTGlobalOuterMVSeal.ambientToComplement_pullback
    hf V W hV P Q τ hτ (τ ∘ σ) hρ σ hσ rfl

/-- Geometric pullback on the mapping fiber of the actual complement family. -/
def complementFamilyFiberPullback :
    KChainMap (KComplex.fib (ambientToComplement sX V P (τ ∘ σ) hρ))
      (KComplex.fib (ambientToComplement sY W Q σ hσ)) :=
  QcrGysinBTGlobalOuterMVSeal.complementFamilyFiberPullback
    hf V W hV P Q τ hτ (τ ∘ σ) hρ σ hσ rfl

/-- The prism-corrected comparison commutes with geometric pullback. -/
theorem augmentationPrismComparison_pullback [X.IsSeparated] [Y.IsSeparated] :
    (augmentationPrismComparison sY W Q σ hσ).comp
        (complementFamilyFiberPullback hf V W hV P Q τ hτ σ hσ hρ) =
      (outerFiberPullback hf V W hV P Q τ hτ).comp
        (augmentationPrismComparison sX V P (τ ∘ σ) hρ) :=
  QcrGysinBTGlobalOuterMVSeal.augmentationPrismComparison_pullback
    hf V W hV P Q τ hτ (τ ∘ σ) hρ σ hσ rfl

/-- Inverse naturality retains the negative prism correction. -/
theorem augmentationPrismInverse_pullback [X.IsSeparated] [Y.IsSeparated]
    (hVX : ∀ i, IsAffineOpen (V i)) (hWY : ∀ i, IsAffineOpen (W i))
    (n : ℤ) (x : (KComplex.fib (outerAugmentation sX V P.open_)).H n) :
    ((augmentationPrismComparison_isQuasiIso sY W hWY Q σ hσ).equiv n).symm
        ((outerFiberPullback hf V W hV P Q τ hτ).mapH n x) =
      (complementFamilyFiberPullback hf V W hV P Q τ hτ σ hσ hρ).mapH n
        (((augmentationPrismComparison_isQuasiIso sX V hVX P (τ ∘ σ) hρ).equiv n).symm x) := by
  apply ((augmentationPrismComparison_isQuasiIso sY W hWY Q σ hσ).equiv n).injective
  rw [LinearEquiv.apply_symm_apply]
  have hn := LinearMap.congr_fun (congrArg (fun φ ↦ φ.mapH n)
    (augmentationPrismComparison_pullback hf V W hV P Q τ hτ σ hσ hρ))
    (((augmentationPrismComparison_isQuasiIso sX V hVX P (τ ∘ σ) hρ).equiv n).symm x)
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hn
  change (augmentationPrismComparison sY W Q σ hσ).mapH n
      ((complementFamilyFiberPullback hf V W hV P Q τ hτ σ hσ hρ).mapH n
        (((augmentationPrismComparison_isQuasiIso sX V hVX P (τ ∘ σ) hρ).equiv n).symm x)) =
    (outerFiberPullback hf V W hV P Q τ hτ).mapH n
      (((augmentationPrismComparison_isQuasiIso sX V hVX P (τ ∘ σ) hρ).equiv n)
        (((augmentationPrismComparison_isQuasiIso sX V hVX P (τ ∘ σ) hρ).equiv n).symm x)) at hn
  rw [LinearEquiv.apply_symm_apply] at hn
  exact hn.symm

/-- Geometric naturality of the supported-row roof followed by fiber splitting. -/
theorem supportedRowFiberEquiv_pullback
    (hP : OuterConcentrated sX V P.open_) (hQ : OuterConcentrated sY W Q.open_)
    (n : ℤ) (x : (outerSupportedRow sX V P.open_).H n) :
    (outerFiberPullback hf V W hV P Q τ hτ).mapH n
        (supportedRowFiberEquiv sX V P.open_ hP n x) =
      supportedRowFiberEquiv sY W Q.open_ hQ n
        ((outerRowPullback hf V W hV P Q τ hτ).mapH n x) :=
  QcrGysinBTGlobalOuterMVSeal.supportedRowFiberEquiv_pullback hf V W hV P Q τ hτ hP hQ n x

attribute [local irreducible] outerAmbientPullback outerTailPullback outerFiberPullback
attribute [local irreducible] complementFamilyFiberPullback

section SourcePullback

variable {ZX ZY : Scheme} {iX : ZX ⟶ X} {iY : ZY ⟶ Y}
variable {g : ZY ⟶ ZX} (hsq : g ≫ iX = iY ≫ f)

include hsq in
/-- The source square carries inverse images of ambient opens into one another. -/
theorem sourceOpenPullback {U : X.Opens} {T : Y.Opens} (h : T ≤ f ⁻¹ᵁ U) :
    iY ⁻¹ᵁ T ≤ g ⁻¹ᵁ (iX ⁻¹ᵁ U) := by
  intro z hz
  have he : iX (g z) = f (iY z) := by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun φ : ZY ⟶ X ↦ φ z) hsq
  change iX (g z) ∈ U
  rw [he]
  exact h hz

variable (hg : g ≫ (iX ≫ sX) = iY ≫ sY)

/-- Geometric pullback of the source de Rham sections. -/
def sourceSectionsPullback :
    SectionsPullback (f := f) (sourceSectionsComplex sX iX) (sourceSectionsComplex sY iY) where
  app a {_ _} h := deRhamMap (secPullback hg (sourceOpenPullback hsq h)) a
  comm a {_ _} _h x := deRhamMap_diff _ a x
  natural a {_ _ _ _} hU hT h h' x :=
    deRhamSecRes_secPullback hg (iX.preimage_mono hU) (iY.preimage_mono hT)
      (sourceOpenPullback hsq h') (sourceOpenPullback hsq h) a x

/-- Geometric pullback on the indexed source family. -/
def sourceFamilyPullback :
    KBicomplexHom (familyBicomplex (iX ≫ sX) (fun i ↦ iX ⁻¹ᵁ P.open_ i))
      (familyBicomplex (iY ≫ sY) (fun i ↦ iY ⁻¹ᵁ Q.open_ i)) :=
  familyPullback hg _ _ τ (fun i ↦ sourceOpenPullback hsq (hτ i))

attribute [local semireducible] KBicomplex.tot in
/-- The source comparison respects the geometric square. -/
theorem sourceFamilyComparison_pullback :
    (sourceFamilyComparison sY iY Q.open_).totMap.comp
        (sourceFamilyPullback P Q τ hτ hsq hg).totMap =
      ((sourceSectionsPullback hsq hg).outer P.open_ Q.open_ τ hτ).totMap.comp
        (sourceFamilyComparison sX iX P.open_).totMap := by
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

variable {hZX : Nonempty (FinAffineCover ZX)} {hZY : Nonempty (FinAffineCover ZY)}
variable (DX : CoherentNormalData sX V iX hZX P.open_)
variable (DY : CoherentNormalData sY W iY hZY Q.open_)

attribute [local semireducible] KBicomplex.tot in
/-- Compatibility of normal data is imposed on their actual local row slots,
before either outer totalization or passage to supported cohomology. -/
def NormalPullbackCompatible : Prop :=
  ∀ a (U : X.Opens) (T : Y.Opens) (h : T ≤ f ⁻¹ᵁ U)
    (x : deRhamSec (iX ≫ sX) (iX ⁻¹ᵁ U) a),
    (cohomologyRowMap (augFixedPullback hf V W hV h) 3).totMap.f (Int.ofNat (6 + a))
        (DX.rowSlot a U x) =
      DY.rowSlot a T (deRhamMap (secPullback hg (sourceOpenPullback hsq h)) a x)

/-- Pullback of the local retained row with its normal displacement. -/
def normalTargetPullback : SectionsPullback (f := f) (normalTarget sX V) (normalTarget sY W) where
  app a {_ _} h := ((augSectionsPullback hf V W hV).row 3).total.app (6 + a) h
  comm a {_ _} h x := ((augSectionsPullback hf V W hV).row 3).total.comm (6 + a) h x
  natural a {_ _ _ _} hU hT h h' x :=
    ((augSectionsPullback hf V W hV).row 3).total.natural (6 + a) hU hT h h' x

include hf hV hτ in
attribute [local semireducible] KBicomplex.tot in
/-- Pointwise compatibility of the normal coefficients gives strict outer naturality. -/
theorem normalOuter_pullback (hN : NormalPullbackCompatible hf V W hV P Q hsq hg DX DY) :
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
    exact hN a (opensInter P.open_ (τ ∘ α)) (opensInter Q.open_ α)
      (familyPullbackInter P.open_ Q.open_ τ hτ α) (x a b e (τ ∘ α))

attribute [local semireducible] KBicomplex.tot in
/-- The degree-six outer insertion respects geometric pullback. -/
theorem normalTargetOuter_pullback :
    (((((augSectionsPullback hf V W hV).row 3).total.outer P.open_ Q.open_ τ hτ).shiftRow 6).totMap).comp
        (normalTargetOuter sX V P.open_).totMap =
      (normalTargetOuter sY W Q.open_).totMap.comp
        ((normalTargetPullback hf V W hV).outer P.open_ Q.open_ τ hτ).totMap := by
  exact KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat _ => rfl

/-- The actual degree-six normal chain maps commute with geometric pullback. -/
theorem outerNormalChainMap_pullback
    (hN : NormalPullbackCompatible hf V W hV P Q hsq hg DX DY) :
    (shiftChainMap (outerRowPullback hf V W hV P Q τ hτ) 6).comp
        (outerNormalChainMap DX) =
      (outerNormalChainMap DY).comp (sourceFamilyPullback P Q τ hτ hsq hg).totMap := by
  dsimp only [outerNormalChainMap, outerRowPullback]
  rw [← KChainMap.comp_assoc, ← KChainMap.comp_assoc, ← KChainMap.comp_assoc,
    shiftRowIncl_natural]
  rw [KChainMap.comp_assoc (shiftRowIncl (((augSections sY W).row 3).total.outer Q.open_) 6),
    normalTargetOuter_pullback]
  simp only [KChainMap.comp_assoc]
  apply congrArg (fun φ ↦
    (shiftRowIncl (((augSections sY W).row 3).total.outer Q.open_) 6).comp
      ((normalTargetOuter sY W Q.open_).totMap.comp φ))
  rw [← KChainMap.comp_assoc, normalOuter_pullback hf V W hV P Q τ hτ hsq hg DX DY hN,
    KChainMap.comp_assoc, ← sourceFamilyComparison_pullback P Q τ hτ hsq hg]

attribute [local irreducible] sourceFamilyPullback normalTargetPullback
attribute [local irreducible] gysinToAugmentationFiber gysinFromDeRhamToAugmentationFiber
attribute [local irreducible] supportedRowFiberEquiv shiftCohomologyEquiv

/-- Naturality of the degree-six class in the augmentation fiber. -/
theorem gysinToAugmentationFiber_pullback
    (hN : NormalPullbackCompatible hf V W hV P Q hsq hg DX DY)
    (hP : OuterConcentrated sX V P.open_) (hQ : OuterConcentrated sY W Q.open_)
    (n : ℤ) (x : (familyBicomplex (iX ≫ sX) (fun i ↦ iX ⁻¹ᵁ P.open_ i)).tot.H n) :
    (outerFiberPullback hf V W hV P Q τ hτ).mapH (n + 6)
        (gysinToAugmentationFiber DX hP n x) =
      gysinToAugmentationFiber DY hQ n
        ((sourceFamilyPullback P Q τ hτ hsq hg).totMap.mapH n x) := by
  unfold gysinToAugmentationFiber
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [supportedRowFiberEquiv_pullback hf V W hV P Q τ hτ hP hQ]
  erw [← shiftCohomologyEquiv_natural (outerRowPullback hf V W hV P Q τ hτ) 6 n]
  apply congrArg (fun y ↦ supportedRowFiberEquiv sY W Q.open_ hQ (n + 6)
    (shiftCohomologyEquiv (outerSupportedRow sY W Q.open_) 6 n y))
  have hn := LinearMap.congr_fun (congrArg (fun φ ↦ φ.mapH n)
    (outerNormalChainMap_pullback hf V W hV P Q τ hτ hsq hg DX DY hN)) x
  simpa only [KChainMap.mapH_comp, LinearMap.comp_apply] using hn

variable [ZX.IsSeparated] [ZY.IsSeparated]
variable (haffX : ∀ i, IsAffineOpen (iX ⁻¹ᵁ P.open_ i))
variable (hsrcX : ⨆ i, iX ⁻¹ᵁ P.open_ i = ⊤)
variable (haffY : ∀ i, IsAffineOpen (iY ⁻¹ᵁ Q.open_ i))
variable (hsrcY : ⨆ i, iY ⁻¹ᵁ Q.open_ i = ⊤)

omit [ZX.IsSeparated] [ZY.IsSeparated] in
attribute [local semireducible] KBicomplex.tot sourceFamilyPullback in
/-- On source covers the family pullback is the ordinary geometric Čech map. -/
theorem sourceFamilyPullback_eq_pullbackChainMap :
    (sourceFamilyPullback P Q τ hτ hsq hg).totMap =
      pullbackChainMap hg (normalSourceCover haffY hsrcY) (normalSourceCover haffX hsrcX)
        τ (fun i ↦ sourceOpenPullback hsq (hτ i)) := by
  exact KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat _ => rfl

/-- Geometric source pullback agrees with canonical de Rham pullback. -/
theorem gysinFromDeRhamToAugmentationFiber_pullback
    (hN : NormalPullbackCompatible hf V W hV P Q hsq hg DX DY)
    (hP : OuterConcentrated sX V P.open_) (hQ : OuterConcentrated sY W Q.open_)
    (n : ℕ) (x : H_dR (iX ≫ sX) hZX n) :
    (outerFiberPullback hf V W hV P Q τ hτ).mapH (n + 6)
        (gysinFromDeRhamToAugmentationFiber DX hP haffX hsrcX n x) =
      gysinFromDeRhamToAugmentationFiber DY hQ haffY hsrcY n
        (H_dR_pullback hg hZY hZX n x) := by
  unfold gysinFromDeRhamToAugmentationFiber
  change (outerFiberPullback hf V W hV P Q τ hτ).mapH (n + 6)
      (gysinToAugmentationFiber DX hP n
        ((H_dR_equiv (iX ≫ sX) hZX (normalSourceCover haffX hsrcX) n).symm x)) =
    gysinToAugmentationFiber DY hQ n
      ((H_dR_equiv (iY ≫ sY) hZY (normalSourceCover haffY hsrcY) n).symm
        (H_dR_pullback hg hZY hZX n x))
  erw [gysinToAugmentationFiber_pullback hf V W hV P Q τ hτ hsq hg DX DY hN hP hQ]
  apply congrArg (gysinToAugmentationFiber DY hQ n)
  rw [sourceFamilyPullback_eq_pullbackChainMap P Q τ hτ hsq hg haffX hsrcX haffY hsrcY,
    H_dR_pullback_eq_pullbackChainMap hg hZY hZX
      (normalSourceCover haffY hsrcY) (normalSourceCover haffX hsrcX) τ
      (fun i ↦ sourceOpenPullback hsq (hτ i)) n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rfl

end SourcePullback

section SupportedPullback

variable [X.IsSeparated] [Y.IsSeparated]
variable (UX : X.Opens) (UY : Y.Opens)
variable (hVX : ∀ i, IsAffineOpen (V i)) (hWY : ∀ i, IsAffineOpen (W i))
variable (hVle : ∀ i, V i ≤ UX) (hWle : ∀ i, W i ≤ UY)
variable (hcovX : ⨆ i, V i = UX) (hcovY : ⨆ i, W i = UY)
variable (hX : Nonempty (FinAffineCover X)) (hUX : Nonempty (FinAffineCover UX.toScheme))
variable (hY : Nonempty (FinAffineCover Y)) (hUY : Nonempty (FinAffineCover UY.toScheme))

/-- The family-fiber model of canonical supported cohomology. This comparison
contains no double-Čech prism. -/
def familyFiberToSupportEquiv (n : ℤ) :
    (KComplex.fib (ambientToComplement sX V P (τ ∘ σ) hρ)).H n ≃ₗ[K]
      H_dR_support (j := UX.ι) (sX := sX) rfl hX hUX n :=
  ((complementFiberComparison_isQuasiIso sX UX V hVle hVX hcovX P (τ ∘ σ) hρ).equiv n).trans
    (H_dR_support_equiv (j := UX.ι) (sX := sX) rfl hX hUX P
      (complementCover UX V hVle hVX hcovX) (τ ∘ σ)
      (fun i ↦ UX.ι.preimage_mono (hρ i)) n)

/-- Supported pullback calculated on the geometric family mapping fibers.
The displayed covers and compatible index maps specify its cochain model. -/
def supportPullbackOfFamilies (n : ℤ) :
    H_dR_support (j := UX.ι) (sX := sX) rfl hX hUX n →ₗ[K]
      H_dR_support (j := UY.ι) (sX := sY) rfl hY hUY n :=
  ((complementFiberComparison_isQuasiIso sY UY W hWle hWY hcovY Q σ hσ).equiv n |>.trans
    (H_dR_support_equiv (j := UY.ι) (sX := sY) rfl hY hUY Q
      (complementCover UY W hWle hWY hcovY) σ
      (fun i ↦ UY.ι.preimage_mono (hσ i)) n)).toLinearMap.comp
    ((complementFamilyFiberPullback hf V W hV P Q τ hτ σ hσ hρ).mapH n |>.comp
      (familyFiberToSupportEquiv V P Q τ σ hρ UX hVX hVle hcovX hX hUX n).symm.toLinearMap)

/-- The complete inverse-prism roof commutes with geometric family pullback. -/
theorem augmentationFiberToSupportEquiv_pullback (n : ℤ)
    (x : (KComplex.fib (outerAugmentation sX V P.open_)).H n) :
    supportPullbackOfFamilies hf V W hV P Q τ hτ σ hσ hρ UX UY hVX hWY
        hVle hWle hcovX hcovY hX hUX hY hUY n
        (augmentationFiberToSupportEquiv sX UX V hVle hVX hcovX P (τ ∘ σ) hρ hX hUX n x) =
      augmentationFiberToSupportEquiv sY UY W hWle hWY hcovY Q σ hσ hY hUY n
        ((outerFiberPullback hf V W hV P Q τ hτ).mapH n x) := by
  let EX := familyFiberToSupportEquiv (sX := sX) V P Q τ σ hρ UX hVX hVle hcovX hX hUX n
  let EY := ((complementFiberComparison_isQuasiIso sY UY W hWle hWY hcovY Q σ hσ).equiv n).trans
    (H_dR_support_equiv (j := UY.ι) (sX := sY) rfl hY hUY Q
      (complementCover UY W hWle hWY hcovY) σ
      (fun i ↦ UY.ι.preimage_mono (hσ i)) n)
  change EY ((complementFamilyFiberPullback hf V W hV P Q τ hτ σ hσ hρ).mapH n
      (EX.symm (EX
        (((augmentationPrismComparison_isQuasiIso sX V hVX P (τ ∘ σ) hρ).equiv n).symm x)))) =
    EY (((augmentationPrismComparison_isQuasiIso sY W hWY Q σ hσ).equiv n).symm
      ((outerFiberPullback hf V W hV P Q τ hτ).mapH n x))
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg EY
    (augmentationPrismInverse_pullback hf V W hV P Q τ hτ σ hσ hρ hVX hWY n x).symm

/-- Naturality of the global normal map for the displayed geometric family
models and commuting inner-to-outer refinement indices. -/
theorem globalGysinFromData_restrict_of_compatible_indices
    {ZX ZY : Scheme} [ZX.IsSeparated] [ZY.IsSeparated]
    {iX : ZX ⟶ X} {iY : ZY ⟶ Y} {g : ZY ⟶ ZX}
    (hsq : g ≫ iX = iY ≫ f) (hg : g ≫ (iX ≫ sX) = iY ≫ sY)
    {hZX : Nonempty (FinAffineCover ZX)} {hZY : Nonempty (FinAffineCover ZY)}
    (DX : CoherentNormalData sX V iX hZX P.open_)
    (DY : CoherentNormalData sY W iY hZY Q.open_)
    (hN : NormalPullbackCompatible hf V W hV P Q hsq hg DX DY)
    (hP : OuterConcentrated sX V P.open_) (hQ : OuterConcentrated sY W Q.open_)
    (haffX : ∀ i, IsAffineOpen (iX ⁻¹ᵁ P.open_ i)) (hsrcX : ⨆ i, iX ⁻¹ᵁ P.open_ i = ⊤)
    (haffY : ∀ i, IsAffineOpen (iY ⁻¹ᵁ Q.open_ i)) (hsrcY : ⨆ i, iY ⁻¹ᵁ Q.open_ i = ⊤)
    (n : ℕ) (x : H_dR (iX ≫ sX) hZX n) :
    supportPullbackOfFamilies hf V W hV P Q τ hτ σ hσ hρ UX UY hVX hWY
        hVle hWle hcovX hcovY hX hUX hY hUY (n + 6)
        (globalGysinFromData sX UX V hVle hVX hcovX P (τ ∘ σ) hρ
          DX hP haffX hsrcX hX hUX n x) =
      globalGysinFromData sY UY W hWle hWY hcovY Q σ hσ
        DY hQ haffY hsrcY hY hUY n (H_dR_pullback hg hZY hZX n x) :=
  (augmentationFiberToSupportEquiv_pullback hf V W hV P Q τ hτ σ hσ hρ UX UY hVX hWY
    hVle hWle hcovX hcovY hX hUX hY hUY (n + 6)
    (gysinFromDeRhamToAugmentationFiber DX hP haffX hsrcX n x)).trans
      (congrArg (augmentationFiberToSupportEquiv sY UY W hWle hWY hcovY Q σ hσ hY hUY (n + 6))
        (gysinFromDeRhamToAugmentationFiber_pullback hf V W hV P Q τ hτ hsq hg DX DY
          haffX hsrcX haffY hsrcY hN hP hQ n x))

end SupportedPullback

end QcrGysinBTGlobalOuterRestrictSeal

/-! ## Part 4: Four-vertex normal maps and supported Mayer–Vietoris comparison -/

namespace QcrGysinBTGlobalOuterMVDone

open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterGysin QcrGysinBTGlobalOuterPrism
open QcrGysinBTGlobalOuterMVSeal QcrGysinBTGlobalEnlargeDet

attribute [local irreducible] Sec Sec.commRing Sec.algebra KChainMap.mapH
attribute [local irreducible] H_dR H_dR_support KComplex.boundariesInCycles

variable {K : Type} [CommRing K]

/-- The four vertices, in the order union, first open, second open, overlap. -/
inductive Vertex
  | union | left | right | overlap

/-- Edges of a strict two-open square with specified vertex complexes. -/
structure SquareOn (F : Vertex → KComplex K) where
  f : KChainMap (F .union) (F .left)
  k : KChainMap (F .right) (F .overlap)
  g : KChainMap (F .union) (F .right)
  h : KChainMap (F .left) (F .overlap)
  comm : k.comp g = h.comp f

def SquareOn.square {F : Vertex → KComplex K} (S : SquareOn F) : KChainSquare K where
  A := F .union
  B := F .left
  C := F .right
  D := F .overlap
  f := S.f
  k := S.k
  g := S.g
  h := S.h
  comm := S.comm

attribute [local implicit_reducible] SquareOn.square

/-- Four compatible normal-data vertices. Affineness of the source cover and
of the complement family are separate from the normal coefficient laws. -/
structure NormalVertex (K : Type) [CommRing K] where
  X : Scheme
  Z : Scheme
  sepX : X.IsSeparated
  sepZ : Z.IsSeparated
  s : X ⟶ Spec (CommRingCat.of K)
  i : Z ⟶ X
  hZ : Nonempty (FinAffineCover Z)
  U : X.Opens
  m : ℕ
  V : Fin m → X.Opens
  vle : ∀ j, V j ≤ U
  vaff : ∀ j, IsAffineOpen (V j)
  vcov : ⨆ j, V j = U
  P : FinAffineCover X
  ρ : Fin m → Fin P.m
  hρ : ∀ j, V j ≤ P.open_ (ρ j)
  D : CoherentNormalData s V i hZ P.open_
  concentrated : OuterConcentrated s V P.open_
  zaff : ∀ j, IsAffineOpen (i ⁻¹ᵁ P.open_ j)
  zcov : ⨆ j, i ⁻¹ᵁ P.open_ j = ⊤
  hX : Nonempty (FinAffineCover X)
  hU : Nonempty (FinAffineCover U.toScheme)

attribute [instance] NormalVertex.sepX NormalVertex.sepZ

namespace NormalVertex

variable (v : NormalVertex K)

abbrev source := (familyBicomplex (v.i ≫ v.s) (fun j ↦ v.i ⁻¹ᵁ v.P.open_ j)).tot
abbrev row := outerSupportedRow v.s v.V v.P.open_
abbrev trunc := outerSmartTrunc v.s v.V v.P.open_
abbrev augmented := outerAugComplex v.s v.V v.P.open_
abbrev ambient := ((ambientSections v.s).outer v.P.open_).tot
abbrev complement := (familyBicomplex v.s v.V).tot
abbrev tail := outerTail v.s v.V v.P.open_
abbrev familyFiber := KComplex.fib (ambientToComplement v.s v.V v.P v.ρ v.hρ)
abbrev augmentationFiber := KComplex.fib (outerAugmentation v.s v.V v.P.open_)
abbrev support := supportComplex (j := v.U.ι) (sX := v.s) rfl v.P
  (complementCover v.U v.V v.vle v.vaff v.vcov) v.ρ
  (fun j ↦ v.U.ι.preimage_mono (v.hρ j))
abbrev sourceClass (n : ℕ) := H_dR (v.i ≫ v.s) v.hZ n
abbrev supportClass (n : ℤ) :=
  H_dR_support (j := v.U.ι) (sX := v.s) rfl v.hX v.hU n

def sourceEquiv (n : ℕ) : v.source.H n ≃ₗ[K] v.sourceClass n :=
  H_dR_equiv (v.i ≫ v.s) v.hZ (normalSourceCover v.zaff v.zcov) n

def supportEquiv (n : ℤ) : v.support.H n ≃ₗ[K] v.supportClass n :=
  H_dR_support_equiv (j := v.U.ι) (sX := v.s) rfl v.hX v.hU v.P
    (complementCover v.U v.V v.vle v.vaff v.vcov) v.ρ
    (fun j ↦ v.U.ι.preimage_mono (v.hρ j)) n

def augmentationSupportEquiv (n : ℤ) : v.augmentationFiber.H n ≃ₗ[K] v.supportClass n :=
  augmentationFiberToSupportEquiv v.s v.U v.V v.vle v.vaff v.vcov v.P v.ρ v.hρ v.hX v.hU n

def globalGysin (n : ℕ) : v.sourceClass n →ₗ[K] v.supportClass (n + 6) :=
  globalGysinFromData v.s v.U v.V v.vle v.vaff v.vcov v.P v.ρ v.hρ
    v.D v.concentrated v.zaff v.zcov v.hX v.hU n

end NormalVertex

/-- The four restriction proofs assemble the actual normal maps, with the
unsigned shift by six, into a map of squares. -/
def outerNormalSquareMap (v : Vertex → NormalVertex K)
    (S : SquareOn (fun j ↦ (v j).source))
    (R : SquareOn (fun j ↦ (v j).row))
    (hf : (outerNormalChainMap (v .left).D).comp S.f =
      (shiftChainMap R.f 6).comp (outerNormalChainMap (v .union).D))
    (hk : (outerNormalChainMap (v .overlap).D).comp S.k =
      (shiftChainMap R.k 6).comp (outerNormalChainMap (v .right).D))
    (hg : (outerNormalChainMap (v .right).D).comp S.g =
      (shiftChainMap R.g 6).comp (outerNormalChainMap (v .union).D))
    (hh : (outerNormalChainMap (v .overlap).D).comp S.h =
      (shiftChainMap R.h 6).comp (outerNormalChainMap (v .left).D)) :
    S.square.Map (shiftSixSquare R.square) where
  a := outerNormalChainMap (v .union).D
  b := outerNormalChainMap (v .left).D
  c := outerNormalChainMap (v .right).D
  d := outerNormalChainMap (v .overlap).D
  comm_f := hf
  comm_k := hk
  comm_g := hg
  comm_h := hh

/-- The normal square commutes with the positive boundary after removing the
shift. There is no scalar sign on either side. -/
theorem outerNormalSquareMap_mv (S R : KChainSquare K)
    (N : S.Map (shiftSixSquare R))
    (hS : S.comparison.IsQuasiIso) (hR : R.comparison.IsQuasiIso)
    (hShift : (shiftSixSquare R).comparison.IsQuasiIso)
    (n : ℕ) (x : S.D.H n) :
    shiftCohomologyEquiv R.A 6 (n + 1)
        (N.a.mapH (n + 1) (mayerVietorisConnecting S hS n x)) =
      mayerVietorisConnecting R hR (n + 6)
        (shiftCohomologyEquiv R.D 6 n (N.d.mapH n x)) := by
  rw [QcrGysinBTMVImageSeal.mayerVietorisConnecting_natural N hS hShift]
  exact mayerVietorisConnecting_shiftSix R hR hShift n _

/-- Compatibility laws for four specified vertex maps. -/
structure SquareMapLaws (S T : KChainSquare K)
    (a : KChainMap S.A T.A) (b : KChainMap S.B T.B)
    (c : KChainMap S.C T.C) (d : KChainMap S.D T.D) : Prop where
  f : b.comp S.f = T.f.comp a
  k : d.comp S.k = T.k.comp c
  g : c.comp S.g = T.g.comp a
  h : d.comp S.h = T.h.comp b

def SquareMapLaws.map {S T : KChainSquare K}
    {a : KChainMap S.A T.A} {b : KChainMap S.B T.B}
    {c : KChainMap S.C T.C} {d : KChainMap S.D T.D}
    (L : SquareMapLaws S T a b c d) : S.Map T where
  a := a
  b := b
  c := c
  d := d
  comm_f := L.f
  comm_k := L.k
  comm_g := L.g
  comm_h := L.h

attribute [local implicit_reducible] SquareMapLaws.map

/-- The displayed complexes and their compatible restriction maps. No
cohomological boundary identity is included among these hypotheses. -/
structure OuterMVDiagram (v : Vertex → NormalVertex K) where
  source : SquareOn (fun j ↦ (v j).source)
  row : SquareOn (fun j ↦ (v j).row)
  trunc : SquareOn (fun j ↦ (v j).trunc)
  augmented : SquareOn (fun j ↦ (v j).augmented)
  ambient : SquareOn (fun j ↦ (v j).ambient)
  complement : SquareOn (fun j ↦ (v j).complement)
  tail : SquareOn (fun j ↦ (v j).tail)
  support : SquareOn (fun j ↦ (v j).support)
  normal : SquareMapLaws source.square (shiftSixSquare row.square)
    (outerNormalChainMap (v .union).D) (outerNormalChainMap (v .left).D)
    (outerNormalChainMap (v .right).D) (outerNormalChainMap (v .overlap).D)
  inclusion : SquareMapLaws trunc.square augmented.square
    (smartIncl (v .union).s (v .union).V (v .union).P.open_)
    (smartIncl (v .left).s (v .left).V (v .left).P.open_)
    (smartIncl (v .right).s (v .right).V (v .right).P.open_)
    (smartIncl (v .overlap).s (v .overlap).V (v .overlap).P.open_)
  projection : SquareMapLaws trunc.square row.square
    (smartProj (v .union).s (v .union).V (v .union).P.open_)
    (smartProj (v .left).s (v .left).V (v .left).P.open_)
    (smartProj (v .right).s (v .right).V (v .right).P.open_)
    (smartProj (v .overlap).s (v .overlap).V (v .overlap).P.open_)
  restriction : SquareMapLaws ambient.square complement.square
    (ambientToComplement (v .union).s (v .union).V (v .union).P (v .union).ρ (v .union).hρ)
    (ambientToComplement (v .left).s (v .left).V (v .left).P (v .left).ρ (v .left).hρ)
    (ambientToComplement (v .right).s (v .right).V (v .right).P (v .right).ρ (v .right).hρ)
    (ambientToComplement (v .overlap).s (v .overlap).V (v .overlap).P (v .overlap).ρ (v .overlap).hρ)
  vertical : SquareMapLaws complement.square tail.square
    (verticalAugmentation (v .union).s (v .union).V (v .union).P.open_)
    (verticalAugmentation (v .left).s (v .left).V (v .left).P.open_)
    (verticalAugmentation (v .right).s (v .right).V (v .right).P.open_)
    (verticalAugmentation (v .overlap).s (v .overlap).V (v .overlap).P.open_)
  augmentation : SquareMapLaws ambient.square tail.square
    (outerAugmentation (v .union).s (v .union).V (v .union).P.open_)
    (outerAugmentation (v .left).s (v .left).V (v .left).P.open_)
    (outerAugmentation (v .right).s (v .right).V (v .right).P.open_)
    (outerAugmentation (v .overlap).s (v .overlap).V (v .overlap).P.open_)
  fiberComparison : SquareMapLaws augmented.square augmentation.map.fiber
    (outerFiberComparison (v .union).s (v .union).V (v .union).P.open_)
    (outerFiberComparison (v .left).s (v .left).V (v .left).P.open_)
    (outerFiberComparison (v .right).s (v .right).V (v .right).P.open_)
    (outerFiberComparison (v .overlap).s (v .overlap).V (v .overlap).P.open_)
  complementComparison : SquareMapLaws restriction.map.fiber support.square
    (complementFiberComparison (v .union).s (v .union).U (v .union).V
      (v .union).vle (v .union).vaff (v .union).vcov (v .union).P (v .union).ρ (v .union).hρ)
    (complementFiberComparison (v .left).s (v .left).U (v .left).V
      (v .left).vle (v .left).vaff (v .left).vcov (v .left).P (v .left).ρ (v .left).hρ)
    (complementFiberComparison (v .right).s (v .right).U (v .right).V
      (v .right).vle (v .right).vaff (v .right).vcov (v .right).P (v .right).ρ (v .right).hρ)
    (complementFiberComparison (v .overlap).s (v .overlap).U (v .overlap).V
      (v .overlap).vle (v .overlap).vaff (v .overlap).vcov (v .overlap).P (v .overlap).ρ (v .overlap).hρ)
  prism_f : ∀ n x, tail.f.f (n - 1)
    ((doubleCechPrismHomotopy (v .union).s (v .union).V (v .union).P
      (v .union).ρ (v .union).hρ).h n x) =
    (doubleCechPrismHomotopy (v .left).s (v .left).V (v .left).P
      (v .left).ρ (v .left).hρ).h n (ambient.f.f n x)
  prism_k : ∀ n x, tail.k.f (n - 1)
    ((doubleCechPrismHomotopy (v .right).s (v .right).V (v .right).P
      (v .right).ρ (v .right).hρ).h n x) =
    (doubleCechPrismHomotopy (v .overlap).s (v .overlap).V (v .overlap).P
      (v .overlap).ρ (v .overlap).hρ).h n (ambient.k.f n x)
  prism_g : ∀ n x, tail.g.f (n - 1)
    ((doubleCechPrismHomotopy (v .union).s (v .union).V (v .union).P
      (v .union).ρ (v .union).hρ).h n x) =
    (doubleCechPrismHomotopy (v .right).s (v .right).V (v .right).P
      (v .right).ρ (v .right).hρ).h n (ambient.g.f n x)
  prism_h : ∀ n x, tail.h.f (n - 1)
    ((doubleCechPrismHomotopy (v .left).s (v .left).V (v .left).P
      (v .left).ρ (v .left).hρ).h n x) =
    (doubleCechPrismHomotopy (v .overlap).s (v .overlap).V (v .overlap).P
      (v .overlap).ρ (v .overlap).hρ).h n (ambient.h.f n x)
  source_excision : source.square.comparison.IsQuasiIso
  row_excision : row.square.comparison.IsQuasiIso
  shift_excision : (shiftSixSquare row.square).comparison.IsQuasiIso
  trunc_excision : trunc.square.comparison.IsQuasiIso
  augmented_excision : augmented.square.comparison.IsQuasiIso
  family_excision : restriction.map.fiber.comparison.IsQuasiIso
  augmentation_excision : augmentation.map.fiber.comparison.IsQuasiIso
  support_excision : support.square.comparison.IsQuasiIso

namespace OuterMVDiagram

variable {v : Vertex → NormalVertex K} (M : OuterMVDiagram v)

/-- The supported boundary, in the actual `H_dR_support` groups of the
vertices, calculated on their support complexes. -/
def supportedConnecting (n : ℤ) :
    (v .overlap).supportClass n →ₗ[K] (v .union).supportClass (n + 1) :=
  ((v .union).supportEquiv (n + 1)).toLinearMap.comp
    ((mayerVietorisConnecting M.support.square M.support_excision n).comp
      ((v .overlap).supportEquiv n).symm.toLinearMap)

/-- Source Mayer–Vietoris in cover-independent de Rham cohomology. -/
def sourceConnecting (n : ℕ) :
    (v .overlap).sourceClass n →ₗ[K] (v .union).sourceClass (n + 1) :=
  ((v .union).sourceEquiv (n + 1)).toLinearMap.comp
    ((mayerVietorisConnecting M.source.square M.source_excision n).comp
      ((v .overlap).sourceEquiv n).symm.toLinearMap)

/-- The inverse smart roof and the outer fiber comparison preserve MV. -/
theorem supportedRowFiberEquiv_mv (n : ℤ) (x : (v .overlap).row.H n) :
    supportedRowFiberEquiv (v .union).s (v .union).V (v .union).P.open_
        (v .union).concentrated (n + 1)
        (mayerVietorisConnecting M.row.square M.row_excision n x) =
      mayerVietorisConnecting M.augmentation.map.fiber M.augmentation_excision n
        (supportedRowFiberEquiv (v .overlap).s (v .overlap).V (v .overlap).P.open_
          (v .overlap).concentrated n x) := by
  change M.fiberComparison.map.a.mapH (n + 1)
    (M.inclusion.map.a.mapH (n + 1)
      (((smartProj_isQuasiIso (v .union).s (v .union).V (v .union).P.open_
        (v .union).concentrated).equiv (n + 1)).symm
        (mayerVietorisConnecting M.row.square M.row_excision n x))) = _
  rw [QcrGysinBTGlobalOuterRestrictMV.mayerVietorisConnecting_inverse
    M.projection.map M.trunc_excision M.row_excision
    (smartProj_isQuasiIso (v .union).s (v .union).V (v .union).P.open_ (v .union).concentrated)
    (smartProj_isQuasiIso (v .overlap).s (v .overlap).V (v .overlap).P.open_ (v .overlap).concentrated)]
  rw [QcrGysinBTMVImageSeal.mayerVietorisConnecting_natural
    M.inclusion.map M.trunc_excision M.augmented_excision]
  exact QcrGysinBTMVImageSeal.mayerVietorisConnecting_natural
    M.fiberComparison.map M.augmented_excision M.augmentation_excision n _

/-- The geometric prisms, inverted simultaneously at union and overlap,
preserve the positive boundary. -/
theorem augmentationPrismInverse_mv (n : ℤ) (x : (v .overlap).augmentationFiber.H n) :
    ((augmentationPrismComparison_isQuasiIso (v .union).s (v .union).V
      (v .union).vaff (v .union).P (v .union).ρ (v .union).hρ).equiv (n + 1)).symm
        (mayerVietorisConnecting M.augmentation.map.fiber M.augmentation_excision n x) =
      mayerVietorisConnecting M.restriction.map.fiber M.family_excision n
        (((augmentationPrismComparison_isQuasiIso (v .overlap).s (v .overlap).V
          (v .overlap).vaff (v .overlap).P (v .overlap).ρ (v .overlap).hρ).equiv n).symm x) := by
  exact prismFiberSquare_inverse_mv
    (u := M.restriction.map) (v := M.vertical.map) (w := M.augmentation.map)
    (doubleCechPrismHomotopy (v .union).s (v .union).V (v .union).P (v .union).ρ (v .union).hρ)
    (doubleCechPrismHomotopy (v .left).s (v .left).V (v .left).P (v .left).ρ (v .left).hρ)
    (doubleCechPrismHomotopy (v .right).s (v .right).V (v .right).P (v .right).ρ (v .right).hρ)
    (doubleCechPrismHomotopy (v .overlap).s (v .overlap).V (v .overlap).P (v .overlap).ρ (v .overlap).hρ)
    M.prism_f M.prism_k M.prism_g M.prism_h
    M.family_excision M.augmentation_excision
    (verticalAugmentation_isQuasiIso (v .union).s (v .union).V (v .union).vaff (v .union).P)
    (verticalAugmentation_isQuasiIso (v .overlap).s (v .overlap).V (v .overlap).vaff (v .overlap).P) n x

/-- The full inverse-prism roof preserves the positive boundary in the
canonical supported groups of the displayed support square. -/
theorem augmentationFiberToSupportEquiv_mv (n : ℤ)
    (x : (v .overlap).augmentationFiber.H n) :
    (v .union).augmentationSupportEquiv (n + 1)
        (mayerVietorisConnecting M.augmentation.map.fiber M.augmentation_excision n x) =
      M.supportedConnecting n ((v .overlap).augmentationSupportEquiv n x) := by
  change (v .union).supportEquiv (n + 1)
    (M.complementComparison.map.a.mapH (n + 1)
      (((augmentationPrismComparison_isQuasiIso (v .union).s (v .union).V
        (v .union).vaff (v .union).P (v .union).ρ (v .union).hρ).equiv (n + 1)).symm
        (mayerVietorisConnecting M.augmentation.map.fiber M.augmentation_excision n x))) =
    (v .union).supportEquiv (n + 1)
      (mayerVietorisConnecting M.support.square M.support_excision n
        (((v .overlap).supportEquiv n).symm
          ((v .overlap).supportEquiv n (M.complementComparison.map.d.mapH n
            (((augmentationPrismComparison_isQuasiIso (v .overlap).s (v .overlap).V
              (v .overlap).vaff (v .overlap).P (v .overlap).ρ (v .overlap).hρ).equiv n).symm x)))))
  rw [LinearEquiv.symm_apply_apply, M.augmentationPrismInverse_mv]
  exact congrArg ((v .union).supportEquiv (n + 1))
    (QcrGysinBTMVImageSeal.mayerVietorisConnecting_natural
      M.complementComparison.map M.family_excision M.support_excision n _)

/-- Degree-six Gysin commutes with MV in the augmentation fibers. -/
theorem gysinToAugmentationFiber_mv (n : ℕ) (x : (v .overlap).source.H n) :
    gysinToAugmentationFiber (v .union).D (v .union).concentrated (n + 1)
        (mayerVietorisConnecting M.source.square M.source_excision n x) =
      mayerVietorisConnecting M.augmentation.map.fiber M.augmentation_excision (n + 6)
        (gysinToAugmentationFiber (v .overlap).D (v .overlap).concentrated n x) := by
  exact (congrArg (supportedRowFiberEquiv (v .union).s (v .union).V
    (v .union).P.open_ (v .union).concentrated ((n : ℤ) + 6 + 1))
    (outerNormalSquareMap_mv M.source.square M.row.square M.normal.map
      M.source_excision M.row_excision M.shift_excision n x)).trans
    (M.supportedRowFiberEquiv_mv (n + 6)
      (shiftCohomologyEquiv (v .overlap).row 6 n (M.normal.map.d.mapH n x)))

end OuterMVDiagram

attribute [local irreducible] augmentationFiberToSupportEquiv gysinToAugmentationFiber
attribute [local irreducible] H_dR_equiv supportedRowFiberEquiv outerNormalChainMap

/-- All-degree transport for an explicitly compatible diagram of models.
The canonical-cover comparison is stated separately below. -/
theorem globalGysinFromData_mv_of_diagram {v : Vertex → NormalVertex K}
    (M : OuterMVDiagram v) (n : ℕ) (α : (v .overlap).sourceClass n) :
    (v .union).globalGysin (n + 1) (M.sourceConnecting n α) =
      M.supportedConnecting (n + 6) ((v .overlap).globalGysin n α) := by
  change (v .union).augmentationSupportEquiv ((n + 1) + 6)
    (gysinToAugmentationFiber (v .union).D (v .union).concentrated (n + 1)
      (((v .union).sourceEquiv (n + 1)).symm
        ((v .union).sourceEquiv (n + 1)
          (mayerVietorisConnecting M.source.square M.source_excision n
            (((v .overlap).sourceEquiv n).symm α))))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact (congrArg ((v .union).augmentationSupportEquiv ((n + 1) + 6))
    (M.gysinToAugmentationFiber_mv n
      (((v .overlap).sourceEquiv n).symm α))).trans
    (M.augmentationFiberToSupportEquiv_mv (n + 6) _)

section CanonicalSupportedMV

variable {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {U V : X.Opens} {U' V' : Y.Opens}
variable {QX : ExcisionCoverQuad U V} {QY : ExcisionCoverQuad U' V'}
variable (E : SupportExcisionCoverMap sX sY QX QY)
variable (hX : U ⊔ V = ⊤) (hY : U' ⊔ V' = ⊤)

/-- Identification with the existing canonical supported MV boundary.
In particular this applies to a comparison from a complement-family fiber
square; the sign is exactly positive. -/
theorem complementFamilyFiber_mv {F : KChainSquare K}
    (q : F.Map E.chainMap.fiber) (hF : F.comparison.IsQuasiIso)
    (n : ℤ) (x : F.D.H n) :
    E.globalEquiv (n + 1)
        (q.a.mapH (n + 1) (mayerVietorisConnecting F hF n x)) =
      supportedMayerVietorisConnecting E hX hY n
        (E.overlapEquiv n (q.d.mapH n x)) := by
  simpa only [supportedMayerVietorisConnecting, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using
    congrArg (E.globalEquiv (n + 1))
      (QcrGysinBTMVImageSeal.mayerVietorisConnecting_natural q hF
        (E.chainMap.fiber_comparison_isQuasiIso
          (QX.comparison_isQuasiIso sX hX) (QY.comparison_isQuasiIso sY hY)) n x)

/-- The all-degree positive law in the existing canonical supported groups,
for a specified comparison of the displayed support models with the canonical
cover diagram. The comparison `q` is an explicit cochain-level input. -/
theorem globalGysinFromData_mv {v : Vertex → NormalVertex K}
    (M : OuterMVDiagram v) (q : M.support.square.Map E.chainMap.fiber)
    (n : ℕ) (α : (v .overlap).sourceClass n) :
    E.globalEquiv ((n + 6) + 1)
        (q.a.mapH ((n + 6) + 1)
          (((v .union).supportEquiv ((n + 6) + 1)).symm
            ((v .union).globalGysin (n + 1) (M.sourceConnecting n α)))) =
      supportedMayerVietorisConnecting E hX hY (n + 6)
        (E.overlapEquiv (n + 6)
          (q.d.mapH (n + 6)
            (((v .overlap).supportEquiv (n + 6)).symm
              ((v .overlap).globalGysin n α)))) := by
  rw [globalGysinFromData_mv_of_diagram M n α]
  change E.globalEquiv ((n + 6) + 1)
    (q.a.mapH ((n + 6) + 1)
      (((v .union).supportEquiv ((n + 6) + 1)).symm
        ((v .union).supportEquiv ((n + 6) + 1)
          (mayerVietorisConnecting M.support.square M.support_excision (n + 6)
            (((v .overlap).supportEquiv (n + 6)).symm
              ((v .overlap).globalGysin n α)))))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact complementFamilyFiber_mv E hX hY q M.support_excision (n + 6) _

end CanonicalSupportedMV

end QcrGysinBTGlobalOuterMVDone

/-! ## Part 5: The projection cover and its supported Mayer–Vietoris square -/

namespace QcrGysinBTGlobalOuterMVConcrete

open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrTraceFormInstance
open QcrGysinBTCoherentDescent QcrGysinBTCurveCoverMV
open QcrGysinBTGlobalOuterRoof QcrGysinBTGlobalOuterMVDone

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KChainMap.mapH H_dR H_dR_support

/-- Boolean coordinates retain the divisor square's union/left/right/overlap order. -/
def projectionVertex (u : Fin 2 × Fin 2) : QcrGysinBTCurveCoverMV.Vertex :=
  if u.1 = 0 then (if u.2 = 0 then .overlap else .right)
  else (if u.2 = 0 then .left else .union)

open QcrGysinBT (ambientToProjective)
open QcrGysinBTCurveMVSign (projectionAmbientOpen)

/-- The concrete diamond is the pullback of the frozen divisor-side diamond. -/
theorem projectionVertex_preimage (u : Fin 2 × Fin 2) :
    ambientToProjective ⁻¹ᵁ QcrGysinBTDivisorRoof.divisorMVOpenHom u =
      vertexOpen (projectionVertex u) := by
  rcases u with ⟨u₀, u₁⟩
  fin_cases u₀ <;> fin_cases u₁
  · change ambientToProjective ⁻¹ᵁ (projectionAmbientOpen 0 ⊓ projectionAmbientOpen 1) = X₀ ⊓ X₁
    rw [Scheme.Hom.preimage_inf, ← X_eq_preimage, ← X_eq_preimage]
  · exact (X_eq_preimage 1).symm
  · exact (X_eq_preimage 0).symm
  · change ambientToProjective ⁻¹ᵁ (projectionAmbientOpen 0 ⊔ projectionAmbientOpen 1) = X₀ ⊔ X₁
    rw [Scheme.Hom.preimage_sup, ← X_eq_preimage, ← X_eq_preimage]

/-- The actual projection diamond in the opens of the hypersurface product. -/
def projectionOpenHom : LatticeHom (Fin 2 × Fin 2) ambientXL.Opens where
  toFun u := vertexOpen (projectionVertex u)
  map_sup' a b := by
    rw [← projectionVertex_preimage (a ⊔ b), ← projectionVertex_preimage a,
      ← projectionVertex_preimage b, map_sup, Scheme.Hom.preimage_sup]
  map_inf' a b := by
    rw [← projectionVertex_preimage (a ⊓ b), ← projectionVertex_preimage a,
      ← projectionVertex_preimage b, map_inf, Scheme.Hom.preimage_inf]

/-- The four frozen affine families, as an actual coherent system of covers. -/
def concreteCoverSystem : AffineOpenCoverSystem ambientXL (Fin 2 × Fin 2) where
  open_ := projectionOpenHom
  m := coverSize
  chart u := restrictedFamily (projectionVertex u)
  chart_le _ _ := inf_le_left
  chart_affine u := restrictedFamily_isAffine (projectionVertex u)
  chart_cover u := restrictedFamily_covers (projectionVertex u)
  chart_mono h _ := inf_le_inf_right _ (OrderHomClass.mono projectionOpenHom h)

/-- The actual curve-complement covers, with the ambient index retained as first factor. -/
def concreteComplementCoverSystem := concreteCoverSystem.complementSystem U_C CW

/-- The inclusion of the curve complement, on the same projection diamond. -/
def concreteSupportInclusion : concreteCoverSystem.Inclusion concreteComplementCoverSystem :=
  concreteCoverSystem.complementInclusion U_C CW

/-- The supported square on `N_X`, `X₀`, `X₁`, and `X₀ ∩ X₁`. -/
def concreteSupportedSquare : KChainSquare GenericField :=
  ((concreteSupportInclusion.chainMap sAmbientXL).squareMap (1, 0) (0, 1)).fiber

/-- Geometric excision for the displayed square. -/
theorem concreteSupportedSquare_excision : concreteSupportedSquare.comparison.IsQuasiIso :=
  ((concreteSupportInclusion.chainMap sAmbientXL).squareMap (1, 0) (0, 1)).fiber_comparison_isQuasiIso
    (concreteCoverSystem.restrictionSystem_excision sAmbientXL (1, 0) (0, 1))
    (concreteComplementCoverSystem.restrictionSystem_excision sAmbientXL (1, 0) (0, 1))

/-- The even codimension-three displacement has positive connecting sign. -/
theorem concreteConnectingSign : (-1 : ℤ) ^ 6 = 1 :=
  QcrGysinBTGlobalOuterMVSeal.degreeSixConnectingSign

section SystemQuad

variable {S : Scheme} {L : Type} [DistribLattice L]
variable (D : AffineOpenCoverSystem S L) (l r : L)

abbrev systemUnion := D.open_ (l ⊔ r)
abbrev systemLeft := (systemUnion D l r).ι ⁻¹ᵁ D.open_ l
abbrev systemRight := (systemUnion D l r).ι ⁻¹ᵁ D.open_ r

theorem systemPair_covers : systemLeft D l r ⊔ systemRight D l r = ⊤ := by
  rw [← Scheme.Hom.preimage_sup, ← map_sup, Scheme.Opens.ι_preimage_self]

def systemLeftIso : (systemLeft D l r).toScheme ≅ (D.open_ l).toScheme :=
  regularImmersionNestedOpenIso _ _ _ (by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (OrderHomClass.mono D.open_ le_sup_left)])

def systemRightIso : (systemRight D l r).toScheme ≅ (D.open_ r).toScheme :=
  regularImmersionNestedOpenIso _ _ _ (by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (OrderHomClass.mono D.open_ le_sup_right)])

def systemOverlapIso : (systemLeft D l r ⊓ systemRight D l r).toScheme ≅
    (D.open_ (l ⊓ r)).toScheme :=
  regularImmersionNestedOpenIso _ _ _ (by
    rw [← Scheme.Hom.preimage_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (inf_le_left.trans (OrderHomClass.mono D.open_ le_sup_left)), map_inf])

theorem systemLeftIso_fac :
    (systemLeftIso D l r).hom ≫ (D.open_ l).ι =
      (systemLeft D l r).ι ≫ (systemUnion D l r).ι :=
  regularImmersionNestedOpenIso_fac _ _ _ _

theorem systemRightIso_fac :
    (systemRightIso D l r).hom ≫ (D.open_ r).ι =
      (systemRight D l r).ι ≫ (systemUnion D l r).ι :=
  regularImmersionNestedOpenIso_fac _ _ _ _

theorem systemOverlapIso_fac :
    (systemOverlapIso D l r).hom ≫ (D.open_ (l ⊓ r)).ι =
      (systemLeft D l r ⊓ systemRight D l r).ι ≫ (systemUnion D l r).ι :=
  regularImmersionNestedOpenIso_fac _ _ _ _

theorem systemLeftIso_union :
    (systemLeftIso D l r).hom ≫ S.homOfLE (OrderHomClass.mono D.open_ le_sup_left) =
      (systemLeft D l r).ι := by
  rw [← cancel_mono (systemUnion D l r).ι, Category.assoc,
    Scheme.homOfLE_ι, systemLeftIso_fac]

theorem systemRightIso_union :
    (systemRightIso D l r).hom ≫ S.homOfLE (OrderHomClass.mono D.open_ le_sup_right) =
      (systemRight D l r).ι := by
  rw [← cancel_mono (systemUnion D l r).ι, Category.assoc,
    Scheme.homOfLE_ι, systemRightIso_fac]

theorem systemOverlapIso_left :
    (systemOverlapIso D l r).hom ≫ S.homOfLE (OrderHomClass.mono D.open_ inf_le_left) =
      (systemUnion D l r).toScheme.homOfLE
        (inf_le_left : systemLeft D l r ⊓ systemRight D l r ≤ systemLeft D l r) ≫
        (systemLeftIso D l r).hom := by
  rw [← cancel_mono (D.open_ l).ι, Category.assoc, Category.assoc,
    Scheme.homOfLE_ι, systemOverlapIso_fac, systemLeftIso_fac,
    ← Category.assoc, Scheme.homOfLE_ι]

theorem systemOverlapIso_right :
    (systemOverlapIso D l r).hom ≫ S.homOfLE (OrderHomClass.mono D.open_ inf_le_right) =
      (systemUnion D l r).toScheme.homOfLE
        (inf_le_right : systemLeft D l r ⊓ systemRight D l r ≤ systemRight D l r) ≫
        (systemRightIso D l r).hom := by
  rw [← cancel_mono (D.open_ r).ι, Category.assoc, Category.assoc,
    Scheme.homOfLE_ι, systemOverlapIso_fac, systemRightIso_fac,
    ← Category.assoc, Scheme.homOfLE_ι]

/-- An explicit excision quadruple over the union, retaining every chart index. -/
def systemExcisionQuad : ExcisionCoverQuad (systemLeft D l r) (systemRight D l r) where
  CovX := D.cover (l ⊔ r)
  CovU := regularImmersionCoverPullbackIso (systemLeftIso D l r) (D.cover l)
  CovV := regularImmersionCoverPullbackIso (systemRightIso D l r) (D.cover r)
  CovUV := regularImmersionCoverPullbackIso (systemOverlapIso D l r) (D.cover (l ⊓ r))
  ρX := id
  hρX i x hx := by
    have h := D.cover_restrict_le (le_sup_left : l ≤ l ⊔ r) i hx
    change (systemLeft D l r).ι x ∈ (D.cover (l ⊔ r)).open_ i
    rw [← systemLeftIso_union D l r]
    exact h
  πV := id
  hπV i x hx := by
    have h := D.cover_restrict_le (le_sup_right : r ≤ l ⊔ r) i hx
    change (systemRight D l r).ι x ∈ (D.cover (l ⊔ r)).open_ i
    rw [← systemRightIso_union D l r]
    exact h
  πUV := id
  hπUV i x hx := by
    have h := D.cover_restrict_le (inf_le_left : l ⊓ r ≤ l) i hx
    change (systemLeftIso D l r).hom
      ((systemUnion D l r).toScheme.homOfLE inf_le_left x) ∈ (D.cover l).open_ i
    rw [← Scheme.Hom.comp_apply, ← systemOverlapIso_left D l r,
      Scheme.Hom.comp_apply]
    exact h
  ρV := id
  hρV i x hx := by
    have h := D.cover_restrict_le (inf_le_right : l ⊓ r ≤ r) i hx
    change (systemRightIso D l r).hom
      ((systemUnion D l r).toScheme.homOfLE inf_le_right x) ∈ (D.cover r).open_ i
    rw [← Scheme.Hom.comp_apply, ← systemOverlapIso_right D l r,
      Scheme.Hom.comp_apply]
    exact h
  hidx := rfl

variable {D l r} {F : AffineOpenCoverSystem S L} (j : D.Inclusion F)

/-- The complement map on the first nested open. -/
def systemMapLeft :=
  (systemLeftIso F l r).hom ≫ S.homOfLE (j.open_le l) ≫ (systemLeftIso D l r).inv

/-- The complement map on the second nested open. -/
def systemMapRight :=
  (systemRightIso F l r).hom ≫ S.homOfLE (j.open_le r) ≫ (systemRightIso D l r).inv

/-- The complement map on the nested overlap. -/
def systemMapOverlap :=
  (systemOverlapIso F l r).hom ≫ S.homOfLE (j.open_le (l ⊓ r)) ≫
    (systemOverlapIso D l r).inv

theorem systemMapLeft_square :
    systemMapLeft (l := l) (r := r) j ≫ (systemLeft D l r).ι =
      (systemLeft F l r).ι ≫ S.homOfLE (j.open_le (l ⊔ r)) := by
  rw [systemMapLeft, ← systemLeftIso_union D l r, ← systemLeftIso_union F l r]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Scheme.homOfLE_homOfLE]

theorem systemMapRight_square :
    systemMapRight (l := l) (r := r) j ≫ (systemRight D l r).ι =
      (systemRight F l r).ι ≫ S.homOfLE (j.open_le (l ⊔ r)) := by
  rw [systemMapRight, ← systemRightIso_union D l r, ← systemRightIso_union F l r]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Scheme.homOfLE_homOfLE]

theorem systemMapOverlap_left :
    systemMapOverlap (l := l) (r := r) j ≫ (systemUnion D l r).toScheme.homOfLE
        (inf_le_left : systemLeft D l r ⊓ systemRight D l r ≤ systemLeft D l r) =
      (systemUnion F l r).toScheme.homOfLE
        (inf_le_left : systemLeft F l r ⊓ systemRight F l r ≤ systemLeft F l r) ≫
        systemMapLeft j := by
  apply (cancel_mono (systemLeftIso D l r).hom).mp
  simp only [Category.assoc, systemMapLeft, systemMapOverlap, Iso.inv_hom_id,
    Category.comp_id]
  rw [← systemOverlapIso_left D l r]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc _ (systemLeftIso F l r).hom, ← systemOverlapIso_left F l r]
  simp only [Category.assoc, Scheme.homOfLE_homOfLE]

theorem systemMapOverlap_right :
    systemMapOverlap (l := l) (r := r) j ≫ (systemUnion D l r).toScheme.homOfLE
        (inf_le_right : systemLeft D l r ⊓ systemRight D l r ≤ systemRight D l r) =
      (systemUnion F l r).toScheme.homOfLE
        (inf_le_right : systemLeft F l r ⊓ systemRight F l r ≤ systemRight F l r) ≫
        systemMapRight j := by
  apply (cancel_mono (systemRightIso D l r).hom).mp
  simp only [Category.assoc, systemMapRight, systemMapOverlap, Iso.inv_hom_id,
    Category.comp_id]
  rw [← systemOverlapIso_right D l r]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc _ (systemRightIso F l r).hom, ← systemOverlapIso_right F l r]
  simp only [Category.assoc, Scheme.homOfLE_homOfLE]

variable {K : Type} [CommRing K] (s : S ⟶ Spec (CommRingCat.of K))

/-- A canonical supported excision map, with no cohomological compatibility assumed. -/
def systemSupportExcisionMap :
    SupportExcisionCoverMap ((systemUnion D l r).ι ≫ s) ((systemUnion F l r).ι ≫ s)
      (systemExcisionQuad D l r) (systemExcisionQuad F l r) where
  jX := S.homOfLE (j.open_le (l ⊔ r))
  jU := systemMapLeft j
  jV := systemMapRight j
  jUV := systemMapOverlap j
  overX := by rw [← Category.assoc, Scheme.homOfLE_ι]
  overU := by rw [← Category.assoc, systemMapLeft_square, Category.assoc,
    ← Category.assoc (S.homOfLE _), Scheme.homOfLE_ι]
  overV := by rw [← Category.assoc, systemMapRight_square, Category.assoc,
    ← Category.assoc (S.homOfLE _), Scheme.homOfLE_ι]
  overUV := by
    rw [← Category.assoc (systemLeft D l r ⊓ systemRight D l r).ι,
      ← systemOverlapIso_fac D l r]
    simp only [systemMapOverlap, Category.assoc, Iso.inv_hom_id_assoc,
      Scheme.homOfLE_ι_assoc]
    rw [← Category.assoc, systemOverlapIso_fac F l r, Category.assoc]
  squareU := systemMapLeft_square j
  squareV := systemMapRight_square j
  squareLeft := systemMapOverlap_left j
  squareRight := systemMapOverlap_right j
  rX := j.index
  rU := j.index
  rV := j.index
  rUV := j.index
  hrX := j.cover_le (l ⊔ r)
  hrU i := by
    change (systemLeftIso F l r).hom ⁻¹ᵁ (F.cover l).open_ i ≤
      systemMapLeft j ⁻¹ᵁ ((systemLeftIso D l r).hom ⁻¹ᵁ (D.cover l).open_ (j.index i))
    rw [← Scheme.Hom.comp_preimage, systemMapLeft, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Scheme.Hom.comp_preimage]
    exact (systemLeftIso F l r).hom.preimage_mono (j.cover_le l i)
  hrV i := by
    change (systemRightIso F l r).hom ⁻¹ᵁ (F.cover r).open_ i ≤
      systemMapRight j ⁻¹ᵁ ((systemRightIso D l r).hom ⁻¹ᵁ (D.cover r).open_ (j.index i))
    rw [← Scheme.Hom.comp_preimage, systemMapRight, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Scheme.Hom.comp_preimage]
    exact (systemRightIso F l r).hom.preimage_mono (j.cover_le r i)
  hrUV i := by
    change (systemOverlapIso F l r).hom ⁻¹ᵁ (F.cover (l ⊓ r)).open_ i ≤
      systemMapOverlap j ⁻¹ᵁ
        ((systemOverlapIso D l r).hom ⁻¹ᵁ (D.cover (l ⊓ r)).open_ (j.index i))
    rw [← Scheme.Hom.comp_preimage, systemMapOverlap, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Scheme.Hom.comp_preimage]
    exact (systemOverlapIso F l r).hom.preimage_mono (j.cover_le (l ⊓ r) i)
  indicesU := rfl
  indicesV := rfl
  indicesLeft := rfl
  indicesRight := rfl

attribute [local implicit_reducible] systemExcisionQuad regularImmersionCoverPullbackIso

variable (D l r)

private theorem pullback_congr {A B : Scheme}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    {f g : A ⟶ B} (hfg : f = g) (hf : f ≫ sB = sA) (hg : g ≫ sB = sA)
    (CA : FinAffineCover A) (CB : FinAffineCover B)
    (idx : Fin CA.m → Fin CB.m)
    (hr : ∀ i, CA.open_ i ≤ f ⁻¹ᵁ CB.open_ (idx i))
    (hr' : ∀ i, CA.open_ i ≤ g ⁻¹ᵁ CB.open_ (idx i)) :
    pullbackChainMap hf CA CB idx hr = pullbackChainMap hg CA CB idx hr' := by
  subst g
  rfl

def systemLeftChain :
    KChainMap (cechDeRhamComplex ((D.open_ l).ι ≫ s) (D.cover l))
      (cechDeRhamComplex ((systemLeft D l r).ι ≫ (systemUnion D l r).ι ≫ s)
        (systemExcisionQuad D l r).CovU) :=
  pullbackChainMap (f := (systemLeftIso D l r).hom)
    (by rw [← Category.assoc, systemLeftIso_fac, Category.assoc])
    (systemExcisionQuad D l r).CovU (D.cover l) id (fun _ ↦ le_rfl)

def systemRightChain :
    KChainMap (cechDeRhamComplex ((D.open_ r).ι ≫ s) (D.cover r))
      (cechDeRhamComplex ((systemRight D l r).ι ≫ (systemUnion D l r).ι ≫ s)
        (systemExcisionQuad D l r).CovV) :=
  pullbackChainMap (f := (systemRightIso D l r).hom)
    (by rw [← Category.assoc, systemRightIso_fac, Category.assoc])
    (systemExcisionQuad D l r).CovV (D.cover r) id (fun _ ↦ le_rfl)

def systemOverlapChain :
    KChainMap (cechDeRhamComplex ((D.open_ (l ⊓ r)).ι ≫ s) (D.cover (l ⊓ r)))
      (cechDeRhamComplex ((systemLeft D l r ⊓ systemRight D l r).ι ≫ (systemUnion D l r).ι ≫ s)
        (systemExcisionQuad D l r).CovUV) :=
  pullbackChainMap (f := (systemOverlapIso D l r).hom)
    (by rw [← Category.assoc, systemOverlapIso_fac, Category.assoc])
    (systemExcisionQuad D l r).CovUV (D.cover (l ⊓ r)) id (fun _ ↦ le_rfl)

/-- Identifying the system square with its explicit excision quadruple. -/
def systemQuadMap :
    ((D.restrictionSystem s).square l r).Map
      ((systemExcisionQuad D l r).toChainSquare ((systemUnion D l r).ι ≫ s)) where
  a := KChainMap.id _
  b := systemLeftChain D l r s
  c := systemRightChain D l r s
  d := systemOverlapChain D l r s
  comm_f :=
    (pullbackChainMap_comp
      (f := (systemLeftIso D l r).hom)
      (g := S.homOfLE (OrderHomClass.mono D.open_ le_sup_left))
      (by rw [← Category.assoc, systemLeftIso_fac, Category.assoc])
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (systemExcisionQuad D l r).CovU (D.cover l) (D.cover (l ⊔ r))
      id (fun _ ↦ le_rfl) id (D.cover_restrict_le le_sup_left)).trans
      ((pullback_congr (systemLeftIso_union D l r) _ rfl
        (systemExcisionQuad D l r).CovU (D.cover (l ⊔ r))
        id _ (systemExcisionQuad D l r).hρX).trans (KChainMap.comp_id _).symm)
  comm_g :=
    (pullbackChainMap_comp
      (f := (systemRightIso D l r).hom)
      (g := S.homOfLE (OrderHomClass.mono D.open_ le_sup_right))
      (by rw [← Category.assoc, systemRightIso_fac, Category.assoc])
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (systemExcisionQuad D l r).CovV (D.cover r) (D.cover (l ⊔ r))
      id (fun _ ↦ le_rfl) id (D.cover_restrict_le le_sup_right)).trans
      ((pullback_congr (systemRightIso_union D l r) _ rfl
        (systemExcisionQuad D l r).CovV (D.cover (l ⊔ r))
        id _ (systemExcisionQuad D l r).hπV).trans (KChainMap.comp_id _).symm)
  comm_h := pullbackChainMap_square
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, systemLeftIso_fac, Category.assoc])
    (by rw [← Category.assoc, systemOverlapIso_fac, Category.assoc])
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (systemOverlapIso_left D l r)
    (D.cover l) (D.cover (l ⊓ r)) (systemExcisionQuad D l r).CovU
    (systemExcisionQuad D l r).CovUV id (D.cover_restrict_le inf_le_left)
    id (fun _ ↦ le_rfl) id (fun _ ↦ le_rfl) id (systemExcisionQuad D l r).hπUV rfl
  comm_k := pullbackChainMap_square
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, systemRightIso_fac, Category.assoc])
    (by rw [← Category.assoc, systemOverlapIso_fac, Category.assoc])
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (systemOverlapIso_right D l r)
    (D.cover r) (D.cover (l ⊓ r)) (systemExcisionQuad D l r).CovV
    (systemExcisionQuad D l r).CovUV id (D.cover_restrict_le inf_le_right)
    id (fun _ ↦ le_rfl) id (fun _ ↦ le_rfl) id (systemExcisionQuad D l r).hρV rfl

variable {D l r}

/-- The overlap face of the cover-change cube, retained for reuse. -/
theorem systemSupportOverlap_comm :
    (systemSupportExcisionMap (l := l) (r := r) j s).chainMap.d.comp (systemQuadMap D l r s).d =
      (systemQuadMap F l r s).d.comp ((j.chainMap s).squareMap l r).d := by
  symm
  exact pullbackChainMap_square
    (f₁ := S.homOfLE (j.open_le (l ⊓ r)))
    (f₂ := (systemOverlapIso D l r).hom)
    (g₁ := (systemOverlapIso F l r).hom)
    (g₂ := systemMapOverlap j)
    (sA := (D.open_ (l ⊓ r)).ι ≫ s) (sB := (F.open_ (l ⊓ r)).ι ≫ s)
    (sC := (systemLeft D l r ⊓ systemRight D l r).ι ≫ (systemUnion D l r).ι ≫ s)
    (sD := (systemLeft F l r ⊓ systemRight F l r).ι ≫ (systemUnion F l r).ι ≫ s)
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, systemOverlapIso_fac, Category.assoc])
    (by rw [← Category.assoc, systemOverlapIso_fac, Category.assoc])
    (systemSupportExcisionMap (l := l) (r := r) j s).overUV
    (by simp only [systemMapOverlap, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (D.cover (l ⊓ r)) (F.cover (l ⊓ r)) (systemExcisionQuad D l r).CovUV
    (systemExcisionQuad F l r).CovUV j.index (j.cover_le (l ⊓ r))
    id (fun _ ↦ le_rfl) id (fun _ ↦ le_rfl) j.index
    (systemSupportExcisionMap (l := l) (r := r) j s).hrUV rfl

/-- The four nested-open identifications form a strict map of supported squares. -/
def systemSupportSquareMap :
    ((j.chainMap s).squareMap l r).fiber.Map (systemSupportExcisionMap (l := l) (r := r) j s).chainMap.fiber :=
  QcrGysinBTDivisorRoof.fiberSquareMap ((j.chainMap s).squareMap l r)
    (systemSupportExcisionMap (l := l) (r := r) j s).chainMap (systemQuadMap D l r s) (systemQuadMap F l r s)
    ((KChainMap.comp_id ((j.chainMap s).app (l ⊔ r))).trans
      (KChainMap.id_comp ((j.chainMap s).app (l ⊔ r))).symm)
    (by
      symm
      exact pullbackChainMap_square
        (f₁ := S.homOfLE (j.open_le l))
        (f₂ := (systemLeftIso D l r).hom)
        (g₁ := (systemLeftIso F l r).hom)
        (g₂ := systemMapLeft j)
        (sA := (D.open_ l).ι ≫ s) (sB := (F.open_ l).ι ≫ s)
        (sC := (systemLeft D l r).ι ≫ (systemUnion D l r).ι ≫ s)
        (sD := (systemLeft F l r).ι ≫ (systemUnion F l r).ι ≫ s)
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [← Category.assoc, systemLeftIso_fac, Category.assoc])
        (by rw [← Category.assoc, systemLeftIso_fac, Category.assoc])
        (systemSupportExcisionMap (l := l) (r := r) j s).overU
        (by simp only [systemMapLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id])
        (D.cover l) (F.cover l) (systemExcisionQuad D l r).CovU
        (systemExcisionQuad F l r).CovU j.index (j.cover_le l)
        id (fun _ ↦ le_rfl) id (fun _ ↦ le_rfl) j.index
        (systemSupportExcisionMap (l := l) (r := r) j s).hrU rfl)
    (by
      symm
      exact pullbackChainMap_square
        (f₁ := S.homOfLE (j.open_le r))
        (f₂ := (systemRightIso D l r).hom)
        (g₁ := (systemRightIso F l r).hom)
        (g₂ := systemMapRight j)
        (sA := (D.open_ r).ι ≫ s) (sB := (F.open_ r).ι ≫ s)
        (sC := (systemRight D l r).ι ≫ (systemUnion D l r).ι ≫ s)
        (sD := (systemRight F l r).ι ≫ (systemUnion F l r).ι ≫ s)
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [← Category.assoc, systemRightIso_fac, Category.assoc])
        (by rw [← Category.assoc, systemRightIso_fac, Category.assoc])
        (systemSupportExcisionMap (l := l) (r := r) j s).overV
        (by simp only [systemMapRight, Category.assoc, Iso.inv_hom_id, Category.comp_id])
        (D.cover r) (F.cover r) (systemExcisionQuad D l r).CovV
        (systemExcisionQuad F l r).CovV j.index (j.cover_le r)
        id (fun _ ↦ le_rfl) id (fun _ ↦ le_rfl) j.index
        (systemSupportExcisionMap (l := l) (r := r) j s).hrV rfl)
    (systemSupportOverlap_comm (l := l) (r := r) j s)

end SystemQuad

/-- The canonical `SupportExcisionCoverMap` for the frozen projection pair. -/
def concreteSupportExcisionMap :=
  systemSupportExcisionMap (l := (1, 0)) (r := (0, 1)) concreteSupportInclusion sAmbientXL

/-- The strict comparison from the concrete supported square to canonical excision. -/
def concreteSupportedSquareMap :
    concreteSupportedSquare.Map concreteSupportExcisionMap.chainMap.fiber :=
  systemSupportSquareMap (l := (1, 0)) (r := (0, 1)) concreteSupportInclusion sAmbientXL

section OpenColumns

open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterFiber
open QcrGysinBTGlobalOuterMVClose

private theorem deRhamMap_bijective {K : Type} [CommRing K] {R S : Type}
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (hφ : Function.Bijective φ) (p : ℕ) :
    Function.Bijective (deRhamMap φ p) := by
  let e := AlgEquiv.ofBijective φ hφ
  change Function.Bijective (deRhamMap e.toAlgHom p)
  constructor
  · intro x y he
    have hinv := congrArg (deRhamMap e.symm.toAlgHom p) he
    change ((deRhamMap e.symm.toAlgHom p).comp (deRhamMap e.toAlgHom p)) x =
      ((deRhamMap e.symm.toAlgHom p).comp (deRhamMap e.toAlgHom p)) y at hinv
    rw [← deRhamMap_comp, AlgEquiv.symm_comp, deRhamMap_id] at hinv
    exact hinv
  · intro y
    refine ⟨deRhamMap e.symm.toAlgHom p y, ?_⟩
    change ((deRhamMap e.toAlgHom p).comp (deRhamMap e.symm.toAlgHom p)) y = y
    rw [← deRhamMap_comp, AlgEquiv.comp_symm, deRhamMap_id]
    rfl

variable {K : Type} [CommRing K] {S : Scheme}
variable (s : S ⟶ Spec (CommRingCat.of K)) (N T : S.Opens) (hT : T ≤ N)

include hT

attribute [local semireducible] Sec Sec.commRing Sec.algebra in
/-- Restricting sections to an open subscheme containing their domain is invertible. -/
theorem openDeRhamPullback_bijective (a : ℕ) :
    Function.Bijective
      (deRhamMap (secPullback (f := N.ι) (sY := s) rfl (le_refl (N.ι ⁻¹ᵁ T))) a) :=
  deRhamMap_bijective _ (KunnethPullbackAux.bijective_appLE_of_eq N.ι
    (by rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr hT]) _) a

/-- The same statement with the displayed domain identified by an equality. -/
theorem openDeRhamPullback_bijective_of_eq {T' : N.toScheme.Opens}
    (he : T' = N.ι ⁻¹ᵁ T) (h : T' ≤ N.ι ⁻¹ᵁ T) (a : ℕ) :
    Function.Bijective (deRhamMap (secPullback (f := N.ι) (sY := s) rfl h) a) := by
  subst T'
  exact openDeRhamPullback_bijective s N T hT a

variable {m : ℕ} (V : Fin m → S.Opens)

/-- Restriction to an open subscheme preserves the entire augmented column. -/
theorem openAugColumn_isQuasiIso (a : ℕ) :
    ((augFixedPullback (f := N.ι) (sX := s) (sY := N.ι ≫ s) rfl V (fun i ↦ N.ι ⁻¹ᵁ V i)
      (fun _ ↦ le_rfl) (le_refl (N.ι ⁻¹ᵁ T))).colMap a).IsQuasiIso := by
  apply isQuasiIso_of_degreewise_bijective
  intro q
  cases q with
  | negSucc _ =>
    change Function.Bijective (0 : PUnit →ₗ[K] PUnit)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | ofNat q =>
    cases q with
    | zero => exact openDeRhamPullback_bijective s N T hT a
    | succ q =>
      let V' := fixedFamily (fun i ↦ N.ι ⁻¹ᵁ V i) (N.ι ⁻¹ᵁ T)
      have hV' (i : Fin m) : V' i ≤ N.ι ⁻¹ᵁ fixedFamily V T i := le_rfl
      change Function.Bijective (Pi.map fun β ↦
        deRhamMap (secPullback (f := N.ι) (sY := s) rfl
          (familyPullbackInter (fixedFamily V T) V' id hV' β)) a)
      apply Function.Bijective.piMap
      intro β
      exact openDeRhamPullback_bijective_of_eq s N
        (opensInter (fixedFamily V T) β) ((opensInter_le _ β 0).trans (inf_le_left.trans hT))
        (show opensInter (fixedFamily (fun i ↦ N.ι ⁻¹ᵁ V i) (N.ι ⁻¹ᵁ T)) β =
          N.ι ⁻¹ᵁ opensInter (fixedFamily V T) β from
            (congrArg (fun F : Fin m → N.toScheme.Opens ↦ opensInter F β)
              (funext fun i ↦ (Scheme.Hom.preimage_inf N.ι).symm)).trans
                (preimageInter N.ι (fixedFamily V T) β)) _ a

end OpenColumns

section ConcreteVertices

open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterPrism QcrGysinBTGlobalOuterMVClose

/-- The normal-vertex order agrees with the concrete projection-vertex order. -/
def concreteVertexOpen : QcrGysinBTGlobalOuterMVDone.Vertex → ambientXL.Opens
  | .union => N_X
  | .left => X₀
  | .right => X₁
  | .overlap => X₀₁

def concreteCoverVertex : QcrGysinBTGlobalOuterMVDone.Vertex → QcrGysinBTCurveCoverMV.Vertex
  | .union => .union
  | .left => .left
  | .right => .right
  | .overlap => .overlap

theorem concreteVertexOpen_eq (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    concreteVertexOpen v = vertexOpen (concreteCoverVertex v) := by
  cases v <;> rfl

/-- The actual finite affine cover of the open vertex. -/
def concreteVertexCover (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    FinAffineCover (concreteVertexOpen v).toScheme :=
  FinAffineCover.ofOpensFamily (restrictedFamily (concreteCoverVertex v))
    (fun _ ↦ by rw [concreteVertexOpen_eq]; exact inf_le_left)
    (restrictedFamily_isAffine (concreteCoverVertex v))
    ((restrictedFamily_covers (concreteCoverVertex v)).trans (concreteVertexOpen_eq v).symm)

/-- A fixed affine refinement of the complement inside the union neighbourhood. -/
def concreteComplementFamily := concreteComplementCoverSystem.chart (1, 1)

theorem concreteComplementFamily_covers : ⨆ i, concreteComplementFamily i = U_C ⊓ N_X :=
  concreteComplementCoverSystem.chart_cover (1, 1)

theorem concreteComplementFamily_isAffine (i : Fin (coverSize * CW.m)) :
    IsAffineOpen (concreteComplementFamily i) :=
  concreteComplementCoverSystem.chart_affine (1, 1) i

theorem concreteComplementFamily_le (i : Fin (coverSize * CW.m)) :
    concreteComplementFamily i ≤ U_C ⊓ N_X :=
  concreteComplementCoverSystem.chart_le (1, 1) i

/-- Realize the fixed complement family in the actual open vertex scheme. -/
def concreteVertexComplement (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (i : Fin (coverSize * CW.m)) : (concreteVertexOpen v).toScheme.Opens :=
  (concreteVertexOpen v).ι ⁻¹ᵁ concreteComplementFamily i

abbrev concreteVertexStructure (v : QcrGysinBTGlobalOuterMVDone.Vertex) :=
  (concreteVertexOpen v).ι ≫ sAmbientXL

abbrev concreteVertexSupportComplement (v : QcrGysinBTGlobalOuterMVDone.Vertex) :=
  (concreteVertexOpen v).ι ⁻¹ᵁ U_C

/-- The restricted curve immersion, over the actual open subscheme. -/
def concreteCurveImmersion (v : QcrGysinBTGlobalOuterMVDone.Vertex) :=
  iC.resLE (concreteVertexOpen v) (iC ⁻¹ᵁ concreteVertexOpen v) le_rfl

theorem concreteCurveImmersion_isPullback (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    IsPullback (concreteCurveImmersion v) (iC ⁻¹ᵁ concreteVertexOpen v).ι
      (concreteVertexOpen v).ι iC := by
  apply IsOpenImmersion.isPullback
  · exact (Scheme.Hom.resLE_comp_ι iC (le_refl _)).symm
  · rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]

instance concreteCurveImmersion_isClosedImmersion (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    IsClosedImmersion (concreteCurveImmersion v) :=
  MorphismProperty.of_isPullback (concreteCurveImmersion_isPullback v).flip
    (inferInstanceAs (IsClosedImmersion iC))

theorem concreteVertexComplement_le (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (i : Fin (coverSize * CW.m)) :
    concreteVertexComplement v i ≤ concreteVertexSupportComplement v :=
  (concreteVertexOpen v).ι.preimage_mono ((concreteComplementFamily_le i).trans inf_le_left)

theorem concreteVertexComplement_covers (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    ⨆ i, concreteVertexComplement v i = concreteVertexSupportComplement v := by
  change (⨆ i, (concreteVertexOpen v).ι ⁻¹ᵁ concreteComplementFamily i) = _
  rw [← Scheme.Hom.preimage_iSup, concreteComplementFamily_covers, Scheme.Hom.preimage_inf]
  apply le_antisymm inf_le_left
  intro x hx
  exact ⟨hx, vertexOpen_le (concreteCoverVertex v)
    ((concreteVertexOpen_eq v) ▸ x.property)⟩

attribute [local irreducible] concreteComplementFamily in
theorem concreteVertexComplement_isAffine (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (i : Fin (coverSize * CW.m)) : IsAffineOpen (concreteVertexComplement v i) := by
  change IsAffineOpen ((concreteVertexOpen v).ι ⁻¹ᵁ concreteComplementFamily i)
  have ha : IsAffineOpen (concreteVertexOpen v ⊓ concreteComplementFamily i) := by
    cases v with
    | union =>
      rw [concreteVertexOpen, inf_eq_right.mpr ((concreteComplementFamily_le i).trans inf_le_right)]
      exact concreteComplementFamily_isAffine i
    | left => exact (X_isAffine 0).inf (concreteComplementFamily_isAffine i)
    | right => exact (X_isAffine 1).inf (concreteComplementFamily_isAffine i)
    | overlap => exact X₀₁_isAffine.inf (concreteComplementFamily_isAffine i)
  have hb := ha.preimage_of_isOpenImmersion (concreteVertexOpen v).ι
    (by rw [Scheme.Opens.opensRange_ι]; exact inf_le_left)
  simpa only [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq] using hb

def concreteComplementIndex (i : Fin (coverSize * CW.m)) : Fin coverSize :=
  (finProdFinEquiv.symm i).1

theorem concreteVertexComplement_refines (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (i : Fin (coverSize * CW.m)) :
    concreteVertexComplement v i ≤ (concreteVertexCover v).open_ (concreteComplementIndex i) := by
  intro x hx
  change (concreteVertexOpen v).ι x ∈
    vertexOpen (concreteCoverVertex v) ⊓ affineFamily (concreteComplementIndex i)
  exact ⟨(concreteVertexOpen_eq v) ▸ x.property, hx.1.2⟩

theorem concreteSource_isAffine (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (i : Fin (concreteVertexCover v).m) :
    IsAffineOpen (concreteCurveImmersion v ⁻¹ᵁ (concreteVertexCover v).open_ i) :=
  ((concreteVertexCover v).isAffine i).preimage (concreteCurveImmersion v)

theorem concreteSource_covers (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    ⨆ i, concreteCurveImmersion v ⁻¹ᵁ (concreteVertexCover v).open_ i = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, (concreteVertexCover v).covers, Scheme.Hom.preimage_top]

def concreteSourceCover (v : QcrGysinBTGlobalOuterMVDone.Vertex) :=
  normalSourceCover (concreteSource_isAffine v) (concreteSource_covers v)

/-- Concentration after the fixed affine refinement of the inner complement family. -/
theorem concreteAmbientConcentrated (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    OuterConcentrated sAmbientXL concreteComplementFamily (restrictedFamily (concreteCoverVertex v)) := by
  intro b α a c hc
  let W := opensInter (restrictedFamily (concreteCoverVertex v)) α
  have hW : IsAffineOpen W := restrictedInter_isAffine (concreteCoverVertex v) α
  have hWN : W ≤ N_X :=
    (opensInter_le _ α 0).trans (inf_le_left.trans (vertexOpen_le (concreteCoverVertex v)))
  obtain h | ⟨t, ht, _, hcov, bas, _⟩ := restrictedInter_regular_data (concreteCoverVertex v) α
  · exact augFixedColumn_acyclic_of_affine sAmbientXL concreteComplementFamily a hW
      concreteComplementFamily_isAffine concreteComplementFamily_covers (le_inf h hWN) c
  · apply QcrGysinBTGlobalCurveGysinQuasiIso.augFixedColumn_concentrated_of_regular
      sAmbientXL concreteComplementFamily concreteComplementFamily_isAffine hW
      concreteComplementFamily_covers t _ (bas.reindex finSumFinEquiv) ht a c (by exact_mod_cast hc)
    exact (inf_assoc W U_C N_X).symm.trans
      ((inf_eq_left.mpr (inf_le_left.trans hWN)).trans ((inf_comm W U_C).trans hcov))

attribute [local implicit_reducible] concreteVertexCover FinAffineCover.ofOpensFamily

/-- Concentration in the actual vertex scheme, rather than its ambient presentation. -/
theorem concreteVertexConcentrated (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    OuterConcentrated (concreteVertexStructure v) (concreteVertexComplement v)
      (concreteVertexCover v).open_ := by
  intro b α a c hc
  change Subsingleton ((augFixedColumn (concreteVertexStructure v) (concreteVertexComplement v) a
    (opensInter (fun k ↦ (concreteVertexOpen v).ι ⁻¹ᵁ restrictedFamily (concreteCoverVertex v) k) α)).H c)
  rw [preimageInter]
  have hW : opensInter (restrictedFamily (concreteCoverVertex v)) α ≤ concreteVertexOpen v :=
    (opensInter_le _ α 0).trans (inf_le_left.trans (concreteVertexOpen_eq v).ge)
  have he := openAugColumn_isQuasiIso sAmbientXL (concreteVertexOpen v)
    (opensInter (restrictedFamily (concreteCoverVertex v)) α) hW concreteComplementFamily a
  have hC := concreteAmbientConcentrated v b α a c hc
  exact ⟨fun x y ↦ (he.equiv c).symm.injective (hC.elim _ _)⟩

/-- Normal coefficients on the actual curve and ambient open at one vertex. -/
abbrev ConcreteNormalData (v : QcrGysinBTGlobalOuterMVDone.Vertex) :=
  CoherentNormalData (concreteVertexStructure v) (concreteVertexComplement v)
    (concreteCurveImmersion v) ⟨concreteSourceCover v⟩ (concreteVertexCover v).open_

/-- The four normal vertices, with all geometric and concentration fields discharged. -/
def concreteMVVertex (D : ∀ v, ConcreteNormalData v)
    (v : QcrGysinBTGlobalOuterMVDone.Vertex) : NormalVertex GenericField where
  X := (concreteVertexOpen v).toScheme
  Z := (iC ⁻¹ᵁ concreteVertexOpen v).toScheme
  sepX := inferInstance
  sepZ := inferInstance
  s := concreteVertexStructure v
  i := concreteCurveImmersion v
  hZ := ⟨concreteSourceCover v⟩
  U := concreteVertexSupportComplement v
  m := coverSize * CW.m
  V := concreteVertexComplement v
  vle := concreteVertexComplement_le v
  vaff := concreteVertexComplement_isAffine v
  vcov := concreteVertexComplement_covers v
  P := concreteVertexCover v
  ρ := concreteComplementIndex
  hρ := concreteVertexComplement_refines v
  D := D v
  concentrated := concreteVertexConcentrated v
  zaff := concreteSource_isAffine v
  zcov := concreteSource_covers v
  hX := ⟨concreteVertexCover v⟩
  hU := ⟨complementCover _ _ (concreteVertexComplement_le v)
    (concreteVertexComplement_isAffine v) (concreteVertexComplement_covers v)⟩

/-- Package four independent normal coefficient records in vertex order. -/
def concreteNormalFamily (D_union : ConcreteNormalData .union)
    (D_left : ConcreteNormalData .left) (D_right : ConcreteNormalData .right)
    (D_overlap : ConcreteNormalData .overlap) : ∀ v, ConcreteNormalData v
  | .union => D_union
  | .left => D_left
  | .right => D_right
  | .overlap => D_overlap

end ConcreteVertices

section ConcreteRestrictions

open QcrGysinBTGlobalOuterRestrictSeal

variable {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
variable (h : concreteVertexOpen w ≤ concreteVertexOpen v)

abbrev concreteAmbientRestriction := ambientXL.homOfLE h
abbrev concreteCurveRestriction := QcrCurveIncidence.genericCurveScheme.homOfLE (iC.preimage_mono h)

theorem concreteCurveImmersion_fac (u : QcrGysinBTGlobalOuterMVDone.Vertex) :
    concreteCurveImmersion u ≫ (concreteVertexOpen u).ι =
      (iC ⁻¹ᵁ concreteVertexOpen u).ι ≫ iC :=
  Scheme.Hom.resLE_comp_ι iC le_rfl

theorem concreteRestriction_square :
    concreteCurveRestriction h ≫ concreteCurveImmersion v =
      concreteCurveImmersion w ≫ concreteAmbientRestriction h := by
  apply (cancel_mono (concreteVertexOpen v).ι).mp
  simp only [concreteCurveRestriction, concreteAmbientRestriction, Category.assoc,
    concreteCurveImmersion_fac, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι]

theorem concreteAmbientRestriction_over :
    concreteAmbientRestriction h ≫ concreteVertexStructure v = concreteVertexStructure w := by
  rw [concreteVertexStructure, ← Category.assoc, Scheme.homOfLE_ι]

theorem concreteCurveRestriction_over :
    concreteCurveRestriction h ≫ (concreteCurveImmersion v ≫ concreteVertexStructure v) =
      concreteCurveImmersion w ≫ concreteVertexStructure w := by
  rw [← Category.assoc, concreteRestriction_square, Category.assoc, concreteAmbientRestriction_over]

theorem concreteComplement_restrict (i : Fin (coverSize * CW.m)) :
    concreteVertexComplement w i ≤ concreteAmbientRestriction h ⁻¹ᵁ concreteVertexComplement v i := by
  change (concreteVertexOpen w).ι ⁻¹ᵁ concreteComplementFamily i ≤
    concreteAmbientRestriction h ⁻¹ᵁ ((concreteVertexOpen v).ι ⁻¹ᵁ concreteComplementFamily i)
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]

/-- Strict restriction of the local normal row slots along a geometric open inclusion. -/
def concreteNormalCompatible (D : ∀ u, ConcreteNormalData u) : Prop :=
  NormalPullbackCompatible (concreteAmbientRestriction_over h)
    (concreteVertexComplement v) (concreteVertexComplement w) (concreteComplement_restrict h)
    (concreteVertexCover v) (concreteVertexCover w) (concreteRestriction_square h)
    (concreteCurveRestriction_over h) (D v) (D w)

/-- Exactly the four coefficient compatibility assumptions on the projection diamond. -/
structure ConcreteNormalCompatibility (D : ∀ u, ConcreteNormalData u) : Prop where
  left : concreteNormalCompatible (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) D
  right : concreteNormalCompatible (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) D
  overlap_left : concreteNormalCompatible
    (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) D
  overlap_right : concreteNormalCompatible
    (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) D

/-- Identity-index refinement of the actual affine covers along every open inclusion. -/
theorem concreteCover_restrict (i : Fin coverSize) :
    (concreteVertexCover w).open_ i ≤ concreteAmbientRestriction h ⁻¹ᵁ
      (concreteVertexCover v).open_ i := by
  change (concreteVertexOpen w).ι ⁻¹ᵁ restrictedFamily (concreteCoverVertex w) i ≤
    concreteAmbientRestriction h ⁻¹ᵁ
      ((concreteVertexOpen v).ι ⁻¹ᵁ restrictedFamily (concreteCoverVertex v) i)
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  exact (concreteVertexOpen w).ι.preimage_mono
    (restrictedFamily_refinement
      (((concreteVertexOpen_eq w).ge.trans h).trans (concreteVertexOpen_eq v).le) i)

open QcrGysinBTGlobalOuterMVClose QcrGysinBTGlobalOuterGysin

/-- The actual source cochain restriction, with the fixed index map `id`. -/
def concreteSourceRestriction (D : ∀ u, ConcreteNormalData u) :
    KChainMap (concreteMVVertex D v).source (concreteMVVertex D w).source :=
  (sourceFamilyPullback (concreteVertexCover v) (concreteVertexCover w) id
    (concreteCover_restrict h) (concreteRestriction_square h) (concreteCurveRestriction_over h)).totMap

/-- Restriction of the retained supported row along the same open inclusion. -/
def concreteRowRestriction (D : ∀ u, ConcreteNormalData u) :
    KChainMap (concreteMVVertex D v).row (concreteMVVertex D w).row :=
  outerRowPullback (concreteAmbientRestriction_over h)
    (concreteVertexComplement v) (concreteVertexComplement w) (concreteComplement_restrict h)
    (concreteVertexCover v) (concreteVertexCover w) id (concreteCover_restrict h)

/-- Each of the four coefficient hypotheses gives strict normal-chain naturality. -/
theorem concreteNormalRestriction (D : ∀ u, ConcreteNormalData u)
    (hN : concreteNormalCompatible h D) :
    (outerNormalChainMap (D w)).comp (concreteSourceRestriction h D) =
      (shiftChainMap (concreteRowRestriction h D) 6).comp (outerNormalChainMap (D v)) :=
  (outerNormalChainMap_pullback (concreteAmbientRestriction_over h)
    (concreteVertexComplement v) (concreteVertexComplement w) (concreteComplement_restrict h)
    (concreteVertexCover v) (concreteVertexCover w) id (concreteCover_restrict h)
    (concreteRestriction_square h) (concreteCurveRestriction_over h) (D v) (D w) hN).symm

end ConcreteRestrictions

section CanonicalSupportComparison

variable {K : Type} [CommRing K] {S : Scheme} {L : Type} [DistribLattice L]
variable {D F : AffineOpenCoverSystem S L} (j : D.Inclusion F)
variable (l r : L) (s : S ⟶ Spec (CommRingCat.of K))

/-- The global component of the strict excision comparison is the identity. -/
theorem systemSupportSquareMap_a :
    (systemSupportSquareMap (l := l) (r := r) j s).a = KChainMap.id _ := by
  apply KChainMap.ext
  intro n
  exact LinearMap.ext fun x ↦ Prod.ext rfl rfl

/-- The overlap component is the canonical invertible change to nested-open covers. -/
theorem systemSupportSquareMap_d_isQuasiIso :
    (systemSupportSquareMap (l := l) (r := r) j s).d.IsQuasiIso := by
  exact KComplex.fibMap_isQuasiIso (systemQuadMap D l r s).d (systemQuadMap F l r s).d
    (systemSupportOverlap_comm (l := l) (r := r) j s)
    (regularImmersionCoverPullbackIso_isQuasiIso
      (sA := (systemLeft D l r ⊓ systemRight D l r).ι ≫ (systemUnion D l r).ι ≫ s)
      (sB := (D.open_ (l ⊓ r)).ι ≫ s) (systemOverlapIso D l r)
      (by rw [← Category.assoc, systemOverlapIso_fac, Category.assoc]) (D.cover (l ⊓ r)))
    (regularImmersionCoverPullbackIso_isQuasiIso
      (sA := (systemLeft F l r ⊓ systemRight F l r).ι ≫ (systemUnion F l r).ι ≫ s)
      (sB := (F.open_ (l ⊓ r)).ι ≫ s) (systemOverlapIso F l r)
      (by rw [← Category.assoc, systemOverlapIso_fac, Category.assoc]) (F.cover (l ⊓ r)))

end CanonicalSupportComparison

/-- The comparison preserves the positive supported Mayer–Vietoris boundary. -/
theorem concreteSupportedSquare_mv (n : ℤ) (x : concreteSupportedSquare.D.H n) :
    concreteSupportExcisionMap.globalEquiv (n + 1)
        (concreteSupportedSquareMap.a.mapH (n + 1)
          (QcrGysinBTGlobalEnlargeDet.mayerVietorisConnecting
            concreteSupportedSquare concreteSupportedSquare_excision n x)) =
      QcrGysinBTGlobalEnlargeDet.supportedMayerVietorisConnecting concreteSupportExcisionMap
        (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
        (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1)) n
        (concreteSupportExcisionMap.overlapEquiv n (concreteSupportedSquareMap.d.mapH n x)) :=
  complementFamilyFiber_mv concreteSupportExcisionMap
    (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
    (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1))
    concreteSupportedSquareMap concreteSupportedSquare_excision n x

end QcrGysinBTGlobalOuterMVConcrete

/-! ## Part 6: Concrete outer Mayer–Vietoris squares and compatibility laws -/

namespace QcrGysinBTGlobalOuterMVFinal

open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrTraceFormInstance
open QcrGysinBTCoherentDescent QcrGysinBTCurveCoverMV
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterGysin QcrGysinBTGlobalOuterPrism
open QcrGysinBTGlobalOuterMVClose QcrGysinBTGlobalOuterMVSeal
open QcrGysinBTGlobalOuterRestrictSeal QcrGysinBTGlobalOuterMVDone
open QcrGysinBTGlobalOuterMVConcrete QcrGysinBTGlobalEnlargeDet

attribute [local irreducible] Sec Sec.commRing Sec.algebra KChainMap.mapH
attribute [local irreducible] KBicomplex.tot
attribute [local irreducible] H_dR H_dR_support
attribute [local implicit_reducible] concreteVertexCover FinAffineCover.ofOpensFamily
attribute [local implicit_reducible] concreteMVVertex concreteSourceRestriction
attribute [local implicit_reducible] concreteVertexOpen concreteCoverVertex concreteCurveImmersion
attribute [local implicit_reducible] concreteSourceCover concreteCoverSystem
attribute [local implicit_reducible] shiftSixSquare

private theorem sourceRestriction_eq {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
    (h : concreteVertexOpen w ≤ concreteVertexOpen v) (D : ∀ u, ConcreteNormalData u) :
    concreteSourceRestriction h D =
      pullbackChainMap (concreteCurveRestriction_over h)
        (concreteSourceCover w) (concreteSourceCover v) id
        (fun i ↦ sourceOpenPullback (concreteRestriction_square h) (concreteCover_restrict h i)) :=
  sourceFamilyPullback_eq_pullbackChainMap _ _ _ _ _ _
    (concreteSource_isAffine v) (concreteSource_covers v)
    (concreteSource_isAffine w) (concreteSource_covers w)

/-- The strict source square uses the actual restrictions of the curve. -/
def concreteSourceSquare (D : ∀ u, ConcreteNormalData u) :
    SquareOn (fun v ↦ (concreteMVVertex D v).source) where
  f := concreteSourceRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) D
  k := concreteSourceRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) D
  g := concreteSourceRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) D
  h := concreteSourceRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) D
  comm := by
    simp only [sourceRestriction_eq]
    exact (pullbackChainMap_square
      (concreteCurveRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteCurveRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteCurveRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
      (concreteCurveRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (by simp only [concreteCurveRestriction, Scheme.homOfLE_homOfLE])
      (concreteSourceCover .union) (concreteSourceCover .left)
      (concreteSourceCover .right) (concreteSourceCover .overlap)
      id _ id _ id _ id _ rfl).symm

section GeometricDiamond

variable {K : Type} [CommRing K] {A B C E : Scheme}
variable {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
variable {sC : C ⟶ Spec (CommRingCat.of K)} {sE : E ⟶ Spec (CommRingCat.of K)}
variable {f : B ⟶ A} {g : C ⟶ A} {h : E ⟶ B} {k : E ⟶ C}
variable (hf : f ≫ sA = sB) (hg : g ≫ sA = sC)
variable (hh : h ≫ sB = sE) (hk : k ≫ sC = sE) (hsq : h ≫ f = k ≫ g)

private theorem appLE_congr {X Y : Scheme} {a b : X ⟶ Y} (hab : a = b)
    (U : Y.Opens) (V : X.Opens) (ha : V ≤ a ⁻¹ᵁ U) (hb : V ≤ b ⁻¹ᵁ U)
    (x : Γ(Y, U)) : (a.appLE U V ha).hom x = (b.appLE U V hb).hom x := by
  subst b
  rfl

include hsq in
attribute [local semireducible] Sec Sec.commRing Sec.algebra in
private theorem formsPullback_square {UA : A.Opens} {UB : B.Opens}
    {UC : C.Opens} {UE : E.Opens}
    (hfU : UB ≤ f ⁻¹ᵁ UA) (hgU : UC ≤ g ⁻¹ᵁ UA)
    (hhU : UE ≤ h ⁻¹ᵁ UB) (hkU : UE ≤ k ⁻¹ᵁ UC)
    (p : ℕ) (x : deRhamSec sA UA p) :
    deRhamMap (secPullback hh hhU) p (deRhamMap (secPullback hf hfU) p x) =
      deRhamMap (secPullback hk hkU) p (deRhamMap (secPullback hg hgU) p x) := by
  rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
  apply congrArg (fun φ ↦ deRhamMap φ p x)
  apply AlgHom.ext
  intro a
  change (f.appLE _ _ _ ≫ h.appLE _ _ _).hom a =
    (g.appLE _ _ _ ≫ k.appLE _ _ _).hom a
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr hsq _ _ _ _ a

variable {m : ℕ} (VA : Fin m → A.Opens) (VB : Fin m → B.Opens)
variable (VC : Fin m → C.Opens) (VE : Fin m → E.Opens)
variable (hfV : ∀ i, VB i ≤ f ⁻¹ᵁ VA i) (hgV : ∀ i, VC i ≤ g ⁻¹ᵁ VA i)
variable (hhV : ∀ i, VE i ≤ h ⁻¹ᵁ VB i) (hkV : ∀ i, VE i ≤ k ⁻¹ᵁ VC i)

include hsq in
private theorem augmentedPullback_square {UA : A.Opens} {UB : B.Opens}
    {UC : C.Opens} {UE : E.Opens}
    (hfU : UB ≤ f ⁻¹ᵁ UA) (hgU : UC ≤ g ⁻¹ᵁ UA)
    (hhU : UE ≤ h ⁻¹ᵁ UB) (hkU : UE ≤ k ⁻¹ᵁ UC)
    (p q : ℕ) (x : (augFixedBicomplex sA VA UA).obj p q) :
    (augFixedPullback hh VB VE hhV hhU).map p q
        ((augFixedPullback hf VA VB hfV hfU).map p q x) =
      (augFixedPullback hk VC VE hkV hkU).map p q
        ((augFixedPullback hg VA VC hgV hgU).map p q x) := by
  cases q with
  | zero => exact formsPullback_square hf hg hh hk hsq hfU hgU hhU hkU p x
  | succ q =>
    exact funext fun β ↦ formsPullback_square hf hg hh hk hsq _ _ _ _ p (x β)

private theorem columnSquareH {BA BB BC BE : KBicomplex K}
    (a : KBicomplexHom BA BB) (b : KBicomplexHom BA BC)
    (c : KBicomplexHom BB BE) (d : KBicomplexHom BC BE)
    (hc : ∀ p q x, c.map p q (a.map p q x) = d.map p q (b.map p q x))
    (p : ℕ) (n : ℤ) (x : (KBicomplexHom.colComplex BA p).H n) :
    (c.colMap p).mapH n ((a.colMap p).mapH n x) =
      (d.colMap p).mapH n ((b.colMap p).mapH n x) := by
  have he : (c.colMap p).comp (a.colMap p) = (d.colMap p).comp (b.colMap p) :=
    KChainMap.ext fun z ↦ match z with
      | .negSucc _ => rfl
      | .ofNat q => LinearMap.ext fun y ↦ hc p q y
  exact (LinearMap.congr_fun (KChainMap.mapH_comp _ _ n) x).symm.trans
    ((congrArg (fun e ↦ e.mapH n x) he).trans
      (LinearMap.congr_fun (KChainMap.mapH_comp _ _ n) x))

include hsq in
private theorem retainedPullback_square {UA : A.Opens} {UB : B.Opens}
    {UC : C.Opens} {UE : E.Opens}
    (hfU : UB ≤ f ⁻¹ᵁ UA) (hgU : UC ≤ g ⁻¹ᵁ UA)
    (hhU : UE ≤ h ⁻¹ᵁ UB) (hkU : UE ≤ k ⁻¹ᵁ UC)
    (p q : ℕ) (x : (cohomologyRow (augFixedBicomplex sA VA UA) 3).obj p q) :
    (cohomologyRowMap (augFixedPullback hh VB VE hhV hhU) 3).map p q
        ((cohomologyRowMap (augFixedPullback hf VA VB hfV hfU) 3).map p q x) =
      (cohomologyRowMap (augFixedPullback hk VC VE hkV hkU) 3).map p q
        ((cohomologyRowMap (augFixedPullback hg VA VC hgV hgU) 3).map p q x) :=
  funext fun e ↦ columnSquareH _ _ _ _
    (augmentedPullback_square hf hg hh hk hsq VA VB VC VE hfV hgV hhV hkV hfU hgU hhU hkU)
    p 3 (x e)

variable {t : ℕ} (WA : Fin t → A.Opens) (WB : Fin t → B.Opens)
variable (WC : Fin t → C.Opens) (WE : Fin t → E.Opens)
variable (hfW : ∀ i, WB i ≤ f ⁻¹ᵁ WA i) (hgW : ∀ i, WC i ≤ g ⁻¹ᵁ WA i)
variable (hhW : ∀ i, WE i ≤ h ⁻¹ᵁ WB i) (hkW : ∀ i, WE i ≤ k ⁻¹ᵁ WC i)

include hsq in
attribute [local semireducible] KBicomplex.tot in
private theorem augmentedOuter_square :
    (((augSectionsPullback hh VB VE hhV).total).outer WB WE id hhW).totMap.comp
      (((augSectionsPullback hf VA VB hfV).total).outer WA WB id hfW).totMap =
    (((augSectionsPullback hk VC VE hkV).total).outer WC WE id hkW).totMap.comp
      (((augSectionsPullback hg VA VC hgV).total).outer WA WC id hgW).totMap := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat _ =>
    exact LinearMap.ext fun x ↦ funext fun r ↦ funext fun b ↦ funext fun e ↦
      funext fun α ↦ funext fun p ↦ funext fun q ↦ funext fun c ↦
        augmentedPullback_square hf hg hh hk hsq VA VB VC VE hfV hgV hhV hkV
          _ _ _ _ p q (x r b e α p q c)

include hsq in
attribute [local semireducible] KBicomplex.tot in
private theorem truncOuter_square :
    ((((augSectionsPullback hh VB VE hhV).trunc 3).total).outer WB WE id hhW).totMap.comp
      ((((augSectionsPullback hf VA VB hfV).trunc 3).total).outer WA WB id hfW).totMap =
    ((((augSectionsPullback hk VC VE hkV).trunc 3).total).outer WC WE id hkW).totMap.comp
      ((((augSectionsPullback hg VA VC hgV).trunc 3).total).outer WA WC id hgW).totMap := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat _ =>
    exact LinearMap.ext fun x ↦ funext fun r ↦ funext fun b ↦ funext fun e ↦
      funext fun α ↦ funext fun p ↦ funext fun q ↦ funext fun c ↦
        Subtype.ext (augmentedPullback_square hf hg hh hk hsq VA VB VC VE hfV hgV hhV hkV
          _ _ _ _ p q (x r b e α p q c).val)

include hsq in
attribute [local semireducible] KBicomplex.tot in
private theorem rowOuter_square :
    ((((augSectionsPullback hh VB VE hhV).row 3).total).outer WB WE id hhW).totMap.comp
      ((((augSectionsPullback hf VA VB hfV).row 3).total).outer WA WB id hfW).totMap =
    ((((augSectionsPullback hk VC VE hkV).row 3).total).outer WC WE id hkW).totMap.comp
      ((((augSectionsPullback hg VA VC hgV).row 3).total).outer WA WC id hgW).totMap := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat _ =>
    exact LinearMap.ext fun x ↦ funext fun r ↦ funext fun b ↦ funext fun e ↦
      funext fun α ↦ funext fun p ↦ funext fun q ↦ funext fun c ↦
        retainedPullback_square hf hg hh hk hsq VA VB VC VE hfV hgV hhV hkV
          _ _ _ _ p q (x r b e α p q c)

include hsq in
attribute [local semireducible] KBicomplex.tot in
private theorem tailOuter_square :
    (((tailSectionsPullback hh VB VE hhV).total).outer WB WE id hhW).totMap.comp
      (((tailSectionsPullback hf VA VB hfV).total).outer WA WB id hfW).totMap =
    (((tailSectionsPullback hk VC VE hkV).total).outer WC WE id hkW).totMap.comp
      (((tailSectionsPullback hg VA VC hgV).total).outer WA WC id hgW).totMap := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat _ =>
    exact LinearMap.ext fun x ↦ funext fun r ↦ funext fun b ↦ funext fun e ↦
      funext fun α ↦ funext fun p ↦ funext fun q ↦ funext fun c ↦
        funext fun β ↦ formsPullback_square hf hg hh hk hsq _ _ _ _ p (x r b e α p q c β)

include hsq in
attribute [local semireducible] KBicomplex.tot in
private theorem ambientOuter_square :
    ((ambientSectionsPullback hh).outer WB WE id hhW).totMap.comp
      ((ambientSectionsPullback hf).outer WA WB id hfW).totMap =
    ((ambientSectionsPullback hk).outer WC WE id hkW).totMap.comp
      ((ambientSectionsPullback hg).outer WA WC id hgW).totMap := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat _ =>
    exact LinearMap.ext fun x ↦ funext fun p ↦ funext fun q ↦ funext fun e ↦
      funext fun α ↦ formsPullback_square hf hg hh hk hsq _ _ _ _ p (x p q e α)

include hsq in
attribute [local semireducible] KBicomplex.tot in
private theorem complementOuter_square :
    (familyPullback hh VB VE id hhV).totMap.comp (familyPullback hf VA VB id hfV).totMap =
      (familyPullback hk VC VE id hkV).totMap.comp (familyPullback hg VA VC id hgV).totMap := by
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat _ =>
    exact LinearMap.ext fun x ↦ funext fun p ↦ funext fun q ↦ funext fun e ↦
      funext fun β ↦ formsPullback_square hf hg hh hk hsq _ _ _ _ p (x p q e β)

end GeometricDiamond

section OuterRestrictions

variable {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
variable (h : concreteVertexOpen w ≤ concreteVertexOpen v) (D : ∀ u, ConcreteNormalData u)

private def augmentedRestriction :
    KChainMap (concreteMVVertex D v).augmented (concreteMVVertex D w).augmented :=
  outerAugPullback (concreteAmbientRestriction_over h)
    (concreteVertexComplement v) (concreteVertexComplement w) (concreteComplement_restrict h)
    (concreteVertexCover v) (concreteVertexCover w) id (concreteCover_restrict h)

private def truncRestriction :
    KChainMap (concreteMVVertex D v).trunc (concreteMVVertex D w).trunc :=
  outerTruncPullback (concreteAmbientRestriction_over h)
    (concreteVertexComplement v) (concreteVertexComplement w) (concreteComplement_restrict h)
    (concreteVertexCover v) (concreteVertexCover w) id (concreteCover_restrict h)

private def ambientRestriction :
    KChainMap (concreteMVVertex D v).ambient (concreteMVVertex D w).ambient :=
  ambientOuterPullback (concreteAmbientRestriction_over h)
    (concreteVertexCover v) (concreteVertexCover w) id (concreteCover_restrict h)

private def tailRestriction :
    KChainMap (concreteMVVertex D v).tail (concreteMVVertex D w).tail :=
  tailOuterPullback (concreteAmbientRestriction_over h)
    (concreteVertexComplement v) (concreteVertexComplement w) (concreteComplement_restrict h)
    (concreteVertexCover v) (concreteVertexCover w) id (concreteCover_restrict h)

private def complementRestriction :
    KChainMap (concreteMVVertex D v).complement (concreteMVVertex D w).complement :=
  (familyPullback (concreteAmbientRestriction_over h)
    (concreteVertexComplement v) (concreteVertexComplement w) id (concreteComplement_restrict h)).totMap

end OuterRestrictions

attribute [local semireducible] KBicomplex.tot in
private theorem augmentedRestriction_comm (D : ∀ u, ConcreteNormalData u) :
    (augmentedRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) D).comp
        (augmentedRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) D) =
      (augmentedRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) D).comp
        (augmentedRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) D) :=
  augmentedOuter_square
    (concreteAmbientRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteAmbientRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (by simp only [concreteAmbientRestriction, Scheme.homOfLE_homOfLE])
    (concreteVertexComplement .union) (concreteVertexComplement .right) (concreteVertexComplement .left) (concreteVertexComplement .overlap)
    (concreteComplement_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteComplement_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexCover .union).open_ (concreteVertexCover .right).open_ (concreteVertexCover .left).open_ (concreteVertexCover .overlap).open_
    (concreteCover_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteCover_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))

/-- The augmented square is the geometric pullback square of the fixed families. -/
def concreteAugmentedSquare (D : ∀ u, ConcreteNormalData u) :
    SquareOn (fun v ↦ (concreteMVVertex D v).augmented) where
  f := augmentedRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) D
  k := augmentedRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) D
  g := augmentedRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) D
  h := augmentedRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) D
  comm := augmentedRestriction_comm D

attribute [local semireducible] KBicomplex.tot in
/-- The retained row restricts along the same four actual open immersions. -/
def concreteRowSquare (D : ∀ u, ConcreteNormalData u) :
    SquareOn (fun v ↦ (concreteMVVertex D v).row) where
  f := concreteRowRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) D
  k := concreteRowRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) D
  g := concreteRowRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) D
  h := concreteRowRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) D
  comm :=
    rowOuter_square
      (concreteAmbientRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteAmbientRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
      (by simp only [concreteAmbientRestriction, Scheme.homOfLE_homOfLE])
      (concreteVertexComplement .union) (concreteVertexComplement .right) (concreteVertexComplement .left) (concreteVertexComplement .overlap)
      (concreteComplement_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteComplement_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
      (concreteVertexCover .union).open_ (concreteVertexCover .right).open_ (concreteVertexCover .left).open_ (concreteVertexCover .overlap).open_
      (concreteCover_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteCover_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))

attribute [local semireducible] KBicomplex.tot in
/-- The trunc square retains the fixed cover indices. -/
def concreteTruncSquare (D : ∀ u, ConcreteNormalData u) :
    SquareOn (fun v ↦ (concreteMVVertex D v).trunc) where
  f := truncRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) D
  k := truncRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) D
  g := truncRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) D
  h := truncRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) D
  comm :=
    truncOuter_square
      (concreteAmbientRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteAmbientRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
      (by simp only [concreteAmbientRestriction, Scheme.homOfLE_homOfLE])
      (concreteVertexComplement .union) (concreteVertexComplement .right) (concreteVertexComplement .left) (concreteVertexComplement .overlap)
      (concreteComplement_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteComplement_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
      (concreteVertexCover .union).open_ (concreteVertexCover .right).open_ (concreteVertexCover .left).open_ (concreteVertexCover .overlap).open_
      (concreteCover_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteCover_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))

attribute [local semireducible] KBicomplex.tot in
/-- The ambient square retains the fixed cover indices. -/
def concreteAmbientSquare (D : ∀ u, ConcreteNormalData u) :
    SquareOn (fun v ↦ (concreteMVVertex D v).ambient) where
  f := ambientRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) D
  k := ambientRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) D
  g := ambientRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) D
  h := ambientRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) D
  comm :=
    ambientOuter_square
      (concreteAmbientRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteAmbientRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
      (by simp only [concreteAmbientRestriction, Scheme.homOfLE_homOfLE])
      (concreteVertexCover .union).open_ (concreteVertexCover .right).open_ (concreteVertexCover .left).open_ (concreteVertexCover .overlap).open_
      (concreteCover_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteCover_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))

attribute [local semireducible] KBicomplex.tot in
/-- The complement square retains the fixed cover indices. -/
def concreteComplementSquare (D : ∀ u, ConcreteNormalData u) :
    SquareOn (fun v ↦ (concreteMVVertex D v).complement) where
  f := complementRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) D
  k := complementRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) D
  g := complementRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) D
  h := complementRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) D
  comm :=
    complementOuter_square
      (concreteAmbientRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteAmbientRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
      (by simp only [concreteAmbientRestriction, Scheme.homOfLE_homOfLE])
      (concreteVertexComplement .union) (concreteVertexComplement .right) (concreteVertexComplement .left) (concreteVertexComplement .overlap)
      (concreteComplement_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteComplement_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))

attribute [local semireducible] KBicomplex.tot in
/-- The tail square retains the fixed cover indices. -/
def concreteTailSquare (D : ∀ u, ConcreteNormalData u) :
    SquareOn (fun v ↦ (concreteMVVertex D v).tail) where
  f := tailRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) D
  k := tailRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) D
  g := tailRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) D
  h := tailRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) D
  comm :=
    tailOuter_square
      (concreteAmbientRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteAmbientRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
      (by simp only [concreteAmbientRestriction, Scheme.homOfLE_homOfLE])
      (concreteVertexComplement .union) (concreteVertexComplement .right) (concreteVertexComplement .left) (concreteVertexComplement .overlap)
      (concreteComplement_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteComplement_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
      (concreteVertexCover .union).open_ (concreteVertexCover .right).open_ (concreteVertexCover .left).open_ (concreteVertexCover .overlap).open_
      (concreteCover_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
      (concreteCover_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
      (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
      (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))

attribute [local implicit_reducible] SquareOn.square SquareMapLaws.map

private theorem concreteInclusionLaws (D : ∀ u, ConcreteNormalData u) :
    SquareMapLaws (concreteTruncSquare D).square (concreteAugmentedSquare D).square
      (smartIncl (concreteVertexStructure .union) (concreteVertexComplement .union) (concreteVertexCover .union).open_)
      (smartIncl (concreteVertexStructure .left) (concreteVertexComplement .left) (concreteVertexCover .left).open_)
      (smartIncl (concreteVertexStructure .right) (concreteVertexComplement .right) (concreteVertexCover .right).open_)
      (smartIncl (concreteVertexStructure .overlap) (concreteVertexComplement .overlap) (concreteVertexCover .overlap).open_) where
  f := (QcrGysinBTGlobalOuterMVClose.smartIncl_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteVertexComplement .union) (concreteVertexComplement .left) (concreteComplement_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteVertexCover .union) (concreteVertexCover .left) id (concreteCover_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))).symm
  k := (QcrGysinBTGlobalOuterMVClose.smartIncl_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteVertexComplement .right) (concreteVertexComplement .overlap) (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteVertexCover .right) (concreteVertexCover .overlap) id (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))).symm
  g := (QcrGysinBTGlobalOuterMVClose.smartIncl_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteVertexComplement .union) (concreteVertexComplement .right) (concreteComplement_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteVertexCover .union) (concreteVertexCover .right) id (concreteCover_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))).symm
  h := (QcrGysinBTGlobalOuterMVClose.smartIncl_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexComplement .left) (concreteVertexComplement .overlap) (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexCover .left) (concreteVertexCover .overlap) id (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))).symm

private theorem concreteProjectionLaws (D : ∀ u, ConcreteNormalData u) :
    SquareMapLaws (concreteTruncSquare D).square (concreteRowSquare D).square
      (smartProj (concreteVertexStructure .union) (concreteVertexComplement .union) (concreteVertexCover .union).open_)
      (smartProj (concreteVertexStructure .left) (concreteVertexComplement .left) (concreteVertexCover .left).open_)
      (smartProj (concreteVertexStructure .right) (concreteVertexComplement .right) (concreteVertexCover .right).open_)
      (smartProj (concreteVertexStructure .overlap) (concreteVertexComplement .overlap) (concreteVertexCover .overlap).open_) where
  f := (QcrGysinBTGlobalOuterMVClose.smartProj_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteVertexComplement .union) (concreteVertexComplement .left) (concreteComplement_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteVertexCover .union) (concreteVertexCover .left) id (concreteCover_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))).symm
  k := (QcrGysinBTGlobalOuterMVClose.smartProj_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteVertexComplement .right) (concreteVertexComplement .overlap) (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteVertexCover .right) (concreteVertexCover .overlap) id (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))).symm
  g := (QcrGysinBTGlobalOuterMVClose.smartProj_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteVertexComplement .union) (concreteVertexComplement .right) (concreteComplement_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteVertexCover .union) (concreteVertexCover .right) id (concreteCover_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))).symm
  h := (QcrGysinBTGlobalOuterMVClose.smartProj_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexComplement .left) (concreteVertexComplement .overlap) (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexCover .left) (concreteVertexCover .overlap) id (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))).symm

private theorem concreteRestrictionLaws (D : ∀ u, ConcreteNormalData u) :
    SquareMapLaws (concreteAmbientSquare D).square (concreteComplementSquare D).square
      (ambientToComplement (concreteVertexStructure .union) (concreteVertexComplement .union)
        (concreteVertexCover .union) concreteComplementIndex (concreteVertexComplement_refines .union))
      (ambientToComplement (concreteVertexStructure .left) (concreteVertexComplement .left)
        (concreteVertexCover .left) concreteComplementIndex (concreteVertexComplement_refines .left))
      (ambientToComplement (concreteVertexStructure .right) (concreteVertexComplement .right)
        (concreteVertexCover .right) concreteComplementIndex (concreteVertexComplement_refines .right))
      (ambientToComplement (concreteVertexStructure .overlap) (concreteVertexComplement .overlap)
        (concreteVertexCover .overlap) concreteComplementIndex (concreteVertexComplement_refines .overlap)) where
  f := QcrGysinBTGlobalOuterMVSeal.ambientToComplement_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteVertexComplement .union) (concreteVertexComplement .left) (concreteComplement_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteVertexCover .union) (concreteVertexCover .left) id (concreteCover_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    concreteComplementIndex (concreteVertexComplement_refines .union)
    concreteComplementIndex (concreteVertexComplement_refines .left) rfl
  k := QcrGysinBTGlobalOuterMVSeal.ambientToComplement_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteVertexComplement .right) (concreteVertexComplement .overlap) (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteVertexCover .right) (concreteVertexCover .overlap) id (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    concreteComplementIndex (concreteVertexComplement_refines .right)
    concreteComplementIndex (concreteVertexComplement_refines .overlap) rfl
  g := QcrGysinBTGlobalOuterMVSeal.ambientToComplement_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteVertexComplement .union) (concreteVertexComplement .right) (concreteComplement_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteVertexCover .union) (concreteVertexCover .right) id (concreteCover_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    concreteComplementIndex (concreteVertexComplement_refines .union)
    concreteComplementIndex (concreteVertexComplement_refines .right) rfl
  h := QcrGysinBTGlobalOuterMVSeal.ambientToComplement_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexComplement .left) (concreteVertexComplement .overlap) (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexCover .left) (concreteVertexCover .overlap) id (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    concreteComplementIndex (concreteVertexComplement_refines .left)
    concreteComplementIndex (concreteVertexComplement_refines .overlap) rfl

private theorem concreteVerticalLaws (D : ∀ u, ConcreteNormalData u) :
    SquareMapLaws (concreteComplementSquare D).square (concreteTailSquare D).square
      (verticalAugmentation (concreteVertexStructure .union) (concreteVertexComplement .union) (concreteVertexCover .union).open_)
      (verticalAugmentation (concreteVertexStructure .left) (concreteVertexComplement .left) (concreteVertexCover .left).open_)
      (verticalAugmentation (concreteVertexStructure .right) (concreteVertexComplement .right) (concreteVertexCover .right).open_)
      (verticalAugmentation (concreteVertexStructure .overlap) (concreteVertexComplement .overlap) (concreteVertexCover .overlap).open_) where
  f := QcrGysinBTGlobalOuterRestrictSeal.verticalAugmentation_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteVertexComplement .union) (concreteVertexComplement .left) (concreteComplement_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteVertexCover .union) (concreteVertexCover .left) id (concreteCover_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
  k := QcrGysinBTGlobalOuterRestrictSeal.verticalAugmentation_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteVertexComplement .right) (concreteVertexComplement .overlap) (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteVertexCover .right) (concreteVertexCover .overlap) id (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
  g := QcrGysinBTGlobalOuterRestrictSeal.verticalAugmentation_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteVertexComplement .union) (concreteVertexComplement .right) (concreteComplement_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteVertexCover .union) (concreteVertexCover .right) id (concreteCover_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
  h := QcrGysinBTGlobalOuterRestrictSeal.verticalAugmentation_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexComplement .left) (concreteVertexComplement .overlap) (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexCover .left) (concreteVertexCover .overlap) id (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))

private theorem concreteAugmentationLaws (D : ∀ u, ConcreteNormalData u) :
    SquareMapLaws (concreteAmbientSquare D).square (concreteTailSquare D).square
      (outerAugmentation (concreteVertexStructure .union) (concreteVertexComplement .union) (concreteVertexCover .union).open_)
      (outerAugmentation (concreteVertexStructure .left) (concreteVertexComplement .left) (concreteVertexCover .left).open_)
      (outerAugmentation (concreteVertexStructure .right) (concreteVertexComplement .right) (concreteVertexCover .right).open_)
      (outerAugmentation (concreteVertexStructure .overlap) (concreteVertexComplement .overlap) (concreteVertexCover .overlap).open_) where
  f := QcrGysinBTGlobalOuterMVSeal.outerAugmentation_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteVertexComplement .union) (concreteVertexComplement .left) (concreteComplement_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteVertexCover .union) (concreteVertexCover .left) id (concreteCover_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
  k := QcrGysinBTGlobalOuterMVSeal.outerAugmentation_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteVertexComplement .right) (concreteVertexComplement .overlap) (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteVertexCover .right) (concreteVertexCover .overlap) id (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
  g := QcrGysinBTGlobalOuterMVSeal.outerAugmentation_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteVertexComplement .union) (concreteVertexComplement .right) (concreteComplement_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteVertexCover .union) (concreteVertexCover .right) id (concreteCover_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
  h := QcrGysinBTGlobalOuterMVSeal.outerAugmentation_pullback (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexComplement .left) (concreteVertexComplement .overlap) (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexCover .left) (concreteVertexCover .overlap) id (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))

section SupportTransport

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
variable {m : ℕ} (V : Fin m → X.Opens) (hle : ∀ i, V i ≤ U)
variable (haff : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)

attribute [local semireducible] KBicomplex.tot in
private theorem familyComplement_bijective (z : ℤ) :
    Function.Bijective ((familyComplementPullback s U V hle haff hcov).totMap.f z) := by
  cases z with
  | negSucc _ =>
    exact ⟨fun _ _ _ ↦ Subsingleton.elim (α := PUnit) _ _,
      fun _ ↦ ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩
  | ofNat n =>
    change Function.Bijective (Pi.map fun p ↦ Pi.map fun q ↦
      Pi.map fun (_ : PLift (p + q = n)) ↦ Pi.map fun β ↦
        deRhamMap (secPullback (f := U.ι) (sY := s) rfl (preimageInter U.ι V β).le) p)
    exact Function.Bijective.piMap fun p ↦ Function.Bijective.piMap fun q ↦
      Function.Bijective.piMap fun _ ↦ Function.Bijective.piMap fun β ↦
        openDeRhamPullback_bijective_of_eq s U (opensInter V β)
          ((opensInter_le V β 0).trans (hle (β 0))) (preimageInter U.ι V β) _ p

attribute [local semireducible] KBicomplex.tot in
private theorem complementComparison_bijective (P : FinAffineCover X)
    (ρ : Fin m → Fin P.m) (hρ : ∀ i, V i ≤ P.open_ (ρ i)) (z : ℤ) :
    Function.Bijective ((complementFiberComparison s U V hle haff hcov P ρ hρ).f z) := by
  change Function.Bijective (Prod.map ((ambientCoverComparison s P).totMap.f z)
    ((familyComplementPullback s U V hle haff hcov).totMap.f (z - 1)))
  exact Function.Bijective.prodMap (by cases z <;> exact Function.bijective_id)
    (familyComplement_bijective s U V hle haff hcov (z - 1))

end SupportTransport

section StrictTransport

variable {K : Type} [CommRing K]
variable {F G : QcrGysinBTGlobalOuterMVDone.Vertex → KComplex K}
variable (S : SquareOn F) (e : ∀ v, KChainMap (F v) (G v))
variable (he : ∀ v n, Function.Bijective ((e v).f n))

private def transportSquare : SquareOn G where
  f := (e .left).comp (S.f.comp (inverseOfBijective (e .union) (he .union)))
  k := (e .overlap).comp (S.k.comp (inverseOfBijective (e .right) (he .right)))
  g := (e .right).comp (S.g.comp (inverseOfBijective (e .union) (he .union)))
  h := (e .overlap).comp (S.h.comp (inverseOfBijective (e .left) (he .left)))
  comm := by
    apply KChainMap.ext
    intro n
    apply LinearMap.ext
    intro x
    let E v := LinearEquiv.ofBijective ((e v).f n) (he v n)
    change E .overlap (S.k.f n ((E .right).symm (E .right (S.g.f n ((E .union).symm x))))) =
      E .overlap (S.h.f n ((E .left).symm (E .left (S.f.f n ((E .union).symm x)))))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact congrArg (E .overlap)
      (LinearMap.congr_fun (congrArg (fun a ↦ a.f n) S.comm) ((E .union).symm x))

private def transportForward : S.square.Map (transportSquare S e he).square where
  a := e .union
  b := e .left
  c := e .right
  d := e .overlap
  comm_f := KChainMap.ext fun n ↦ LinearMap.ext fun x ↦
    (congrArg (fun y ↦ (e .left).f n (S.f.f n y))
      ((LinearEquiv.ofBijective ((e .union).f n) (he .union n)).symm_apply_apply x)).symm
  comm_k := KChainMap.ext fun n ↦ LinearMap.ext fun x ↦
    (congrArg (fun y ↦ (e .overlap).f n (S.k.f n y))
      ((LinearEquiv.ofBijective ((e .right).f n) (he .right n)).symm_apply_apply x)).symm
  comm_g := KChainMap.ext fun n ↦ LinearMap.ext fun x ↦
    (congrArg (fun y ↦ (e .right).f n (S.g.f n y))
      ((LinearEquiv.ofBijective ((e .union).f n) (he .union n)).symm_apply_apply x)).symm
  comm_h := KChainMap.ext fun n ↦ LinearMap.ext fun x ↦
    (congrArg (fun y ↦ (e .overlap).f n (S.h.f n y))
      ((LinearEquiv.ofBijective ((e .left).f n) (he .left n)).symm_apply_apply x)).symm

private def transportInverse : (transportSquare S e he).square.Map S.square where
  a := inverseOfBijective (e .union) (he .union)
  b := inverseOfBijective (e .left) (he .left)
  c := inverseOfBijective (e .right) (he .right)
  d := inverseOfBijective (e .overlap) (he .overlap)
  comm_f := KChainMap.ext fun n ↦ LinearMap.ext fun _x ↦
    (LinearEquiv.ofBijective ((e .left).f n) (he .left n)).symm_apply_apply _
  comm_k := KChainMap.ext fun n ↦ LinearMap.ext fun _x ↦
    (LinearEquiv.ofBijective ((e .overlap).f n) (he .overlap n)).symm_apply_apply _
  comm_g := KChainMap.ext fun n ↦ LinearMap.ext fun _x ↦
    (LinearEquiv.ofBijective ((e .right).f n) (he .right n)).symm_apply_apply _
  comm_h := KChainMap.ext fun n ↦ LinearMap.ext fun _x ↦
    (LinearEquiv.ofBijective ((e .overlap).f n) (he .overlap n)).symm_apply_apply _

end StrictTransport

section ExcisionTransport

variable {K : Type} [CommRing K] {S T : KChainSquare K}

private theorem comparison_of_source (j : S.Map T)
    (ha : j.a.IsQuasiIso) (hb : j.b.IsQuasiIso)
    (hc : j.c.IsQuasiIso) (hd : j.d.IsQuasiIso)
    (hS : S.comparison.IsQuasiIso) : T.comparison.IsQuasiIso := by
  have htop := KComplex.fibMap_isQuasiIso j.a j.b j.comm_f.symm ha hb
  have hbot := KComplex.fibMap_isQuasiIso j.c j.d j.comm_k.symm hc hd
  intro n
  have he := congrArg (fun f ↦ f.mapH n) j.comparison_comm
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at he
  exact (Function.Bijective.of_comp_iff _ (htop n)).mp
    (show Function.Bijective ((T.comparison.mapH n).comp (j.topFiberMap.mapH n)) from
      he ▸ (hbot n).comp (hS n))

private theorem shiftMap_isQuasiIso {A B : KComplex K} (f : KChainMap A B)
    (hf : f.IsQuasiIso) (k : ℕ) : (shiftChainMap f k).IsQuasiIso := by
  intro n
  apply (Function.Bijective.of_comp_iff' (shiftCohomologyEquiv B k n).bijective _).mp
  simpa only [Function.comp_def, shiftCohomologyEquiv_natural] using
    (hf (n + k)).comp (shiftCohomologyEquiv A k n).bijective

private theorem shiftFiberMap_isQuasiIso {A B : KComplex K} (f : KChainMap A B)
    (k : ℕ) : (shiftFiberMap f k).IsQuasiIso :=
  isQuasiIso_of_degreewise_bijective _ fun _ ↦
    Function.Bijective.prodMap Function.bijective_id (B.objEq _).bijective

private theorem shiftSquare_excision (S : KChainSquare K)
    (hS : S.comparison.IsQuasiIso) : (shiftSixSquare S).comparison.IsQuasiIso := by
  have h := (shiftMap_isQuasiIso S.comparison hS 6).comp (shiftFiberMap_isQuasiIso S.f 6)
  rw [← shiftFiberMap_comparison] at h
  intro n
  exact (Function.Bijective.of_comp_iff' (shiftFiberMap_isQuasiIso S.k 6 n) _).mp
    (by
      change Function.Bijective (((shiftFiberMap S.k 6).mapH n).comp
        ((shiftSixSquare S).comparison.mapH n))
      rw [← KChainMap.mapH_comp]
      exact h n)

end ExcisionTransport

attribute [local semireducible] KBicomplex.tot in
private def concreteFamilySquare (D : ∀ u, ConcreteNormalData u) :
    SquareOn (fun v ↦ (concreteMVVertex D v).familyFiber) where
  f := (concreteRestrictionLaws D).map.fiber.f
  k := (concreteRestrictionLaws D).map.fiber.k
  g := (concreteRestrictionLaws D).map.fiber.g
  h := (concreteRestrictionLaws D).map.fiber.h
  comm := (concreteRestrictionLaws D).map.fiber.comm

private def concreteComplementComparison (D : ∀ u, ConcreteNormalData u)
    (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    KChainMap (concreteMVVertex D v).familyFiber (concreteMVVertex D v).support :=
  complementFiberComparison (concreteVertexStructure v) (concreteVertexSupportComplement v)
    (concreteVertexComplement v) (concreteVertexComplement_le v)
    (concreteVertexComplement_isAffine v) (concreteVertexComplement_covers v)
    (concreteVertexCover v) concreteComplementIndex (concreteVertexComplement_refines v)

private theorem concreteComplementComparison_bijective (D : ∀ u, ConcreteNormalData u)
    (v : QcrGysinBTGlobalOuterMVDone.Vertex) (n : ℤ) :
    Function.Bijective ((concreteComplementComparison D v).f n) :=
  complementComparison_bijective (concreteVertexStructure v) (concreteVertexSupportComplement v)
    (concreteVertexComplement v) (concreteVertexComplement_le v)
    (concreteVertexComplement_isAffine v) (concreteVertexComplement_covers v)
    (concreteVertexCover v) concreteComplementIndex (concreteVertexComplement_refines v) n

/-- The supported square obtained through the actual complement-cover comparison. -/
def concreteSupportSquare (D : ∀ u, ConcreteNormalData u) :
    SquareOn (fun v ↦ (concreteMVVertex D v).support) :=
  transportSquare (concreteFamilySquare D) (concreteComplementComparison D)
    (concreteComplementComparison_bijective D)

private theorem concreteNormalLaws (D : ∀ u, ConcreteNormalData u)
    (hD : ConcreteNormalCompatibility D) :
    SquareMapLaws (concreteSourceSquare D).square (shiftSixSquare (concreteRowSquare D).square)
      (outerNormalChainMap (D .union)) (outerNormalChainMap (D .left))
      (outerNormalChainMap (D .right)) (outerNormalChainMap (D .overlap)) where
  f := concreteNormalRestriction _ D hD.left
  k := concreteNormalRestriction _ D hD.overlap_right
  g := concreteNormalRestriction _ D hD.right
  h := concreteNormalRestriction _ D hD.overlap_left

private theorem concretePrismRestriction {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
    (h : concreteVertexOpen w ≤ concreteVertexOpen v) (D : ∀ u, ConcreteNormalData u)
    (n : ℤ) (x : (concreteMVVertex D v).ambient.obj n) :
    (tailRestriction h D).f (n - 1)
        ((doubleCechPrismHomotopy (concreteVertexStructure v) (concreteVertexComplement v)
          (concreteVertexCover v) concreteComplementIndex (concreteVertexComplement_refines v)).h n x) =
      (doubleCechPrismHomotopy (concreteVertexStructure w) (concreteVertexComplement w)
        (concreteVertexCover w) concreteComplementIndex (concreteVertexComplement_refines w)).h n
          ((ambientRestriction h D).f n x) :=
  QcrGysinBTGlobalOuterMVSeal.doubleCechPrismHomotopy_pullback
    (concreteAmbientRestriction_over h)
    (concreteVertexComplement v) (concreteVertexComplement w) (concreteComplement_restrict h)
    (concreteVertexCover v) (concreteVertexCover w) id (concreteCover_restrict h)
    concreteComplementIndex (concreteVertexComplement_refines v)
    concreteComplementIndex (concreteVertexComplement_refines w) rfl n x

private theorem concreteFiberComparisonLaws (D : ∀ u, ConcreteNormalData u) :
    SquareMapLaws (concreteAugmentedSquare D).square (concreteAugmentationLaws D).map.fiber
      (outerFiberComparison (concreteVertexStructure .union) (concreteVertexComplement .union) (concreteVertexCover .union).open_)
      (outerFiberComparison (concreteVertexStructure .left) (concreteVertexComplement .left) (concreteVertexCover .left).open_)
      (outerFiberComparison (concreteVertexStructure .right) (concreteVertexComplement .right) (concreteVertexCover .right).open_)
      (outerFiberComparison (concreteVertexStructure .overlap) (concreteVertexComplement .overlap) (concreteVertexCover .overlap).open_) where
  f := QcrGysinBTGlobalOuterMVSeal.outerFiberComparison_pullback
    (concreteAmbientRestriction_over (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteVertexComplement .union) (concreteVertexComplement .left) (concreteComplement_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
    (concreteVertexCover .union) (concreteVertexCover .left) id (concreteCover_restrict (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left))
  k := QcrGysinBTGlobalOuterMVSeal.outerFiberComparison_pullback
    (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteVertexComplement .right) (concreteVertexComplement .overlap) (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
    (concreteVertexCover .right) (concreteVertexCover .overlap) id (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right))
  g := QcrGysinBTGlobalOuterMVSeal.outerFiberComparison_pullback
    (concreteAmbientRestriction_over (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteVertexComplement .union) (concreteVertexComplement .right) (concreteComplement_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (concreteVertexCover .union) (concreteVertexCover .right) id (concreteCover_restrict (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
  h := QcrGysinBTGlobalOuterMVSeal.outerFiberComparison_pullback
    (concreteAmbientRestriction_over (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexComplement .left) (concreteVertexComplement .overlap) (concreteComplement_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))
    (concreteVertexCover .left) (concreteVertexCover .overlap) id (concreteCover_restrict (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left))

attribute [local semireducible] KBicomplex.tot in
private theorem concreteComplementLaws (D : ∀ u, ConcreteNormalData u) :
    SquareMapLaws (concreteRestrictionLaws D).map.fiber (concreteSupportSquare D).square
      (concreteComplementComparison D .union) (concreteComplementComparison D .left)
      (concreteComplementComparison D .right) (concreteComplementComparison D .overlap) where
  f := (transportForward (concreteFamilySquare D) (concreteComplementComparison D)
    (concreteComplementComparison_bijective D)).comm_f
  k := (transportForward (concreteFamilySquare D) (concreteComplementComparison D)
    (concreteComplementComparison_bijective D)).comm_k
  g := (transportForward (concreteFamilySquare D) (concreteComplementComparison D)
    (concreteComplementComparison_bijective D)).comm_g
  h := (transportForward (concreteFamilySquare D) (concreteComplementComparison D)
    (concreteComplementComparison_bijective D)).comm_h

attribute [local semireducible] KBicomplex.tot in
private def concretePrismSquareMap (D : ∀ u, ConcreteNormalData u) :
    (concreteRestrictionLaws D).map.fiber.Map (concreteAugmentationLaws D).map.fiber :=
  prismFiberSquareMap
    (u := (concreteRestrictionLaws D).map) (v := (concreteVerticalLaws D).map)
    (w := (concreteAugmentationLaws D).map)
    (doubleCechPrismHomotopy (concreteVertexStructure .union) (concreteVertexComplement .union)
      (concreteVertexCover .union) concreteComplementIndex (concreteVertexComplement_refines .union))
    (doubleCechPrismHomotopy (concreteVertexStructure .left) (concreteVertexComplement .left)
      (concreteVertexCover .left) concreteComplementIndex (concreteVertexComplement_refines .left))
    (doubleCechPrismHomotopy (concreteVertexStructure .right) (concreteVertexComplement .right)
      (concreteVertexCover .right) concreteComplementIndex (concreteVertexComplement_refines .right))
    (doubleCechPrismHomotopy (concreteVertexStructure .overlap) (concreteVertexComplement .overlap)
      (concreteVertexCover .overlap) concreteComplementIndex (concreteVertexComplement_refines .overlap))
    (concretePrismRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) D)
    (concretePrismRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) D)
    (concretePrismRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) D)
    (concretePrismRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) D)

/-- The source affine covers, with the same Boolean diamond and chart indices. -/
def concreteCurveCoverSystem :
    AffineOpenCoverSystem QcrCurveIncidence.genericCurveScheme (Fin 2 × Fin 2) where
  open_ :=
    { toFun u := iC ⁻¹ᵁ concreteCoverSystem.open_ u
      map_sup' a b := by rw [map_sup, Scheme.Hom.preimage_sup]
      map_inf' a b := by rw [map_inf, Scheme.Hom.preimage_inf] }
  m := concreteCoverSystem.m
  chart u i := iC ⁻¹ᵁ concreteCoverSystem.chart u i
  chart_le u i := iC.preimage_mono (concreteCoverSystem.chart_le u i)
  chart_affine u i := (concreteCoverSystem.chart_affine u i).preimage iC
  chart_cover u := by
    rw [← Scheme.Hom.preimage_iSup, concreteCoverSystem.chart_cover]
    rfl
  chart_mono h i := iC.preimage_mono (concreteCoverSystem.chart_mono h i)

private theorem concreteSourceStructure (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    concreteCurveImmersion v ≫ concreteVertexStructure v =
      (iC ⁻¹ᵁ concreteVertexOpen v).ι ≫ (iC ≫ sAmbientXL) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f ↦ f ≫ sAmbientXL) (concreteCurveImmersion_fac v)).trans
      (Category.assoc _ _ _))

private theorem concreteSourceCover_open (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (i : Fin coverSize) :
    (concreteSourceCover v).open_ i =
      (iC ⁻¹ᵁ concreteVertexOpen v).ι ⁻¹ᵁ
        (iC ⁻¹ᵁ restrictedFamily (concreteCoverVertex v) i) := by
  change concreteCurveImmersion v ⁻¹ᵁ
      ((concreteVertexOpen v).ι ⁻¹ᵁ restrictedFamily (concreteCoverVertex v) i) = _
  rw [← Scheme.Hom.comp_preimage, concreteCurveImmersion_fac, Scheme.Hom.comp_preimage]

private def canonicalSourceCover (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    FinAffineCover (iC ⁻¹ᵁ concreteVertexOpen v).toScheme :=
  FinAffineCover.ofOpensFamily
    (fun i ↦ iC ⁻¹ᵁ restrictedFamily (concreteCoverVertex v) i)
    (fun _ ↦ iC.preimage_mono (inf_le_left.trans (concreteVertexOpen_eq v).ge))
    (fun i ↦ (restrictedFamily_isAffine (concreteCoverVertex v) i).preimage iC)
    (by rw [← Scheme.Hom.preimage_iSup, restrictedFamily_covers, ← concreteVertexOpen_eq])

end QcrGysinBTGlobalOuterMVFinal

/-! ## Part 7: Concrete global curve Gysin and Mayer–Vietoris assembly -/

namespace QcrGysinBTGlobalOuterMVEnd

open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrTraceFormInstance
open QcrGysinBTCoherentDescent QcrGysinBTCurveCoverMV
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterFiber QcrGysinBTGlobalOuterSupport
open QcrGysinBTGlobalOuterGysin QcrGysinBTGlobalOuterPrism
open QcrGysinBTGlobalOuterMVClose QcrGysinBTGlobalOuterMVSeal
open QcrGysinBTGlobalOuterRestrictSeal QcrGysinBTGlobalOuterMVDone
open QcrGysinBTGlobalOuterMVConcrete QcrGysinBTGlobalEnlargeDet
open QcrGysinBTGlobalOuterMVFinal

namespace Internal

attribute [local irreducible] Sec Sec.commRing Sec.algebra KChainMap.mapH
attribute [local irreducible] KBicomplex.tot
attribute [local irreducible] H_dR H_dR_support
attribute [local implicit_reducible] concreteVertexCover FinAffineCover.ofOpensFamily
attribute [local implicit_reducible] concreteMVVertex concreteSourceRestriction
attribute [local implicit_reducible] concreteVertexOpen concreteCoverVertex concreteCurveImmersion
attribute [local implicit_reducible] concreteSourceCover concreteCoverSystem
attribute [local implicit_reducible] shiftSixSquare
attribute [local implicit_reducible] normalSourceCover concreteCurveCoverSystem
attribute [local irreducible] sAmbientXL iC affineFamily
attribute [local implicit_reducible] concreteAmbientSquare vertexOpen projectionOpenHom projectionVertex
attribute [local implicit_reducible] AffineOpenCoverSystem.cover AffineOpenCoverSystem.restrictionSystem KComplexRestrictionSystem.square
attribute [local implicit_reducible] SquareOn.square SquareMapLaws.map

section CechDiamond
variable {K : Type} [CommRing K] {A B C E : Scheme}
variable {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
variable {sC : C ⟶ Spec (CommRingCat.of K)} {sE : E ⟶ Spec (CommRingCat.of K)}
variable {f : B ⟶ A} {g : C ⟶ A} {h : E ⟶ B} {k : E ⟶ C}
private def cechDiamond (hf : f ≫ sA = sB) (hg : g ≫ sA = sC)
    (hh : h ≫ sB = sE) (hk : k ≫ sC = sE) (hsq : h ≫ f = k ≫ g)
    (CA : FinAffineCover A) (CB : FinAffineCover B)
    (CC : FinAffineCover C) (CE : FinAffineCover E)
    (rf : Fin CB.m → Fin CA.m) (hrf : ∀ i, CB.open_ i ≤ f ⁻¹ᵁ CA.open_ (rf i))
    (rg : Fin CC.m → Fin CA.m) (hrg : ∀ i, CC.open_ i ≤ g ⁻¹ᵁ CA.open_ (rg i))
    (rh : Fin CE.m → Fin CB.m) (hrh : ∀ i, CE.open_ i ≤ h ⁻¹ᵁ CB.open_ (rh i))
    (rk : Fin CE.m → Fin CC.m) (hrk : ∀ i, CE.open_ i ≤ k ⁻¹ᵁ CC.open_ (rk i))
    (hidx : rf ∘ rh = rg ∘ rk) : KChainSquare K where
  A := cechDeRhamComplex sA CA
  B := cechDeRhamComplex sB CB
  C := cechDeRhamComplex sC CC
  D := cechDeRhamComplex sE CE
  f := pullbackChainMap hf CB CA rf hrf
  g := pullbackChainMap hg CC CA rg hrg
  h := pullbackChainMap hh CE CB rh hrh
  k := pullbackChainMap hk CE CC rk hrk
  comm := (pullbackChainMap_square hf hg hh hk hsq CA CB CC CE
    rf hrf rg hrg rh hrh rk hrk hidx).symm
end CechDiamond

private theorem sourceDiamond_eq
    {sA : (iC ⁻¹ᵁ concreteVertexOpen .union).toScheme ⟶ Spec (CommRingCat.of GenericField)}
    {sB : (iC ⁻¹ᵁ concreteVertexOpen .left).toScheme ⟶ Spec (CommRingCat.of GenericField)}
    {sC : (iC ⁻¹ᵁ concreteVertexOpen .right).toScheme ⟶ Spec (CommRingCat.of GenericField)}
    {sE : (iC ⁻¹ᵁ concreteVertexOpen .overlap).toScheme ⟶ Spec (CommRingCat.of GenericField)}
    {PA : Fin coverSize → (iC ⁻¹ᵁ concreteVertexOpen .union).toScheme.Opens}
    {aA : ∀ i, IsAffineOpen (PA i)} {cA : ⨆ i, PA i = ⊤}
    {PB : Fin coverSize → (iC ⁻¹ᵁ concreteVertexOpen .left).toScheme.Opens}
    {aB : ∀ i, IsAffineOpen (PB i)} {cB : ⨆ i, PB i = ⊤}
    {PC : Fin coverSize → (iC ⁻¹ᵁ concreteVertexOpen .right).toScheme.Opens}
    {aC : ∀ i, IsAffineOpen (PC i)} {cC : ⨆ i, PC i = ⊤}
    {PE : Fin coverSize → (iC ⁻¹ᵁ concreteVertexOpen .overlap).toScheme.Opens}
    {aE : ∀ i, IsAffineOpen (PE i)} {cE : ⨆ i, PE i = ⊤}
    (hsA : sA = (iC ⁻¹ᵁ concreteVertexOpen .union).ι ≫ (iC ≫ sAmbientXL))
    (hsB : sB = (iC ⁻¹ᵁ concreteVertexOpen .left).ι ≫ (iC ≫ sAmbientXL))
    (hsC : sC = (iC ⁻¹ᵁ concreteVertexOpen .right).ι ≫ (iC ≫ sAmbientXL))
    (hsE : sE = (iC ⁻¹ᵁ concreteVertexOpen .overlap).ι ≫ (iC ≫ sAmbientXL))
    (hPA : PA = (canonicalSourceCover .union).open_)
    (hPB : PB = (canonicalSourceCover .left).open_)
    (hPC : PC = (canonicalSourceCover .right).open_)
    (hPE : PE = (canonicalSourceCover .overlap).open_)
    (hf : concreteCurveRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) ≫ sA = sB)
    (hg : concreteCurveRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) ≫ sA = sC)
    (hh : concreteCurveRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) ≫ sB = sE)
    (hk : concreteCurveRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) ≫ sC = sE)
    (hsq : concreteCurveRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) ≫
        concreteCurveRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) =
      concreteCurveRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) ≫
        concreteCurveRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right))
    (hrf : ∀ i, PB i ≤ concreteCurveRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) ⁻¹ᵁ PA i)
    (hrg : ∀ i, PC i ≤ concreteCurveRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) ⁻¹ᵁ PA i)
    (hrh : ∀ i, PE i ≤ concreteCurveRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) ⁻¹ᵁ PB i)
    (hrk : ∀ i, PE i ≤ concreteCurveRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) ⁻¹ᵁ PC i)
    : cechDiamond hf hg hh hk hsq
      ⟨coverSize, PA, aA, cA⟩ ⟨coverSize, PB, aB, cB⟩
      ⟨coverSize, PC, aC, cC⟩ ⟨coverSize, PE, aE, cE⟩
      id hrf id hrg id hrh id hrk rfl =
    ((concreteCurveCoverSystem.restrictionSystem (iC ≫ sAmbientXL)).square (1, 0) (0, 1)) := by
  subst sA
  subst sB
  subst sC
  subst sE
  subst PA
  subst PB
  subst PC
  subst PE
  rfl

attribute [local semireducible] KBicomplex.tot in
/-- Identify the actual curve square after transporting structure maps and affine families. -/
private theorem sourceSquare_eq (D : ∀ u, ConcreteNormalData u) : (concreteSourceSquare D).square =
    ((concreteCurveCoverSystem.restrictionSystem (iC ≫ sAmbientXL)).square (1, 0) (0, 1)) := by
  let lf : concreteVertexOpen .left ≤ concreteVertexOpen .union := le_sup_left
  let rg : concreteVertexOpen .right ≤ concreteVertexOpen .union := le_sup_right
  let ih : concreteVertexOpen .overlap ≤ concreteVertexOpen .left := inf_le_left
  let ik : concreteVertexOpen .overlap ≤ concreteVertexOpen .right := inf_le_right
  let hsq : concreteCurveRestriction ih ≫ concreteCurveRestriction lf =
      concreteCurveRestriction ik ≫ concreteCurveRestriction rg := by
    simp only [concreteCurveRestriction, Scheme.homOfLE_homOfLE]
  have he : (concreteSourceSquare D).square = cechDiamond
      (concreteCurveRestriction_over lf) (concreteCurveRestriction_over rg)
      (concreteCurveRestriction_over ih) (concreteCurveRestriction_over ik) hsq
      (concreteSourceCover .union) (concreteSourceCover .left)
      (concreteSourceCover .right) (concreteSourceCover .overlap)
      id (fun i ↦ sourceOpenPullback (concreteRestriction_square lf) (concreteCover_restrict lf i))
      id (fun i ↦ sourceOpenPullback (concreteRestriction_square rg) (concreteCover_restrict rg i))
      id (fun i ↦ sourceOpenPullback (concreteRestriction_square ih) (concreteCover_restrict ih i))
      id (fun i ↦ sourceOpenPullback (concreteRestriction_square ik) (concreteCover_restrict ik i)) rfl := by
    unfold concreteSourceSquare SquareOn.square cechDiamond
    simp only [sourceRestriction_eq]
    rfl
  rw [he]
  exact sourceDiamond_eq (concreteSourceStructure .union)
    (concreteSourceStructure .left) (concreteSourceStructure .right)
    (concreteSourceStructure .overlap)
    (funext (concreteSourceCover_open .union)) (funext (concreteSourceCover_open .left))
    (funext (concreteSourceCover_open .right)) (funext (concreteSourceCover_open .overlap))
    (concreteCurveRestriction_over lf) (concreteCurveRestriction_over rg)
    (concreteCurveRestriction_over ih) (concreteCurveRestriction_over ik) hsq
    _ _ _ _

attribute [local semireducible] KBicomplex.tot in
private def ambientSquareMap (D : ∀ u, ConcreteNormalData u) :
    (concreteAmbientSquare D).square.Map
      ((concreteCoverSystem.restrictionSystem sAmbientXL).square (1, 0) (0, 1)) where
  a := (ambientCoverComparison (concreteVertexStructure .union) (concreteVertexCover .union)).totMap
  b := (ambientCoverComparison (concreteVertexStructure .left) (concreteVertexCover .left)).totMap
  c := (ambientCoverComparison (concreteVertexStructure .right) (concreteVertexCover .right)).totMap
  d := (ambientCoverComparison (concreteVertexStructure .overlap) (concreteVertexCover .overlap)).totMap
  comm_f := by
    apply KChainMap.ext
    intro n
    cases n <;> exact LinearMap.ext fun _ ↦ rfl
  comm_k := by
    apply KChainMap.ext
    intro n
    cases n <;> exact LinearMap.ext fun _ ↦ rfl
  comm_g := by
    apply KChainMap.ext
    intro n
    cases n <;> exact LinearMap.ext fun _ ↦ rfl
  comm_h := by
    apply KChainMap.ext
    intro n
    cases n <;> exact LinearMap.ext fun _ ↦ rfl

section RefinementPullback
variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
variable (P : FinAffineCover X) (Q : FinAffineCover Y) (V : Fin Q.m → X.Opens)
variable (ρ : Fin Q.m → Fin P.m) (hρ : ∀ i, V i ≤ P.open_ (ρ i))
variable (hQ : ∀ i, Q.open_ i ≤ f ⁻¹ᵁ V i)

attribute [local semireducible] KBicomplex.tot Sec Sec.commRing Sec.algebra in
private theorem refinementPullback_square :
    (pullbackChainMap hf Q P ρ (fun i ↦ (hQ i).trans (f.preimage_mono (hρ i)))).comp
        (ambientCoverComparison sX P).totMap =
      (familyPullback hf V Q.open_ id hQ).totMap.comp
        (ambientToComplement sX V P ρ hρ) := by
  unfold ambientToComplement
  apply KChainMap.ext
  intro z
  cases z with
  | negSucc _ => rfl
  | ofNat n =>
    apply LinearMap.ext
    intro x
    change ((ambientSections sX).outer P.open_).totObj n at x
    funext p q e β
    change deRhamMap (secPullback hf _) p (x p q e (ρ ∘ β)) =
      deRhamMap (secPullback hf _) p (deRhamSecRes sX _ p (x p q e (ρ ∘ β)))
    erw [← deRhamMap_comp_apply]
    apply congrArg (fun φ ↦ deRhamMap φ p (x p q e (ρ ∘ β)))
    apply AlgHom.ext
    intro a
    change (f.appLE _ _ _).hom a =
      (X.presheaf.map (homOfLE (refinementInter P.open_ V ρ hρ β)).op ≫ f.appLE _ _ _).hom a
    erw [Scheme.Hom.map_appLE]
end RefinementPullback

section SquareComposition
variable {K : Type} [CommRing K] {S T U : KChainSquare K}
private def composeSquareMaps (q : S.Map T) (r : T.Map U) : S.Map U where
  a := r.a.comp q.a
  b := r.b.comp q.b
  c := r.c.comp q.c
  d := r.d.comp q.d
  comm_f := by
    rw [KChainMap.comp_assoc, q.comm_f, ← KChainMap.comp_assoc, r.comm_f,
      KChainMap.comp_assoc]
  comm_k := by
    rw [KChainMap.comp_assoc, q.comm_k, ← KChainMap.comp_assoc, r.comm_k,
      KChainMap.comp_assoc]
  comm_g := by
    rw [KChainMap.comp_assoc, q.comm_g, ← KChainMap.comp_assoc, r.comm_g,
      KChainMap.comp_assoc]
  comm_h := by
    rw [KChainMap.comp_assoc, q.comm_h, ← KChainMap.comp_assoc, r.comm_h,
      KChainMap.comp_assoc]
end SquareComposition

attribute [local implicit_reducible] concreteComplementCoverSystem AffineOpenCoverSystem.complementSystem

section FamilyComparison
variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {f : Y ⟶ X} [IsOpenImmersion f] (hf : f ≫ sX = sY)
variable {m : ℕ} (V : Fin m → X.Opens) (W : Fin m → Y.Opens)
variable (h : ∀ i, W i ≤ f ⁻¹ᵁ V i)

attribute [local semireducible] KBicomplex.tot Sec Sec.commRing Sec.algebra in
private theorem familyPullback_bijective
    (him : ∀ q (α : Fin (q + 1) → Fin m), f ''ᵁ opensInter W α = opensInter V α)
    (z : ℤ) : Function.Bijective ((familyPullback hf V W id h).totMap.f z) := by
  cases z with
  | negSucc _ => exact ⟨fun _ _ _ ↦ Subsingleton.elim (α := PUnit) _ _,
      fun _ ↦ ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩
  | ofNat n =>
    change Function.Bijective (Pi.map fun p ↦ Pi.map fun q ↦ Pi.map fun (_ : PLift (p + q = n)) ↦
      Pi.map fun α ↦ deRhamMap (secPullback hf (familyPullbackInter V W id h α)) p)
    exact Function.Bijective.piMap fun p ↦ Function.Bijective.piMap fun q ↦
      Function.Bijective.piMap fun _ ↦ Function.Bijective.piMap fun α ↦
        QcrGysinBTGlobalOuterMVConcrete.deRhamMap_bijective _
          (KunnethPullbackAux.bijective_appLE_of_eq f (him q α) _) p
end FamilyComparison

private def vertexLabel : QcrGysinBTGlobalOuterMVDone.Vertex → Fin 2 × Fin 2
  | .union => (1, 1)
  | .left => (1, 0)
  | .right => (0, 1)
  | .overlap => (0, 0)

private theorem complementChart_eq (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (i : Fin (coverSize * CW.m)) :
    concreteComplementCoverSystem.chart (vertexLabel v) i =
      concreteVertexOpen v ⊓ concreteComplementFamily i := by
  have hv : projectionVertex (vertexLabel v) = concreteCoverVertex v := by cases v <;> rfl
  change (restrictedFamily (projectionVertex (vertexLabel v)) (finProdFinEquiv.symm i).1 ⊓
    CW.toAmbient (finProdFinEquiv.symm i).2) =
    concreteVertexOpen v ⊓ ((restrictedFamily .union (finProdFinEquiv.symm i).1) ⊓
      CW.toAmbient (finProdFinEquiv.symm i).2)
  rw [hv]
  change (vertexOpen (concreteCoverVertex v) ⊓ affineFamily _) ⊓ _ = _
  rw [← concreteVertexOpen_eq]
  change (concreteVertexOpen v ⊓ affineFamily _) ⊓ _ =
    concreteVertexOpen v ⊓ ((N_X ⊓ affineFamily _) ⊓ _)
  have hVN : concreteVertexOpen v ⊓ N_X = concreteVertexOpen v :=
    inf_eq_left.mpr (by rw [concreteVertexOpen_eq]; exact vertexOpen_le (concreteCoverVertex v))
  simpa only [inf_assoc] using
    (congrArg (fun O ↦ (O ⊓ affineFamily (finProdFinEquiv.symm i).1) ⊓
      CW.toAmbient (finProdFinEquiv.symm i).2) hVN).symm

private theorem coverOpen_eq (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    concreteCoverSystem.open_ (vertexLabel v) = concreteVertexOpen v := by cases v <;> rfl

private def complementIntoVertex (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    (concreteComplementCoverSystem.open_ (vertexLabel v)).toScheme ⟶
      (concreteVertexOpen v).toScheme :=
  ambientXL.homOfLE ((concreteSupportInclusion.open_le _).trans (coverOpen_eq v).le)

private instance (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    IsOpenImmersion (complementIntoVertex v) := by
  unfold complementIntoVertex
  infer_instance

private theorem complementIntoVertex_over (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    complementIntoVertex v ≫ concreteVertexStructure v =
      (concreteComplementCoverSystem.open_ (vertexLabel v)).ι ≫ sAmbientXL := by
  rw [concreteVertexStructure, ← Category.assoc, complementIntoVertex, Scheme.homOfLE_ι]

private theorem complementCover_eq (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (i : Fin (coverSize * CW.m)) :
    (concreteComplementCoverSystem.cover (vertexLabel v)).open_ i =
      complementIntoVertex v ⁻¹ᵁ concreteVertexComplement v i := by
  change (concreteComplementCoverSystem.open_ (vertexLabel v)).ι ⁻¹ᵁ
      concreteComplementCoverSystem.chart (vertexLabel v) i =
    complementIntoVertex v ⁻¹ᵁ ((concreteVertexOpen v).ι ⁻¹ᵁ concreteComplementFamily i)
  rw [← Scheme.Hom.comp_preimage, complementIntoVertex, Scheme.homOfLE_ι,
    complementChart_eq, Scheme.Hom.preimage_inf]
  have he : (concreteComplementCoverSystem.open_ (vertexLabel v)).ι ⁻¹ᵁ
      concreteVertexOpen v = ⊤ := by
    ext x
    exact iff_true_intro (((concreteSupportInclusion.open_le _).trans
      (coverOpen_eq v).le) x.property)
  rw [he, top_inf_eq]

/-- Every complement intersection has the same image in its actual vertex scheme. -/
private theorem complementInter_image (v : QcrGysinBTGlobalOuterMVDone.Vertex)
    (q : ℕ) (α : Fin (q + 1) → Fin (coverSize * CW.m)) :
    complementIntoVertex v ''ᵁ
        opensInter (concreteComplementCoverSystem.cover (vertexLabel v)).open_ α =
      opensInter (concreteVertexComplement v) α := by
  rw [show (concreteComplementCoverSystem.cover (vertexLabel v)).open_ =
      (fun i ↦ complementIntoVertex v ⁻¹ᵁ concreteVertexComplement v i) from
    funext (complementCover_eq v),
    preimageInter (complementIntoVertex v) (concreteVertexComplement v) α,
    Scheme.Hom.image_preimage_eq_opensRange_inf]
  apply inf_eq_right.mpr
  change opensInter (concreteVertexComplement v) α ≤
    (ambientXL.homOfLE ((concreteSupportInclusion.open_le _).trans (coverOpen_eq v).le)).opensRange
  rw [Scheme.opensRange_homOfLE]
  intro x hx
  change x.val ∈ concreteComplementCoverSystem.open_ (vertexLabel v)
  change x.val ∈ U_C ⊓ concreteCoverSystem.open_ (vertexLabel v)
  rw [coverOpen_eq]
  exact ⟨((concreteVertexComplement_le v (α 0))
    ((opensInter_le _ α 0) hx)), x.property⟩

attribute [local semireducible] KBicomplex.tot in
private def complementComparison (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    KChainMap (familyBicomplex (concreteVertexStructure v) (concreteVertexComplement v)).tot
      (cechDeRhamComplex
        ((concreteComplementCoverSystem.open_ (vertexLabel v)).ι ≫ sAmbientXL)
        (concreteComplementCoverSystem.cover (vertexLabel v))) :=
  (familyPullback (complementIntoVertex_over v) (concreteVertexComplement v)
    (concreteComplementCoverSystem.cover (vertexLabel v)).open_ id
    (fun i ↦ (complementCover_eq v i).le)).totMap

attribute [local semireducible] KBicomplex.tot in
private theorem complementComparison_isQuasiIso (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    (complementComparison v).IsQuasiIso :=
  isQuasiIso_of_degreewise_bijective _
    (familyPullback_bijective (complementIntoVertex_over v) (concreteVertexComplement v)
      (concreteComplementCoverSystem.cover (vertexLabel v)).open_
      (fun i ↦ (complementCover_eq v i).le) (complementInter_image v))

attribute [local semireducible] KBicomplex.tot in
private theorem complementComparison_natural
    {v w : QcrGysinBTGlobalOuterMVDone.Vertex}
    (h : concreteVertexOpen w ≤ concreteVertexOpen v) (hl : vertexLabel w ≤ vertexLabel v) :
    (complementComparison w).comp
        (familyPullback (concreteAmbientRestriction_over h)
          (concreteVertexComplement v) (concreteVertexComplement w) id
          (concreteComplement_restrict h)).totMap =
      (concreteComplementCoverSystem.restrictionChainMap sAmbientXL hl).comp
        (complementComparison v) := by
  exact complementOuter_square
    (concreteAmbientRestriction_over h) (complementIntoVertex_over v)
    (complementIntoVertex_over w)
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by
      unfold complementIntoVertex concreteAmbientRestriction
      exact (Scheme.homOfLE_homOfLE _ _ _).trans (Scheme.homOfLE_homOfLE _ _ _).symm)
    (concreteVertexComplement v) (concreteVertexComplement w)
    (concreteComplementCoverSystem.cover (vertexLabel v)).open_
    (concreteComplementCoverSystem.cover (vertexLabel w)).open_
    (concreteComplement_restrict h) (fun i ↦ (complementCover_eq v i).le)
    (fun i ↦ (complementCover_eq w i).le)
    (concreteComplementCoverSystem.cover_restrict_le hl)

attribute [local semireducible] KBicomplex.tot in
private def complementSquareMap (D : ∀ u, ConcreteNormalData u) :
    (concreteComplementSquare D).square.Map
      ((concreteComplementCoverSystem.restrictionSystem sAmbientXL).square (1, 0) (0, 1)) where
  a := complementComparison .union
  b := complementComparison .left
  c := complementComparison .right
  d := complementComparison .overlap
  comm_f := complementComparison_natural (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) (by decide)
  comm_k := complementComparison_natural (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) (by decide)
  comm_g := complementComparison_natural (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) (by decide)
  comm_h := complementComparison_natural (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) (by decide)

attribute [local semireducible] KBicomplex.tot in
/-- The refinement faces of the actual ambient/complement cube commute strictly. -/
private def familySupportSquareMap (D : ∀ u, ConcreteNormalData u) :
    (concreteRestrictionLaws D).map.fiber.Map concreteSupportedSquare :=
  QcrGysinBTDivisorRoof.fiberSquareMap (concreteRestrictionLaws D).map
    ((concreteSupportInclusion.chainMap sAmbientXL).squareMap (1, 0) (0, 1))
    (ambientSquareMap D) (complementSquareMap D)
    (refinementPullback_square (complementIntoVertex_over .union)
      (concreteVertexCover .union) (concreteComplementCoverSystem.cover (vertexLabel .union))
      (concreteVertexComplement .union) concreteComplementIndex
      (concreteVertexComplement_refines .union) (fun i ↦ (complementCover_eq .union i).le))
    (refinementPullback_square (complementIntoVertex_over .left)
      (concreteVertexCover .left) (concreteComplementCoverSystem.cover (vertexLabel .left))
      (concreteVertexComplement .left) concreteComplementIndex
      (concreteVertexComplement_refines .left) (fun i ↦ (complementCover_eq .left i).le))
    (refinementPullback_square (complementIntoVertex_over .right)
      (concreteVertexCover .right) (concreteComplementCoverSystem.cover (vertexLabel .right))
      (concreteVertexComplement .right) concreteComplementIndex
      (concreteVertexComplement_refines .right) (fun i ↦ (complementCover_eq .right i).le))
    (refinementPullback_square (complementIntoVertex_over .overlap)
      (concreteVertexCover .overlap) (concreteComplementCoverSystem.cover (vertexLabel .overlap))
      (concreteVertexComplement .overlap) concreteComplementIndex
      (concreteVertexComplement_refines .overlap) (fun i ↦ (complementCover_eq .overlap i).le))

attribute [local semireducible] KBicomplex.tot in
private def supportSquareInverse (D : ∀ u, ConcreteNormalData u) :
    (concreteSupportSquare D).square.Map (concreteRestrictionLaws D).map.fiber :=
  transportInverse (concreteFamilySquare D) (concreteComplementComparison D)
    (concreteComplementComparison_bijective D)

-- Geometric excision passes through the prism and smart roof by vertexwise quasi-isomorphisms.
private theorem sourceSquare_excision (D : ∀ u, ConcreteNormalData u) :
    (concreteSourceSquare D).square.comparison.IsQuasiIso := by
  rw [sourceSquare_eq D]
  exact concreteCurveCoverSystem.restrictionSystem_excision (iC ≫ sAmbientXL) (1, 0) (0, 1)

private theorem ambientSquare_excision (D : ∀ u, ConcreteNormalData u) :
    (concreteAmbientSquare D).square.comparison.IsQuasiIso :=
  (ambientSquareMap D).comparison_isQuasiIso_of_target
    (ambientCoverComparison_isQuasiIso _ _) (ambientCoverComparison_isQuasiIso _ _)
    (ambientCoverComparison_isQuasiIso _ _) (ambientCoverComparison_isQuasiIso _ _)
    (concreteCoverSystem.restrictionSystem_excision sAmbientXL (1, 0) (0, 1))

private theorem complementSquare_excision (D : ∀ u, ConcreteNormalData u) :
    (concreteComplementSquare D).square.comparison.IsQuasiIso :=
  (complementSquareMap D).comparison_isQuasiIso_of_target
    (complementComparison_isQuasiIso .union) (complementComparison_isQuasiIso .left)
    (complementComparison_isQuasiIso .right) (complementComparison_isQuasiIso .overlap)
    (concreteComplementCoverSystem.restrictionSystem_excision sAmbientXL (1, 0) (0, 1))

private theorem familySquare_excision (D : ∀ u, ConcreteNormalData u) :
    (concreteRestrictionLaws D).map.fiber.comparison.IsQuasiIso :=
  (concreteRestrictionLaws D).map.fiber_comparison_isQuasiIso
    (ambientSquare_excision D) (complementSquare_excision D)

private theorem prismComparison_isQuasiIso (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    (augmentationPrismComparison (concreteVertexStructure v) (concreteVertexComplement v)
      (concreteVertexCover v) concreteComplementIndex (concreteVertexComplement_refines v)).IsQuasiIso :=
  augmentationPrismComparison_isQuasiIso _ _ (concreteVertexComplement_isAffine v) _ _ _

private theorem augmentationSquare_excision (D : ∀ u, ConcreteNormalData u) :
    (concreteAugmentationLaws D).map.fiber.comparison.IsQuasiIso :=
  comparison_of_source (concretePrismSquareMap D)
    (prismComparison_isQuasiIso .union) (prismComparison_isQuasiIso .left)
    (prismComparison_isQuasiIso .right) (prismComparison_isQuasiIso .overlap)
    (familySquare_excision D)

private theorem augmentedSquare_excision (D : ∀ u, ConcreteNormalData u) :
    (concreteAugmentedSquare D).square.comparison.IsQuasiIso :=
  (concreteFiberComparisonLaws D).map.comparison_isQuasiIso_of_target
    (outerFiberComparison_isQuasiIso _ _ _) (outerFiberComparison_isQuasiIso _ _ _)
    (outerFiberComparison_isQuasiIso _ _ _) (outerFiberComparison_isQuasiIso _ _ _)
    (augmentationSquare_excision D)

private theorem inclusion_isQuasiIso (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    (smartIncl (concreteVertexStructure v) (concreteVertexComplement v)
      (concreteVertexCover v).open_).IsQuasiIso :=
  smartIncl_isQuasiIso _ _ _ (concreteVertexConcentrated v)

private theorem projection_isQuasiIso (v : QcrGysinBTGlobalOuterMVDone.Vertex) :
    (smartProj (concreteVertexStructure v) (concreteVertexComplement v)
      (concreteVertexCover v).open_).IsQuasiIso :=
  smartProj_isQuasiIso _ _ _ (concreteVertexConcentrated v)

private theorem truncSquare_excision (D : ∀ u, ConcreteNormalData u) :
    (concreteTruncSquare D).square.comparison.IsQuasiIso :=
  (concreteInclusionLaws D).map.comparison_isQuasiIso_of_target
    (inclusion_isQuasiIso .union) (inclusion_isQuasiIso .left)
    (inclusion_isQuasiIso .right) (inclusion_isQuasiIso .overlap)
    (augmentedSquare_excision D)

private theorem rowSquare_excision (D : ∀ u, ConcreteNormalData u) :
    (concreteRowSquare D).square.comparison.IsQuasiIso :=
  comparison_of_source (concreteProjectionLaws D).map
    (projection_isQuasiIso .union) (projection_isQuasiIso .left)
    (projection_isQuasiIso .right) (projection_isQuasiIso .overlap)
    (truncSquare_excision D)

private theorem complementComparison_quasiIso (D : ∀ u, ConcreteNormalData u)
    (v : QcrGysinBTGlobalOuterMVDone.Vertex) : (concreteComplementComparison D v).IsQuasiIso :=
  complementFiberComparison_isQuasiIso _ _ _ _ _ _ _ _ _

attribute [local semireducible] KBicomplex.tot in
private theorem supportSquare_excision (D : ∀ u, ConcreteNormalData u) :
    (concreteSupportSquare D).square.comparison.IsQuasiIso :=
  comparison_of_source (concreteComplementLaws D).map
    (complementComparison_quasiIso D .union) (complementComparison_quasiIso D .left)
    (complementComparison_quasiIso D .right) (complementComparison_quasiIso D .overlap)
    (familySquare_excision D)

end Internal

attribute [local irreducible] Sec Sec.commRing Sec.algebra KChainMap.mapH
attribute [local irreducible] H_dR H_dR_support
attribute [local implicit_reducible] concreteMVVertex concreteVertexCover FinAffineCover.ofOpensFamily
attribute [local implicit_reducible] concreteVertexOpen concreteCoverVertex concreteCurveImmersion
attribute [local implicit_reducible] concreteSourceCover concreteCoverSystem normalSourceCover
attribute [local implicit_reducible] SquareOn.square SquareMapLaws.map shiftSixSquare

/-- The concrete eight-square outer MV diagram on the projection cover `{X₀, X₁}`. -/
def concreteOuterMVDiagram (D : ∀ u, ConcreteNormalData u)
    (hD : ConcreteNormalCompatibility D) : OuterMVDiagram (concreteMVVertex D) where
  source := concreteSourceSquare D
  row := concreteRowSquare D
  trunc := concreteTruncSquare D
  augmented := concreteAugmentedSquare D
  ambient := concreteAmbientSquare D
  complement := concreteComplementSquare D
  tail := concreteTailSquare D
  support := concreteSupportSquare D
  normal := concreteNormalLaws D hD
  inclusion := concreteInclusionLaws D
  projection := concreteProjectionLaws D
  restriction := concreteRestrictionLaws D
  vertical := concreteVerticalLaws D
  augmentation := concreteAugmentationLaws D
  fiberComparison := concreteFiberComparisonLaws D
  complementComparison := concreteComplementLaws D
  prism_f := concretePrismRestriction (show concreteVertexOpen .left ≤ concreteVertexOpen .union from le_sup_left) D
  prism_k := concretePrismRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .right from inf_le_right) D
  prism_g := concretePrismRestriction (show concreteVertexOpen .right ≤ concreteVertexOpen .union from le_sup_right) D
  prism_h := concretePrismRestriction (show concreteVertexOpen .overlap ≤ concreteVertexOpen .left from inf_le_left) D
  source_excision := Internal.sourceSquare_excision D
  row_excision := Internal.rowSquare_excision D
  shift_excision := shiftSquare_excision _ (Internal.rowSquare_excision D)
  trunc_excision := Internal.truncSquare_excision D
  augmented_excision := Internal.augmentedSquare_excision D
  family_excision := Internal.familySquare_excision D
  augmentation_excision := Internal.augmentationSquare_excision D
  support_excision := Internal.supportSquare_excision D

attribute [local implicit_reducible] concreteOuterMVDiagram

/-- The sealed support square maps to the canonical supported excision diagram. -/
def concreteSupportSquareMap (D : ∀ u, ConcreteNormalData u)
    (hD : ConcreteNormalCompatibility D) :
    (concreteOuterMVDiagram D hD).support.square.Map concreteSupportExcisionMap.chainMap.fiber :=
  Internal.composeSquareMaps (Internal.supportSquareInverse D)
    (Internal.composeSquareMaps (Internal.familySupportSquareMap D) concreteSupportedSquareMap)

/-- Global curve Gysin commutes with the canonical MV boundary with sign `+1`. -/
theorem concreteGlobalCurveGysin_mv (D : ∀ u, ConcreteNormalData u)
    (hD : ConcreteNormalCompatibility D) (n : ℕ)
    (α : (concreteMVVertex D .overlap).sourceClass n) :
    concreteSupportExcisionMap.globalEquiv ((n + 6) + 1)
        ((concreteSupportSquareMap D hD).a.mapH ((n + 6) + 1)
          (((concreteMVVertex D .union).supportEquiv ((n + 6) + 1)).symm
            ((concreteMVVertex D .union).globalGysin (n + 1)
              ((concreteOuterMVDiagram D hD).sourceConnecting n α)))) =
      supportedMayerVietorisConnecting concreteSupportExcisionMap
        (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
        (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1)) (n + 6)
        (concreteSupportExcisionMap.overlapEquiv (n + 6)
          ((concreteSupportSquareMap D hD).d.mapH (n + 6)
            (((concreteMVVertex D .overlap).supportEquiv (n + 6)).symm
              ((concreteMVVertex D .overlap).globalGysin n α)))) :=
  QcrGysinBTGlobalOuterMVDone.globalGysinFromData_mv concreteSupportExcisionMap
    (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
    (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1))
    (concreteOuterMVDiagram D hD) (concreteSupportSquareMap D hD) n α

/-- In degree three, the positive boundary transports supported degree nine to ten. -/
theorem concreteGlobalCurveGysin_mv_three (D : ∀ u, ConcreteNormalData u)
    (hD : ConcreteNormalCompatibility D)
    (α : (concreteMVVertex D .overlap).sourceClass 3) :
    concreteSupportExcisionMap.globalEquiv 10
        ((concreteSupportSquareMap D hD).a.mapH 10
          (((concreteMVVertex D .union).supportEquiv 10).symm
            ((concreteMVVertex D .union).globalGysin 4
              ((concreteOuterMVDiagram D hD).sourceConnecting 3 α)))) =
      supportedMayerVietorisConnecting concreteSupportExcisionMap
        (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
        (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1)) 9
        (concreteSupportExcisionMap.overlapEquiv 9
          ((concreteSupportSquareMap D hD).d.mapH 9
            (((concreteMVVertex D .overlap).supportEquiv 9).symm
              ((concreteMVVertex D .overlap).globalGysin 3 α)))) :=
  concreteGlobalCurveGysin_mv D hD 3 α

end QcrGysinBTGlobalOuterMVEnd
