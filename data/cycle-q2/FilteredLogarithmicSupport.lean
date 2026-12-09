import Proposal.BrutalTwoSupportedVanishing
import Proposal.GeometricLogarithmicGraphRestriction

/-! The actual logarithmic support class lifted to the genuine stupid
filtration F².  Its forgetful image is the published logarithmic class,
with the same two connecting morphisms and their original signs.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2RelativeSupportPostcomposition

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open CycleQ2InjectiveCech (AbSheaf freeOpenSections)
open CycleQ2DerivedOverlapClass (sectionChainMap sectionClass overlapClass)
open CycleQ2DerivedDoubleSupport (sectionMap sectionMap_closed)
open CycleQ2RelativeOpenSupport (relativeClass relativeOfSection)

variable {X : TopCat.{0}}
local instance : HasDerivedCategory.{1} (AbSheaf X) := HasDerivedCategory.standard _

private abbrev E := DerivedCategory.singleFunctor (AbSheaf X) 0
private abbrev Q := DerivedCategory.Q (C := AbSheaf X)
private abbrev D := DerivedCategory (AbSheaf X)

variable {K L : CochainComplex (AbSheaf X) ℤ} (φ : K ⟶ L) (q : ℤ)

abbrev shifted := (shiftFunctor (CochainComplex (AbSheaf X) ℤ) q).map φ

theorem closed {M : AbSheaf X} (z : M ⟶ (K⟦q⟧).X 0)
    (hz : z ≫ (K⟦q⟧).d 0 1 = 0) :
    (z ≫ (shifted φ q).f 0) ≫ (L⟦q⟧).d 0 1 = 0 := by
  rw [Category.assoc,(shifted φ q).comm,← Category.assoc,hz,zero_comp]

theorem sectionClass_post {M : AbSheaf X} (z : M ⟶ (K⟦q⟧).X 0)
    (hz : z ≫ (K⟦q⟧).d 0 1 = 0) :
    sectionClass q z hz ≫ (shiftFunctor (D (X := X)) q).map (Q.map φ) =
      sectionClass q (z ≫ (shifted φ q).f 0) (closed φ q z hz) := by
  have hc : sectionChainMap q z hz ≫ shifted φ q =
      sectionChainMap q (z ≫ (shifted φ q).f 0) (closed φ q z hz) := by
    apply from_single_hom_ext
    simp only [HomologicalComplex.comp_f,sectionChainMap,mkHomFromSingle_f,Category.assoc]
  unfold sectionClass
  rw [Category.assoc,← (Q.commShiftIso q).hom.naturality φ,
    ← Category.assoc,← Q.map_comp,hc]

theorem overlapClass_post
    (S : (Opens.grothendieckTopology X).MayerVietorisSquare)
    (z : S.shortComplex.X₁ ⟶ (K⟦q⟧).X 0)
    (hz : z ≫ (K⟦q⟧).d 0 1 = 0) :
    overlapClass q S z hz ≫ (shiftFunctor (D (X := X)) (q+1)).map (Q.map φ) =
      overlapClass q S (z ≫ (shifted φ q).f 0) (closed φ q z hz) := by
  let F := shiftFunctor (D (X := X)) (1:ℤ)
  let G := shiftFunctor (D (X := X)) q
  have hn : (shiftFunctorAdd (D (X := X)) q 1).inv.app (Q.obj K) ≫
        (shiftFunctor (D (X := X)) (q+1)).map (Q.map φ) =
      F.map (G.map (Q.map φ)) ≫
        (shiftFunctorAdd (D (X := X)) q 1).inv.app (Q.obj L) :=
    ((shiftFunctorAdd (D (X := X)) q 1).inv.naturality (Q.map φ)).symm
  unfold overlapClass
  calc
    _ = S.shortComplex_shortExact.extClass.hom ≫
        F.map (sectionClass q z hz) ≫
          (F.map (G.map (Q.map φ)) ≫
            (shiftFunctorAdd (D (X := X)) q 1).inv.app (Q.obj L)) := by
      simpa only [Category.assoc] using congrArg
        (fun t => S.shortComplex_shortExact.extClass.hom ≫
          F.map (sectionClass q z hz) ≫ t) hn
    _ = S.shortComplex_shortExact.extClass.hom ≫
        F.map (sectionClass q z hz ≫ G.map (Q.map φ)) ≫
          (shiftFunctorAdd (D (X := X)) q 1).inv.app (Q.obj L) := by
      rw [F.map_comp]
      simp only [Category.assoc]
    _ = _ := by rw [sectionClass_post]

theorem relativeClass_post
    (S : (Opens.grothendieckTopology X).MayerVietorisSquare)
    {W : Opens X} (h : S.X₄ ≤ W)
    (z : S.shortComplex.X₁ ⟶ (K⟦q⟧).X 0)
    (hz : z ≫ (K⟦q⟧).d 0 1 = 0) :
    relativeClass q S h z hz ≫
        (shiftFunctor (D (X := X)) (q+1+1)).map (Q.map φ) =
      relativeClass q S h (z ≫ (shifted φ q).f 0) (closed φ q z hz) := by
  let F := shiftFunctor (D (X := X)) (1:ℤ)
  let G := shiftFunctor (D (X := X)) (q+1)
  have hn : (shiftFunctorAdd (D (X := X)) (q+1) 1).inv.app (Q.obj K) ≫
        (shiftFunctor (D (X := X)) (q+1+1)).map (Q.map φ) =
      F.map (G.map (Q.map φ)) ≫
        (shiftFunctorAdd (D (X := X)) (q+1) 1).inv.app (Q.obj L) :=
    ((shiftFunctorAdd (D (X := X)) (q+1) 1).inv.naturality (Q.map φ)).symm
  unfold relativeClass
  calc
    _ = (CycleQ2RelativeOpenSupport.shortExact h).extClass.hom ≫
        F.map (overlapClass q S z hz) ≫
          (F.map (G.map (Q.map φ)) ≫
            (shiftFunctorAdd (D (X := X)) (q+1) 1).inv.app (Q.obj L)) := by
      simpa only [Category.assoc] using congrArg
        (fun t => (CycleQ2RelativeOpenSupport.shortExact h).extClass.hom ≫
          F.map (overlapClass q S z hz) ≫ t) hn
    _ = (CycleQ2RelativeOpenSupport.shortExact h).extClass.hom ≫
        F.map (overlapClass q S z hz ≫ G.map (Q.map φ)) ≫
          (shiftFunctorAdd (D (X := X)) (q+1) 1).inv.app (Q.obj L) := by
      rw [F.map_comp]
      simp only [Category.assoc]
    _ = _ := by rw [overlapClass_post]

theorem section_closed (U : Opens X)
    (z : ((K⟦q⟧).X 0).obj.obj (op U))
    (hz : ((K⟦q⟧).d 0 1).hom.app (op U) z = 0) :
    ((L⟦q⟧).d 0 1).hom.app (op U) (((shifted φ q).f 0).hom.app (op U) z) = 0 := by
  have hc := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun t => t.hom) ((shifted φ q).comm 0 1)) (op U)) z
  change ((L⟦q⟧).d 0 1).hom.app (op U) (((shifted φ q).f 0).hom.app (op U) z) =
    ((shifted φ q).f 1).hom.app (op U) (((K⟦q⟧).d 0 1).hom.app (op U) z) at hc
  rw [hc,hz,map_zero]

theorem relativeOfSection_post
    (S : (Opens.grothendieckTopology X).MayerVietorisSquare)
    {W : Opens X} (h : S.X₄ ≤ W)
    (z : ((K⟦q⟧).X 0).obj.obj (op S.X₁))
    (hz : ((K⟦q⟧).d 0 1).hom.app (op S.X₁) z = 0) :
    relativeOfSection q S h z hz ≫
        (shiftFunctor (D (X := X)) (q+1+1)).map (Q.map φ) =
      relativeOfSection q S h (((shifted φ q).f 0).hom.app (op S.X₁) z)
        (section_closed φ q S.X₁ z hz) := by
  have hs : sectionMap q S z ≫ (shifted φ q).f 0 =
      sectionMap q S (((shifted φ q).f 0).hom.app (op S.X₁) z) := by
    apply (freeOpenSections ((L⟦q⟧).X 0) S.X₁).injective
    rw [← CycleQ2CechTwoToDerived.freeOpenSections_postcomp]
    simp only [sectionMap,AddEquiv.apply_symm_apply]
    rfl
  unfold relativeOfSection
  rw [relativeClass_post,hs]

end CycleQ2RelativeSupportPostcomposition

namespace CycleQ2FilteredLogSupport

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf Sections)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRhamInt)
open CycleQ2IntrinsicLogSupportClass (OrdinaryTwo ordinaryDerivative ordinaryRestrict logForm logForm_closed)
open CycleQ2FiniteExactAffineAtlas (HasFrame)
open CycleQ2PrincipalLogSupportClass (restrictionUnit)
open CycleQ2LocalPrincipalGysin (cover union_le supportedQuotient locus)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) (r : ℕ) [SmoothOfRelativeDimension r p]

local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) :=
  HasDerivedCategory.standard _

abbrev complex : CochainComplex (AbSheaf (show TopCat from X)) ℤ :=
  CycleQ2BrutalTwoSupported.complex (relativeDeRhamInt p r)

abbrev inclusion : complex p r ⟶ relativeDeRhamInt p r :=
  CycleQ2BrutalTwoSupported.inclusion (relativeDeRhamInt p r)

private abbrev shiftedInclusion :=
  (shiftFunctor (CochainComplex (AbSheaf (show TopCat from X)) ℤ) (2:ℤ)).map
    (inclusion p r)

private instance : IsIso ((shiftedInclusion p r).f 0) := by
  change IsIso (((relativeDeRhamInt p r).ιStupidTrunc
    (ComplexShape.embeddingUpIntGE 2)).f 2)
  exact (relativeDeRhamInt p r).isIso_ιStupidTrunc_f
    (ComplexShape.embeddingUpIntGE 2) (i := 0) rfl

private instance : IsIso ((shiftedInclusion p r).f 1) := by
  change IsIso (((relativeDeRhamInt p r).ιStupidTrunc
    (ComplexShape.embeddingUpIntGE 2)).f 3)
  exact (relativeDeRhamInt p r).isIso_ιStupidTrunc_f
    (ComplexShape.embeddingUpIntGE 2) (i := 1) rfl

private def sectionEquiv (U : X.Opens) :
    Sections (((complex p r)⟦(2:ℤ)⟧).X 0) U ≃+
      Sections (((relativeDeRhamInt p r)⟦(2:ℤ)⟧).X 0) U :=
  (((sheafToPresheaf (Opens.grothendieckTopology (show TopCat from X)) AddCommGrpCat).mapIso
    (asIso ((shiftedInclusion p r).f 0))).app (op U)).addCommGroupIsoToAddEquiv

/-- The original ordinary two-form section, lifted through the actual
degree-two isomorphism of the stupid filtration inclusion. -/
def shiftedSection (B : FramedOpen p r) (ω : OrdinaryTwo p r B) :
    Sections (((complex p r)⟦(2:ℤ)⟧).X 0) B.1 :=
  (sectionEquiv p r B.1).symm (CycleQ2IntrinsicLogSupportClass.shiftedSection p r B ω)

theorem shiftedSection_forget (B : FramedOpen p r) (ω : OrdinaryTwo p r B) :
    ((shiftedInclusion p r).f 0).hom.app (op B.1) (shiftedSection p r B ω) =
      CycleQ2IntrinsicLogSupportClass.shiftedSection p r B ω :=
  (sectionEquiv p r B.1).apply_symm_apply _

theorem shiftedSection_add (B : FramedOpen p r) (ω η : OrdinaryTwo p r B) :
    shiftedSection p r B (ω+η) = shiftedSection p r B ω + shiftedSection p r B η := by
  simp only [shiftedSection,CycleQ2IntrinsicLogSupportClass.shiftedSection_add,map_add]

theorem shiftedSection_neg (B : FramedOpen p r) (ω : OrdinaryTwo p r B) :
    shiftedSection p r B (-ω) = -shiftedSection p r B ω := by
  have hz : shiftedSection p r B 0 = 0 := by
    have h := shiftedSection_add p r B 0 0
    have he : shiftedSection p r B 0 + shiftedSection p r B 0 =
        shiftedSection p r B 0 + 0 := by simpa only [zero_add,add_zero] using h.symm
    exact add_left_cancel he
  apply eq_neg_of_add_eq_zero_left
  rw [← shiftedSection_add,neg_add_cancel,hz]

theorem shiftedSection_restrict (B : FramedOpen p r) {B' : FramedOpen p r}
    (h : B' ⟶ B) (ω : OrdinaryTwo p r B) :
    (((complex p r)⟦(2:ℤ)⟧).X 0).obj.map (homOfLE (show B'.1 ≤ B.1 from h.le)).op
      (shiftedSection p r B ω) = shiftedSection p r B' (ordinaryRestrict p r B h ω) := by
  have hn := NatTrans.naturality_apply (inv ((shiftedInclusion p r).f 0)).hom
    (homOfLE (show B'.1 ≤ B.1 from h.le)).op
    (CycleQ2IntrinsicLogSupportClass.shiftedSection p r B ω)
  rw [CycleQ2IntrinsicLogSupportClass.shiftedSection_restrict] at hn
  exact hn.symm

theorem shiftedSection_closed (B : FramedOpen p r) (ω : OrdinaryTwo p r B)
    (hω : ordinaryDerivative p r B ω = 0) :
    (((complex p r)⟦(2:ℤ)⟧).d 0 1).hom.app (op B.1) (shiftedSection p r B ω) = 0 := by
  let e := (((sheafToPresheaf (Opens.grothendieckTopology (show TopCat from X)) AddCommGrpCat).mapIso
    (asIso ((shiftedInclusion p r).f 1))).app (op B.1)).addCommGroupIsoToAddEquiv
  apply e.injective
  rw [map_zero]
  have hc := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun t => t.hom)
      ((shiftedInclusion p r).comm 0 1)) (op B.1)) (shiftedSection p r B ω)
  change (((relativeDeRhamInt p r)⟦(2:ℤ)⟧).d 0 1).hom.app (op B.1)
      (((shiftedInclusion p r).f 0).hom.app (op B.1) (shiftedSection p r B ω)) =
    e ((((complex p r)⟦(2:ℤ)⟧).d 0 1).hom.app (op B.1) (shiftedSection p r B ω)) at hc
  rw [← hc,shiftedSection_forget]
  exact CycleQ2IntrinsicLogSupportClass.shiftedSection_closed p r B ω hω

variable {W : X.Opens} (f g : Γ(X,W))

/-- The same ordered logarithm and the same two supported connecting
morphisms, now taking values in the actual F² complex. -/
def localClass
    (h : IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁) :
    (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj
        (supportedQuotient f g) ⟶
      (DerivedCategory.Q.obj (complex p r))⟦(4:ℤ)⟧ :=
  let B : FramedOpen p r := ⟨(cover f g).X₁,h⟩
  CycleQ2RelativeOpenSupport.relativeOfSection 2 (cover f g) (union_le f g)
    (shiftedSection p r B (logForm p r B
      (restrictionUnit f inf_le_left) (restrictionUnit g inf_le_right)))
    (shiftedSection_closed p r B _ (logForm_closed p r B _ _))

theorem localClass_forget
    (h : IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁) :
    localClass p r f g h ≫
      (shiftFunctor (DerivedCategory (AbSheaf (show TopCat from X))) (4:ℤ)).map
        (DerivedCategory.Q.map (inclusion p r)) =
      CycleQ2LocalPrincipalGysin.localClass p r f g h := by
  unfold localClass CycleQ2LocalPrincipalGysin.localClass
  rw [CycleQ2RelativeSupportPostcomposition.relativeOfSection_post,shiftedSection_forget]

/-- The original graph-relative support source is retained. -/
def classOf {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
    (he : locus f g = (W : Set X) ∩ Set.range i)
    (h : IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁) :
    (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj
        (CycleQ2ClosedGraphSupport.support i W) ⟶
      (DerivedCategory.Q.obj (complex p r))⟦(4:ℤ)⟧ :=
  (DerivedCategory.singleFunctor _ 0).map
    (CycleQ2RelativeSupportRefinement.supportMap
      (show W ⊓ CycleQ2ClosedGraphSupport.complement i ≤ W from inf_le_left)
      (union_le f g) (CycleQ2ClosedGraphSupport.union_eq_complement i f g he).ge le_rfl).τ₃ ≫
    localClass p r f g h

theorem classOf_forget {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
    (he : locus f g = (W : Set X) ∩ Set.range i)
    (h : IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁) :
    classOf p r f g i he h ≫
      (shiftFunctor (DerivedCategory (AbSheaf (show TopCat from X))) (4:ℤ)).map
        (DerivedCategory.Q.map (inclusion p r)) =
      CycleQ2ClosedGraphSupport.classOf i f g p r he h := by
  unfold classOf CycleQ2ClosedGraphSupport.classOf
  rw [Category.assoc,localClass_forget]

end CycleQ2FilteredLogSupport
end

#print axioms CycleQ2FilteredLogSupport.localClass_forget
#print axioms CycleQ2FilteredLogSupport.classOf_forget
