import Proposal.PencilMarkedOrbitDivisorLine

/-! Morphisms from the orbit sequence's coordinate models can be constructed
and checked on the affine opens contained in a projective coordinate chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitAffineModels
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2SeedProjectiveImageCocycle CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitDivisorSequence CycleQ2PencilMarkedOrbitDivisorLine
  CycleQ2GeometricSheafLocalIso

abbrev BasisIndex := {U : Surface.affineOpens // SmallOpen U.val}
abbrev basisOpen (b : BasisIndex) := b.val.val

theorem basis : Opens.IsBasis (Set.range basisOpen) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro V x hx
  obtain ⟨i,hi⟩ := covers x
  obtain ⟨W,hW,hxW,hWV⟩ := Opens.isBasis_iff_nbhd.mp Surface.isBasis_affineOpens
    (U := V ⊓ Patch i) (x := x) ⟨hx,hi⟩
  exact ⟨W,⟨⟨⟨W,hW⟩,i,hWV.trans inf_le_right⟩,rfl⟩,hxW,hWV.trans inf_le_left⟩

variable (G : ChartGroups) (F : AddSheaf Surface)
structure AffineModel where
  coord : ∀ (A : Chart), IsAffineOpen A.V → F.obj.obj (op A.V) ≃+ G.group A
  natural : ∀ {A B : Chart} (a : IsAffineOpen A.V) (b : IsAffineOpen B.V)
    (h : B.V ≤ A.V) (s : F.obj.obj (op A.V)),
    coord B b (res F h s) = G.restrict h (coord A a s)

variable {G F} (M : AffineModel G F)

def localIso (b : BasisIndex) : localFamily G (basisOpen b) ≃+ F.obj.obj (op (basisOpen b)) where
  toFun s := (M.coord (chooseChart _ b.2) b.1.2).symm (s ⟨b.2⟩)
  invFun t p := M.coord (chooseChart _ p.down) b.1.2 t
  left_inv s := funext fun _ => (M.coord _ _).apply_symm_apply _
  right_inv _ := (M.coord _ _).symm_apply_apply _
  map_add' _ _ := map_add _ _ _

def basisComparison : (inducedFunctor basisOpen).op ⋙ presheaf G ⟶ (inducedFunctor basisOpen).op ⋙ F.obj where
  app V := AddCommGrpCat.ofHom (localIso M V.unop).toAddMonoidHom
  naturality {V W} f := by
    classical
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    let A := chooseChart (basisOpen V.unop) V.unop.2
    let B := chooseChart (basisOpen W.unop) W.unop.2
    have h : B.V ≤ A.V := ((inducedFunctor basisOpen).map f.unop).le
    change (M.coord B W.unop.1.2).symm (familyRes G h s ⟨W.unop.2⟩) = res F h ((localIso M V.unop) s)
    apply (M.coord B W.unop.1.2).injective
    exact ((M.coord B _).apply_symm_apply _).trans ((show familyRes G h s ⟨W.unop.2⟩ =
      G.restrict (A := A) (B := B) h (s ⟨V.unop.2⟩) from dite_eq_left V.unop.2).trans
        ((congrArg (G.restrict (A := A) (B := B) h) ((M.coord A _).apply_symm_apply _).symm).trans
          (M.natural (A := A) (B := B) V.unop.1.2 W.unop.1.2 h _).symm))

def comparison : presheaf G ⟶ F.obj :=
  TopCat.Sheaf.restrictHomEquivHom (presheaf G) F basis (basisComparison M)

theorem comparison_basis (b : BasisIndex) (s : localFamily G (basisOpen b)) :
    (comparison M).app (op (basisOpen b)) s = localIso M b s :=
  ConcreteCategory.congr_hom (TopCat.Sheaf.extend_hom_app (presheaf G) F basis (basisComparison M) b) s

theorem comparison_local : (Opens.grothendieckTopology Surface).W (comparison M) := by
  apply ((Opens.grothendieckTopology Surface).W_iff_isLocallyBijective _).mpr
  constructor
  · constructor
    intro V s t e x hx
    obtain ⟨W,⟨b,rfl⟩,hw,h⟩ := Opens.isBasis_iff_nbhd.mp basis hx
    let f := (homOfLE h).op
    refine ⟨_,homOfLE h,?_,hw⟩
    apply (localIso M b).injective
    exact (comparison_basis M b _).symm.trans
      ((ConcreteCategory.congr_hom ((comparison M).naturality f) s).trans
        ((congrArg (F.obj.map f) e).trans
          ((ConcreteCategory.congr_hom ((comparison M).naturality f) t).symm.trans (comparison_basis M b _))))
  · apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro V s x hx
    obtain ⟨W,⟨b,rfl⟩,hw,h⟩ := Opens.isBasis_iff_nbhd.mp basis hx
    exact ⟨_,h,⟨(localIso M b).symm (res F h s),(comparison_basis M b _).trans ((localIso M b).apply_symm_apply _)⟩,hw⟩

def modelIso : sheafify.obj (presheaf G) ≅ F :=
  letI : IsIso (sheafify.map (comparison M)) := ((Opens.grothendieckTopology Surface).W_iff _).mp (comparison_local M)
  asIso (sheafify.map (comparison M)) ≪≫ asIso ((sheafificationAdjunction _ _).counit.app F)

end CycleQ2PencilMarkedOrbitAffineModels
#print axioms CycleQ2PencilMarkedOrbitAffineModels.modelIso
