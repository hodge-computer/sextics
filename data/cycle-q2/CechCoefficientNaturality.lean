import Proposal.GeometricCechDerivedRestriction
import Proposal.KInjectiveCoefficientNaturality
import Proposal.CommonInjectiveSource

/-!
# Coefficient naturality of the actual finite-cover derived comparison

The chosen injective replacements need not form a strict square. A common
injective source supplies strict comparisons, and the original section and
total-complex maps carry the prescribed coefficient map through them.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2KInjectiveSections

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex CochainComplex

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {J J' I I' : CochainComplex C ℤ} [I.IsKInjective] [I'.IsKInjective]
  (f : J ⟶ I) [QuasiIso f] (f' : J' ⟶ I') [QuasiIso f']
  (a : J ⟶ J') (g : I ⟶ I') (hsquare : f ≫ g = a ≫ f')

include hsquare

/-- Postcomposition naturality with the exact inverses of the specified
resolution maps. -/
theorem resolvedClassEquiv_postcomp (P : C) (n : ℤ)
    (x : (sections P I).homology n) :
    resolvedClassEquiv I' f' P n
      (homologyMap ((CycleQ2AffineHypercohomologyComparison.sectionComplex P).map g) n x) =
      resolvedClassEquiv I f P n x ≫ (DerivedCategory.Q.map a)⟦n⟧' := by
  have he : DerivedCategory.Q.map g ≫ inv (DerivedCategory.Q.map f') =
      inv (DerivedCategory.Q.map f) ≫ DerivedCategory.Q.map a := by
    rw [← cancel_epi (DerivedCategory.Q.map f), ← Category.assoc,
      ← Functor.map_comp, hsquare, Functor.map_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id_assoc]
  have hs := congrArg (fun z => (CategoryTheory.shiftFunctor (DerivedCategory C) n).map z) he
  simp only [Functor.map_comp] at hs
  change (𝟙 _ ≫ derivedSectionsEquiv P I' n _ ≫ _) =
    (𝟙 _ ≫ derivedSectionsEquiv P I n x ≫ _) ≫ _
  simp only [Category.id_comp, Category.assoc]
  rw [derivedSectionsEquiv_postcomp, Category.assoc]
  exact congrArg (fun z => derivedSectionsEquiv P I n x ≫ z) hs

end CycleQ2KInjectiveSections

namespace CycleQ2CechModel

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex
open AlgebraicGeometry HodgeComputer.CechDeRham HodgeComputer.CechDeRham.SectionData
open CycleQ2InjectiveCech (AbSheaf freeOpen)
open CycleQ2KInjectiveSections

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{0}}
  {J J' I I' : CochainComplex (AbSheaf (show TopCat from X)) ℤ}

private theorem rowEvaluate_coefficient_inv (g : I ⟶ I') (W : X.Opens) :
    (rowFunctor W).map g ≫ (rowEvaluate I' W).inv =
      (rowEvaluate I W).inv ≫ (represented W).map g := by
  rw [← cancel_epi (rowEvaluate I W).hom, ← Category.assoc,
    rowEvaluate_coefficient, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

section Square

variable [I.IsKInjective] [I'.IsKInjective] [I.IsStrictlyGE 0] [I'.IsStrictlyGE 0]
  (f : J ⟶ I) [QuasiIso f] (f' : J' ⟶ I') [QuasiIso f']
  (a : J ⟶ J') (g : I ⟶ I') (hsquare : f ≫ g = a ≫ f')

include hsquare

theorem rowDerived_coefficient (W : X.Opens) (n : ℤ)
    (x : (padded ((rowFunctor W).obj I)).H n) :
    rowDerived I' f' W n (((coefficientRows g).app W).mapH n x) =
      rowDerived I f W n x ≫ (DerivedCategory.Q.map a)⟦n⟧' := by
  let ξ := paddedH ((rowFunctor W).obj I) n x
  have comm := congrArg (fun t => homologyMap t n) (rowEvaluate_coefficient_inv g W)
  rw [homologyMap_comp, homologyMap_comp] at comm
  have hc := ConcreteCategory.congr_hom comm ξ
  change resolvedClassEquiv I' f' _ n
    (homologyMap (rowEvaluate I' W).inv n
      (paddedH ((rowFunctor W).obj I') n
        ((paddedMap ((rowFunctor W).map g)).mapH n x))) = _
  rw [paddedH_natural]
  change homologyMap (rowEvaluate I' W).inv n
      (homologyMap ((rowFunctor W).map g) n ξ) =
    homologyMap ((represented W).map g) n (homologyMap (rowEvaluate I W).inv n ξ) at hc
  rw [hc, resolvedClassEquiv_postcomp f f' a g hsquare]
  rfl

variable {m : ℕ} (U : Fin m → X.Opens)

private theorem coefficient_total_square :
    (bicomplexMap U (coefficientRows f')).totMap.comp
        (bicomplexMap U (coefficientRows a)).totMap =
      (bicomplexMap U (coefficientRows g)).totMap.comp
        (bicomplexMap U (coefficientRows f)).totMap := by
  apply KChainMap.ext
  rintro (n|n)
  · apply LinearMap.ext
    intro x
    funext p q hp α
    have he : ((a ≫ f').f (Int.ofNat p)).hom.app (op (opensInter U α)) =
        ((f ≫ g).f (Int.ofNat p)).hom.app (op (opensInter U α)) :=
      congrArg (fun t : J ⟶ I' =>
        (t.f (Int.ofNat p)).hom.app (op (opensInter U α))) hsquare.symm
    exact ConcreteCategory.congr_hom (C := AddCommGrpCat.{0}) he (x p q hp α)
  · exact LinearMap.ext fun _ => rfl

variable [J.IsStrictlyGE 0] [J'.IsStrictlyGE 0]
  [∀ n, Injective (I.X n)] [∀ n, Injective (I'.X n)]
  (W : X.Opens) (h : ∀ i, U i ≤ W) (hw : W ≤ ⨆ i, U i)
  (hu : ∀ q (α : Fin (q+1) → Fin m), QuasiIso ((represented (opensInter U α)).map f))
  (hu' : ∀ q (α : Fin (q+1) → Fin m), QuasiIso ((represented (opensInter U α)).map f'))

/-- Naturality of the original `coveredClass`, when a strict comparison
between the two chosen resolutions has been supplied. -/
theorem coveredClass_coefficient_of_square (n : ℤ)
    (x : ((ofSheafComplex J).bicomplex U).tot.H n) :
    coveredClass I' f' U W h hw hu' n
      ((bicomplexMap U (coefficientRows a)).totMap.mapH n x) =
      coveredClass I f U W h hw hu n x ≫ (DerivedCategory.Q.map a)⟦n⟧' := by
  have hi : (bicomplexMap U (coefficientRows f)).totMap.IsQuasiIso :=
    total_isQuasiIso U _ (fun q α => coefficientRows_qis f _ (hu q α))
  have hi' : (bicomplexMap U (coefficientRows f')).totMap.IsQuasiIso :=
    total_isQuasiIso U _ (fun q α => coefficientRows_qis f' _ (hu' q α))
  have he := throughResolution_natural
    (bicomplexMap U (coefficientRows f)).totMap (augment (ofSheafComplex I) U W h)
    (bicomplexMap U (coefficientRows f')).totMap (augment (ofSheafComplex I') U W h)
    hi (injective_augmentation_at I U W h hw) hi' (injective_augmentation_at I' U W h hw)
    (bicomplexMap U (coefficientRows a)).totMap ((coefficientRows g).app W)
    (bicomplexMap U (coefficientRows g)).totMap
    (coefficient_total_square f f' a g hsquare U)
    (augment_natural U h (coefficientRows g)).symm n x
  change rowDerived I' f' W n
    (throughResolution _ _ hi' (injective_augmentation_at I' U W h hw) n _) = _
  rw [he]
  exact rowDerived_coefficient f f' a g hsquare W n _

end Square

private theorem coefficient_total_id {m : ℕ} (U : Fin m → X.Opens) :
    (bicomplexMap U (coefficientRows (𝟙 J))).totMap = KChainMap.id _ := by
  apply KChainMap.ext
  rintro (n|n)
  · apply LinearMap.ext
    intro x
    funext p q hp α
    rfl
  · exact LinearMap.ext fun _ => rfl

/-- Coefficient naturality for independently chosen original resolutions.
There is no compatibility hypothesis on the choices of resolution. -/
theorem coveredClass_coefficient
    [J.IsStrictlyGE 0] [J'.IsStrictlyGE 0]
    [I.IsKInjective] [I'.IsKInjective] [I.IsStrictlyGE 0] [I'.IsStrictlyGE 0]
    [∀ n, Injective (I.X n)] [∀ n, Injective (I'.X n)]
    (f : J ⟶ I) [QuasiIso f] (f' : J' ⟶ I') [QuasiIso f'] (a : J ⟶ J')
    {m : ℕ} (U : Fin m → X.Opens) (W : X.Opens)
    (h : ∀ i, U i ≤ W) (hw : W ≤ ⨆ i, U i)
    (hu : ∀ q (α : Fin (q+1) → Fin m), QuasiIso ((represented (opensInter U α)).map f))
    (hu' : ∀ q (α : Fin (q+1) → Fin m), QuasiIso ((represented (opensInter U α)).map f'))
    (n : ℤ) (x : ((ofSheafComplex J).bicomplex U).tot.H n) :
    coveredClass I' f' U W h hw hu' n
      ((bicomplexMap U (coefficientRows a)).totMap.mapH n x) =
      coveredClass I f U W h hw hu n x ≫ (DerivedCategory.Q.map a)⟦n⟧' := by
  obtain ⟨L, i, g, g', hi, hg, hL, hb, hfg, hag⟩ :=
    CycleQ2CommonInjectiveSource.exists_comparison 0 f f' a
  have : L.IsKInjective := CochainComplex.isKInjective_of_injective L 0
  have hgSections (O : X.Opens) : QuasiIso ((represented O).map g) :=
    homotopyEquivalences_le_quasiIso _ _ _ <|
      (preadditiveCoyoneda.obj (op (freeOpen O))).homotopyEquivalences_mapHomologicalComplex_map _
        ((CochainComplex.IsKInjective.quasiIso_iff g).mp inferInstance)
  have huL (q : ℕ) (α : Fin (q+1) → Fin m) :
      QuasiIso ((represented (opensInter U α)).map i) := by
    have : QuasiIso ((represented (opensInter U α)).map g) := hgSections _
    have : QuasiIso (((represented (opensInter U α)).map i) ≫
        ((represented (opensInter U α)).map g)) := by
      rw [← Functor.map_comp, hfg]
      exact hu q α
    exact quasiIso_of_comp_right ((represented (opensInter U α)).map i)
      ((represented (opensInter U α)).map g)
  have hold := coveredClass_coefficient_of_square i f (𝟙 J) g
    (by simpa only [Category.id_comp] using hfg) U W h hw huL hu n x
  rw [coefficient_total_id, KChainMap.mapH_id] at hold
  change coveredClass I f U W h hw hu n x =
    coveredClass L i U W h hw huL n x ≫ (DerivedCategory.Q.map (𝟙 J))⟦n⟧' at hold
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id] at hold
  have hnew := coveredClass_coefficient_of_square i f' a g' hag U W h hw huL hu' n x
  exact hnew.trans (congrArg (fun z => z ≫ (DerivedCategory.Q.map a)⟦n⟧') hold.symm)

end CycleQ2CechModel

#print axioms CycleQ2CechModel.coveredClass_coefficient
