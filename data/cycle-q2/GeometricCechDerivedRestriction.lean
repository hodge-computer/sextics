import Proposal.GeometricSupportedHypercohomology
import Proposal.GeometricCechDerivedRows
import Proposal.GeometricCechSectionComparison
import Proposal.GeometricInjectiveCoverSections

/-!
# Ordinary derived sections on a finite cover

Derived cohomology represented by a free open commutes with restriction to a finer cover of a smaller open.

Prepared for fqlx with OpenAI ChatGPT assistance.
-/

section
noncomputable section

universe u v w
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open CochainComplex HomComplex
namespace CycleQ2KInjectiveSections
variable {C : Type u} [Category.{v} C] [Abelian C] {P P' : C} (I : CochainComplex C ℤ)

def precompSections (g : P' ⟶ P) : sections P I ⟶ sections P' I where
  f j := (preadditiveCoyoneda.map g.op).app (I.X j)
  comm' i j _ := ((preadditiveCoyoneda.map g.op).naturality (I.d i j)).symm

/-- The resolution map commutes with the pullback of sections along one fixed map. -/
theorem precompSections_naturality {J : CochainComplex C ℤ} (i : I ⟶ J) (g : P' ⟶ P) :
    precompSections I g ≫ (CycleQ2AffineHypercohomologyComparison.sectionComplex P').map i =
      (CycleQ2AffineHypercohomologyComparison.sectionComplex P).map i ≫ precompSections J g := by
  ext n x
  change (g ≫ (x : P ⟶ I.X n)) ≫ i.f n = g ≫ (x : P ⟶ I.X n) ≫ i.f n
  exact Category.assoc _ _ _

private def representative (n : ℤ) (x : (sections P I).cycles n) :
    Cocycle ((CochainComplex.singleFunctor C 0).obj P) I n :=
  (HomComplex.leftHomologyData _ I n).cyclesIso.hom
    (cyclesMap (sectionsIso P I).hom n x)

private lemma representative_coe (n : ℤ) (x : (sections P I).cycles n) :
    (representative I n x).1 = Cochain.fromSingleMk ((sections P I).iCycles n x) (zero_add n) := by
  let h := HomComplex.leftHomologyData ((CochainComplex.singleFunctor C 0).obj P) I n
  let y := cyclesMap (sectionsIso P I).hom n x
  exact (ConcreteCategory.congr_hom h.cyclesIso_hom_comp_i y).trans
    (ConcreteCategory.congr_hom (cyclesMap_i (sectionsIso P I).hom n) x)

private lemma representative_precomp (n : ℤ) (g : P' ⟶ P) (x : (sections P I).cycles n) :
    representative I n (cyclesMap (precompSections I g) n x) =
      (representative I n x).precomp ((CochainComplex.singleFunctor C 0).map g) := by
  apply Subtype.ext
  have h : (sections P' I).iCycles n (cyclesMap (precompSections I g) n x) =
      g ≫ (sections P I).iCycles n x :=
    ConcreteCategory.congr_hom (cyclesMap_i (precompSections I g) n) x
  rw [representative_coe, h]
  exact (Cochain.fromSingleMk_precomp (K := I) g ((sections P I).iCycles n x) (zero_add n)).trans
    (congrArg (fun a => (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map g)).comp a (zero_add n))
      (representative_coe I n x).symm)

variable [HasDerivedCategory.{w} C] [I.IsKInjective]

private lemma derivedSectionsEquiv_π (n : ℤ) (x : (sections P I).cycles n) :
    derivedSectionsEquiv P I n ((sections P I).homologyπ n x) =
      classEquiv P I n (CohomologyClass.mk (representative I n x)) := by
  let h := HomComplex.leftHomologyData ((CochainComplex.singleFunctor C 0).obj P) I n
  apply (classEquiv P I n).congr_arg
  change h.homologyIso.hom (homologyMap (sectionsIso P I).hom n ((sections P I).homologyπ n x)) = _
  have e := ConcreteCategory.congr_hom (homologyπ_naturality (sectionsIso P I).hom n) x
  rw [show homologyMap (sectionsIso P I).hom n ((sections P I).homologyπ n x) = _ from e]
  exact ConcreteCategory.congr_hom h.homologyπ_comp_homologyIso_hom
    (cyclesMap (sectionsIso P I).hom n x)

private lemma classEquiv_precomp (n : ℤ) (g : P' ⟶ P)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj P) I n) :
    classEquiv P' I n (CohomologyClass.mk (z.precomp ((CochainComplex.singleFunctor C 0).map g))) =
      (DerivedCategory.singleFunctor C 0).map g ≫ classEquiv P I n (CohomologyClass.mk z) := by
  let f := (CochainComplex.singleFunctor C 0).map g
  let Qh := DerivedCategory.Qh (C := C)
  let T := HomotopyCategory.quotient C (.up ℤ)
  let a := DerivedCategory.quotientCompQhIso C
  let b := a.app (I⟦n⟧) ≪≫ (DerivedCategory.Q.commShiftIso n).app I
  change a.inv.app _ ≫ Qh.map (T.map (Cocycle.equivHomShift.symm (z.precomp f))) ≫ b.hom =
    DerivedCategory.Q.map f ≫ a.inv.app _ ≫ Qh.map (T.map (Cocycle.equivHomShift.symm z)) ≫ b.hom
  rw [Cocycle.equivHomShift_symm_precomp, T.map_comp, Qh.map_comp, Category.assoc,
    DerivedCategory.quotientCompQhIso_inv_naturality_assoc]

/-- Restricting sections by precomposition induces the actual derived morphism from the
corresponding single complex. -/
theorem derivedSectionsEquiv_precomp (g : P' ⟶ P) (n : ℤ) (x : (sections P I).homology n) :
    derivedSectionsEquiv P' I n (homologyMap (precompSections I g) n x) =
      (DerivedCategory.singleFunctor C 0).map g ≫ derivedSectionsEquiv P I n x := by
  obtain ⟨y, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((sections P I).homologyπ n)).mp inferInstance x
  have h : homologyMap (precompSections I g) n ((sections P I).homologyπ n y) =
      (sections P' I).homologyπ n (cyclesMap (precompSections I g) n y) :=
    ConcreteCategory.congr_hom (homologyπ_naturality (precompSections I g) n) y
  rw [h, derivedSectionsEquiv_π, derivedSectionsEquiv_π, representative_precomp, classEquiv_precomp]

/-- Evaluate the section complex of one fixed replacement in the derived category of
the original complex. The same replacement is used for every represented open. -/
def resolvedClassEquiv {K : CochainComplex C ℤ} (f : K ⟶ I) [QuasiIso f] (P : C) (n : ℤ) :
    (sections P I).homology n ≃+
      ((DerivedCategory.singleFunctor C 0).obj P ⟶ (DerivedCategory.Q.obj K)⟦n⟧) := by
  let e := (CategoryTheory.shiftFunctor (DerivedCategory C) n).mapIso
    (asIso (DerivedCategory.Q.map f)).symm
  let post : ((DerivedCategory.singleFunctor C 0).obj P ⟶ (DerivedCategory.Q.obj I)⟦n⟧) ≃+
      ((DerivedCategory.singleFunctor C 0).obj P ⟶ (DerivedCategory.Q.obj K)⟦n⟧) :=
    { Iso.homCongr (Iso.refl _) e with
      map_add' x y := by simp [Iso.homCongr] }
  exact (derivedSectionsEquiv P I n).trans post

theorem resolvedClassEquiv_precomp {K : CochainComplex C ℤ} (f : K ⟶ I) [QuasiIso f]
    (g : P' ⟶ P) (n : ℤ) (x : (sections P I).homology n) :
    resolvedClassEquiv I f P' n (homologyMap (precompSections I g) n x) =
      (DerivedCategory.singleFunctor C 0).map g ≫ resolvedClassEquiv I f P n x := by
  change 𝟙 _ ≫ derivedSectionsEquiv P' I n _ ≫ _ =
    _ ≫ 𝟙 _ ≫ derivedSectionsEquiv P I n x ≫ _
  rw [derivedSectionsEquiv_precomp, Category.id_comp, Category.id_comp, Category.assoc]

end CycleQ2KInjectiveSections
end
end

section
noncomputable section
namespace CycleQ2CechModel
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex
open CycleQ2InjectiveCech (freeOpenSections freeOpenSections_naturality freeOpen freeOpenMap AbSheaf)
open CycleQ2KInjectiveSections
attribute [local instance] HasDerivedCategory.standard
variable {X : TopCat.{0}} {J : CochainComplex (AbSheaf X) ℤ}
    (I : CochainComplex (AbSheaf X) ℤ) (f : J ⟶ I) [QuasiIso f] [I.IsKInjective] [I.IsStrictlyGE 0]

omit [I.IsKInjective] [I.IsStrictlyGE 0] in
private theorem eval_res {U V : Opens X} (h : U ≤ V) :
    (rowEvaluate I V).hom ≫ rowRestriction I h =
      precompSections I (freeOpenMap h) ≫ (rowEvaluate I U).hom := by
  ext n x
  exact (freeOpenSections_naturality (I.X n) h x).symm

omit [I.IsKInjective] [I.IsStrictlyGE 0] in
private theorem eval_res_inv {U V : Opens X} (h : U ≤ V) :
    rowRestriction I h ≫ (rowEvaluate I U).inv =
      (rowEvaluate I V).inv ≫ precompSections I (freeOpenMap h) := by
  rw [← cancel_epi (rowEvaluate I V).hom, ← Category.assoc, eval_res,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

def rowDerived (U : Opens X) (n : ℤ) :
    (padded ((rowFunctor U).obj I)).H n ≃+
     ((DerivedCategory.singleFunctor (AbSheaf X) 0).obj (freeOpen U) ⟶
       (DerivedCategory.Q.obj J)⟦n⟧) :=
  ((paddedH _ n).trans
    ((homologyFunctor _ _ n).mapIso (rowEvaluate I U).symm).addCommGroupIsoToAddEquiv).trans
      (resolvedClassEquiv I f _ n)

theorem rowDerived_natural {U V : Opens X} (h : U ≤ V) (n : ℤ)
    (x : (padded ((rowFunctor V).obj I)).H n) :
    rowDerived I f U n ((paddedMap (rowRestriction I h)).mapH n x) =
      (DerivedCategory.singleFunctor (AbSheaf X) 0).map (freeOpenMap h) ≫ rowDerived I f V n x := by
  let ξ := paddedH ((rowFunctor V).obj I) n x
  let φ := homologyMap (rowEvaluate I U).inv n
  let ψ := homologyMap (rowEvaluate I V).inv n
  have comm := congrArg (fun t => homologyMap t n) (eval_res_inv I h)
  rw [homologyMap_comp,homologyMap_comp] at comm
  have hc := ConcreteCategory.congr_hom comm ξ
  change resolvedClassEquiv I f _ n (φ (paddedH ((rowFunctor U).obj I) n _)) = _
  rw [paddedH_natural]
  change resolvedClassEquiv I f _ n (φ (homologyMap (rowRestriction I h) n ξ)) = _
  change φ (homologyMap (rowRestriction I h) n ξ) = homologyMap (precompSections I (freeOpenMap h)) n (ψ ξ) at hc
  rw [hc, resolvedClassEquiv_precomp]
  rfl

end CycleQ2CechModel
end
end

section
noncomputable section
namespace CycleQ2CechModel
open HodgeComputer.CechDeRham CategoryTheory Opposite AlgebraicGeometry HomologicalComplex
open CycleQ2InjectiveCech (freeOpen AbSheaf)
variable {X : Scheme.{0}} {J I : CochainComplex (AbSheaf (show TopCat from X)) ℤ}

def coefficientRows (f : J ⟶ I) :
    SectionData.Morphism (SectionData.ofSheafComplex J) (SectionData.ofSheafComplex I) where
  app U := paddedMap ((rowFunctor U).map f)
  natural {_U _V} h p x := ((f.f (Int.ofNat p)).hom.naturality_apply (homOfLE h).op x).symm

theorem coefficientRows_qis (f : J ⟶ I) [J.IsStrictlyGE 0] [I.IsStrictlyGE 0]
    (U : X.Opens) (hf : QuasiIso ((represented U).map f)) :
    ((coefficientRows f).app U).IsQuasiIso := by
  let : QuasiIso ((rowFunctor U).map f) := row_map_quasiIso J f U
  exact paddedMap_isQuasiIso _

end CycleQ2CechModel
end
end

section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomologicalComplex
open HodgeComputer.CechDeRham HodgeComputer.CechDeRham.SectionData
open CycleQ2InjectiveCech (AbSheaf freeOpen freeOpenMap)
namespace CycleQ2CechModel
attribute [local instance] HasDerivedCategory.standard
variable {X : Scheme.{0}} {J : CochainComplex (AbSheaf (show TopCat from X)) ℤ}
    (I : CochainComplex (AbSheaf (show TopCat from X)) ℤ) (f : J ⟶ I)
    [QuasiIso f] [I.IsKInjective] [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)] [J.IsStrictlyGE 0]
    {m : ℕ} (U : Fin m → X.Opens) (W : X.Opens) (h : ∀ i, U i ≤ W) (hw : W ≤ ⨆ i, U i)
    (hu : ∀ q (α : Fin (q+1) → Fin m), QuasiIso ((represented (opensInter U α)).map f))

include hu in
omit [QuasiIso f] [I.IsKInjective] [∀ n, Injective (I.X n)] in
private theorem resolution_total_qis :
    (bicomplexMap U (coefficientRows f)).totMap.IsQuasiIso :=
  total_isQuasiIso U _ (fun q α => coefficientRows_qis f _ (hu q α))

/-- Ordered Čech cohomology on this family computes the ordinary derived sections
of the original sheaf complex on its union. Both sides use one resolution on X. -/
def coveredClass (n : ℤ) :
    ((ofSheafComplex J).bicomplex U).tot.H n ≃+
      ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen W) ⟶
       (DerivedCategory.Q.obj J)⟦n⟧) :=
  (throughResolution (bicomplexMap U (coefficientRows f)).totMap
    (augment (ofSheafComplex I) U W h)
    (resolution_total_qis I f U hu) (injective_augmentation_at I U W h hw) n).trans
      (rowDerived I f W n)

theorem refine_square {k : Type} [CommRing k] {F G : SectionData k X}
    (φ : Morphism F G) {l : ℕ} (V : Fin l → X.Opens) (σ : Fin l → Fin m)
    (hs : ∀ i, V i ≤ U (σ i)) :
    (bicomplexMap V φ).totMap.comp (refinement F U V σ hs).totMap =
      (refinement G U V σ hs).totMap.comp (bicomplexMap U φ).totMap := by
  apply KChainMap.ext
  rintro (n|n)
  · apply LinearMap.ext
    intro x
    funext p q hp α
    exact (φ.natural _ p (x p q hp (σ ∘ α))).symm
  · exact LinearMap.ext fun _ => rfl

theorem coveredClass_natural {l : ℕ} (V : Fin l → X.Opens) (σ : Fin l → Fin m)
    (hs : ∀ i, V i ≤ U (σ i)) (W' : X.Opens) (h' : ∀ i, V i ≤ W') (hw' : W' ≤ ⨆ i, V i)
    (hv : ∀ q (α : Fin (q+1) → Fin l), QuasiIso ((represented (opensInter V α)).map f))
    (g : W' ≤ W) (n : ℤ) (x : ((ofSheafComplex J).bicomplex U).tot.H n) :
    coveredClass I f V W' h' hw' hv n ((refinement (ofSheafComplex J) U V σ hs).totMap.mapH n x) =
      (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map (freeOpenMap g) ≫
        coveredClass I f U W h hw hu n x := by
  have he := throughResolution_natural
    (bicomplexMap U (coefficientRows f)).totMap (augment (ofSheafComplex I) U W h)
    (bicomplexMap V (coefficientRows f)).totMap (augment (ofSheafComplex I) V W' h')
    (resolution_total_qis I f U hu) (injective_augmentation_at I U W h hw)
    (resolution_total_qis I f V hv) (injective_augmentation_at I V W' h' hw')
    (refinement (ofSheafComplex J) U V σ hs).totMap (restrictSections (ofSheafComplex I) g)
    (refinement (ofSheafComplex I) U V σ hs).totMap (refine_square U _ V σ hs)
    (restrict_augment (ofSheafComplex I) U h V σ hs g h').symm n x
  apply (congrArg (rowDerived I f W' n) he).trans
  exact rowDerived_natural I f g n _

end CycleQ2CechModel
end
end
