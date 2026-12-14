import HodgeComputer.Constructions.CechDeRham.Core
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Embedding.IsSupported
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Category.Grp.Zero
import Proposal.GenericFreeOpenCech
import Proposal.GeometricCechSectionComparison
import Proposal.GeometricInjectiveTupleRows
import HodgeComputer.Constructions.CechDeRham.Complex
import Proposal.GeometricSupportedHypercohomology

/-!
# Restriction in the comparison between Čech and derived cohomology

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

/-!
## Comparison with homology of sheaf sections

Degreewise evaluation and signed degree padding compare the finite-cover complex with homology in the derived category.
-/

section

section
noncomputable section
open CategoryTheory HodgeComputer.CechDeRham
namespace CycleQ2CechModel
universe u v
variable {k : Type u} [CommRing k]

def model (C : KComplex.{u,v} k) : CochainComplex (ModuleCat.{v} k) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of k (C.obj n))
    (fun n => ModuleCat.ofHom (C.d n)) (fun n => ModuleCat.hom_ext (C.d_comp_d n))

theorem model_d (C : KComplex.{u,v} k) {i j : ℤ} (h : i + 1 = j) :
    (model C).d i j = ModuleCat.ofHom (C.dEq h) := by
  subst j
  exact CochainComplex.of_d (fun n => ModuleCat.of k (C.obj n)) (fun n => ModuleCat.ofHom (C.d n)) i

def modelMap {C D : KComplex.{u,v} k} (f : KChainMap C D) : model C ⟶ model D :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (f.f n)) (fun n => by
    rw [model_d _ rfl, model_d _ rfl]
    exact ModuleCat.hom_ext (f.comm n))

def sequence (C : KComplex.{u,v} k) (n : ℤ) : ShortComplex (ModuleCat.{v} k) :=
  ShortComplex.mk (ModuleCat.ofHom (C.dEq (sub_add_cancel n 1)))
    (ModuleCat.ofHom (C.d n))
    (by ext x; exact C.d_dEq _ x)

def sequenceIso (C : KComplex.{u,v} k) (n : ℤ) :
    (model C).sc' (n-1) n (n+1) ≅ sequence C n :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by change 𝟙 _ ≫ ModuleCat.ofHom _ = (model C).d _ _ ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id, model_d _ (sub_add_cancel n 1)])
    (by change 𝟙 _ ≫ ModuleCat.ofHom _ = (model C).d _ _ ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id, model_d _ rfl]; rfl)

private theorem boundaries_eq (C : KComplex.{u,v} k) (n : ℤ) :
    LinearMap.range (sequence C n).moduleCatToCycles = C.boundariesInCycles n := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y,rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

def homologyIso (C : KComplex.{u,v} k) (n : ℤ) :
    (model C).homology n ≅ ModuleCat.of k (C.H n) :=
  (model C).homologyIsoSc' (n-1) n (n+1) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (sequenceIso C n) ≪≫ (sequence C n).moduleCatHomologyIso ≪≫
    (Submodule.quotEquivOfEq _ _ (boundaries_eq C n)).toModuleIso

def cyclesIso (C : KComplex.{u,v} k) (n : ℤ) :
    (model C).cycles n ≅ ModuleCat.of k (C.cycles n) :=
  (model C).cyclesIsoSc' (n-1) n (n+1) (by simp) (by simp) ≪≫
    ShortComplex.cyclesMapIso (sequenceIso C n) ≪≫ (sequence C n).moduleCatCyclesIso

@[reassoc] theorem cyclesIso_val (C : KComplex.{u,v} k) (n : ℤ) :
    (cyclesIso C n).hom ≫ ModuleCat.ofHom (C.cycles n).subtype = (model C).iCycles n := by
  let e := (model C).cyclesIsoSc' (n-1) n (n+1) (by simp) (by simp)
  let h := (sequenceIso C n).hom
  change (e.hom ≫ ShortComplex.cyclesMap h ≫ (sequence C n).moduleCatCyclesIso.hom) ≫
    (sequence C n).moduleCatLeftHomologyData.i = _
  rw [Category.assoc, Category.assoc, (sequence C n).moduleCatCyclesIso_hom_i,
    ShortComplex.cyclesMap_i]
  change _ ≫ _ ≫ 𝟙 _ = _
  erw [Category.comp_id]
  exact (model C).cyclesIsoSc'_hom_iCycles (n-1) n (n+1) _ _

@[reassoc] theorem homologyIso_π (C : KComplex.{u,v} k) (n : ℤ) :
    (model C).homologyπ n ≫ (homologyIso C n).hom =
      (cyclesIso C n).hom ≫ ModuleCat.ofHom (C.boundariesInCycles n).mkQ := by
  let h := (sequenceIso C n).hom
  let isoH := (model C).homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)
  let isoZ := (model C).cyclesIsoSc' (n-1) n (n+1) (by simp) (by simp)
  change _ ≫ isoH.hom ≫ ShortComplex.homologyMap h ≫ (sequence C n).moduleCatHomologyIso.hom ≫ _ =
    (isoZ.hom ≫ ShortComplex.cyclesMap h ≫ (sequence C n).moduleCatCyclesIso.hom) ≫ _
  dsimp only [isoH, isoZ]
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc, ShortComplex.homologyπ_naturality_assoc,
    ShortComplex.π_moduleCatCyclesIso_hom_assoc]
  rfl

theorem homologyIso_natural {C D : KComplex.{u,v} k} (f : KChainMap C D) (n : ℤ) :
    HomologicalComplex.homologyMap (modelMap f) n ≫ (homologyIso D n).hom =
      (homologyIso C n).hom ≫ ModuleCat.ofHom (f.mapH n) := by
  rw [← cancel_epi ((model C).homologyπ n), HomologicalComplex.homologyπ_naturality_assoc,
    homologyIso_π, homologyIso_π_assoc]
  ext x
  change (D.boundariesInCycles n).mkQ _ = f.mapH n ((C.boundariesInCycles n).mkQ _)
  change (D.boundariesInCycles n).mkQ _ = (D.boundariesInCycles n).mkQ _
  apply congrArg ((D.boundariesInCycles n).mkQ)
  apply Subtype.ext
  have h := HomologicalComplex.cyclesMap_i (modelMap f) n
  rw [← cyclesIso_val D n, ← cyclesIso_val C n] at h
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x

end CycleQ2CechModel
end
end

section
noncomputable section
open CategoryTheory HodgeComputer.CechDeRham HomologicalComplex
namespace CycleQ2CechModel
universe v
abbrev forgetInt := forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}
abbrev forgetIntComplex := (forgetInt.{v}).mapHomologicalComplex (.up ℤ)

def ofAb (A : CochainComplex AddCommGrpCat.{v} ℤ) : KComplex.{0,v} ℤ where
  obj n := A.X n
  d n := (A.d n (n+1)).hom.toIntLinearMap
  d_comp_d n := by
    ext x
    exact ConcreteCategory.congr_hom (A.d_comp_d n (n+1) (n+1+1)) x

def ofAbMap {A B : CochainComplex AddCommGrpCat.{v} ℤ} (g : A ⟶ B) :
    KChainMap (ofAb A) (ofAb B) where
  f n := (g.f n).hom.toIntLinearMap
  comm n := by
    ext x
    exact ConcreteCategory.congr_hom (g.comm n (n+1)) x

def ofAbIso (A : CochainComplex AddCommGrpCat.{v} ℤ) :
    forgetIntComplex.obj (model (ofAb A)) ≅ A :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro n m h
    obtain rfl := h
    change 𝟙 _ ≫ A.d n (n+1) = (forgetInt).map ((model (ofAb A)).d n (n+1)) ≫ 𝟙 _
    rw [model_d _ rfl, Category.id_comp, Category.comp_id]
    rfl)

theorem ofAbIso_natural {A B : CochainComplex AddCommGrpCat.{v} ℤ} (g : A ⟶ B) :
    forgetIntComplex.map (modelMap (ofAbMap g)) ≫ (ofAbIso B).hom = (ofAbIso A).hom ≫ g := by
  ext n x
  rfl

private def forgetH (C : CochainComplex (ModuleCat.{v} ℤ) ℤ) (n : ℤ) :
    (forgetIntComplex.obj C).homology n ≅ forgetInt.obj (C.homology n) :=
  (C.sc n).mapHomologyIso forgetInt

@[reassoc] private theorem forgetH_natural {C D : CochainComplex (ModuleCat.{v} ℤ) ℤ} (f : C ⟶ D) (n : ℤ) :
    homologyMap (forgetIntComplex.map f) n ≫ (forgetH D n).hom =
      (forgetH C n).hom ≫ forgetInt.map (homologyMap f n) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map f) forgetInt

def ofAbHomologyIso (A : CochainComplex AddCommGrpCat.{v} ℤ) (n : ℤ) :
    A.homology n ≅ AddCommGrpCat.of ((ofAb A).H n) :=
  (homologyFunctor _ _ n).mapIso (ofAbIso A).symm ≪≫
    forgetH (model (ofAb A)) n ≪≫ forgetInt.mapIso (homologyIso (ofAb A) n)

theorem ofAbHomologyIso_natural {A B : CochainComplex AddCommGrpCat.{v} ℤ} (g : A ⟶ B) (n : ℤ) :
    homologyMap g n ≫ (ofAbHomologyIso B n).hom =
      (ofAbHomologyIso A n).hom ≫ AddCommGrpCat.ofHom ((ofAbMap g).mapH n).toAddMonoidHom := by
  have hr := ofAbIso_natural g
  have hh : g ≫ (ofAbIso B).inv =
      (ofAbIso A).inv ≫ forgetIntComplex.map (modelMap (ofAbMap g)) := by
    rw [← cancel_mono (ofAbIso B).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, hr, Iso.inv_hom_id_assoc]
  have he := congrArg (fun t => homologyMap t n) hh
  rw [homologyMap_comp, homologyMap_comp] at he
  change homologyMap g n ≫ homologyMap _ n ≫ _ ≫ _ = (homologyMap _ n ≫ _ ≫ _) ≫ _
  simp only [Iso.symm_hom, Functor.mapIso_hom]
  erw [← Category.assoc, he, Category.assoc, forgetH_natural_assoc]
  have hx := congrArg (fun t => forgetInt.map t) (homologyIso_natural (ofAbMap g) n)
  rw [Functor.map_comp, Functor.map_comp] at hx
  simp only [Category.assoc]
  exact congrArg (fun t => _ ≫ _ ≫ t) hx

end CycleQ2CechModel
end
end

section
noncomputable section
open CategoryTheory HodgeComputer.CechDeRham HomologicalComplex
namespace CycleQ2CechModel
universe v
variable (A : CochainComplex AddCommGrpCat.{v} ℤ)

def padded : KComplex.{0,v} ℤ :=
  KComplex.ofNat (fun n : ℕ => A.X (.ofNat n))
    (fun n => (A.d (.ofNat n) (.ofNat (n+1))).hom.toIntLinearMap)
    (fun _ => LinearMap.ext fun x => ConcreteCategory.congr_hom (A.d_comp_d _ _ _) x)

def inclusion : KChainMap (padded A) (ofAb A) where
  f
    | .ofNat _ => LinearMap.id
    | .negSucc _ => 0
  comm
    | .ofNat _ => rfl
    | .negSucc 0 => LinearMap.ext fun _ => by exact map_zero _
    | .negSucc (_+1) => LinearMap.ext fun _ => by exact map_zero _

private theorem zeroNeg [A.IsStrictlyGE 0] (a : ℕ) : Subsingleton (A.X (.negSucc a)) :=
  AddCommGrpCat.isZero_iff_subsingleton.mp (A.isZero_of_isStrictlyGE 0 _ (by omega))

private def retraction [A.IsStrictlyGE 0] : KChainMap (ofAb A) (padded A) where
  f
    | .ofNat _ => LinearMap.id
    | .negSucc _ => 0
  comm
    | .ofNat _ => rfl
    | .negSucc 0 => by
        ext x
        have hx : x = 0 := (zeroNeg A 0).elim x 0
        rw [hx, map_zero, map_zero]
    | .negSucc (_+1) => LinearMap.ext fun _ => @Subsingleton.elim PUnit _ _ _

theorem inclusion_isQuasiIso [A.IsStrictlyGE 0] : (inclusion A).IsQuasiIso := by
  have left : (retraction A).comp (inclusion A) = KChainMap.id _ := by
    apply KChainMap.ext
    rintro (n|n)
    · rfl
    · ext x
      exact @Subsingleton.elim PUnit _ _ _
  have right : (inclusion A).comp (retraction A) = KChainMap.id _ := by
    apply KChainMap.ext
    rintro (n|n)
    · rfl
    · ext x
      exact (zeroNeg A n).elim _ _
  intro n
  refine Function.bijective_iff_has_inverse.mpr ⟨(retraction A).mapH n, ?_, ?_⟩
  · intro x
    have h := congrArg (fun t => KChainMap.mapH t n) left
    rw [KChainMap.mapH_comp, KChainMap.mapH_id] at h
    exact congr($h x)
  · intro x
    have h := congrArg (fun t => KChainMap.mapH t n) right
    rw [KChainMap.mapH_comp, KChainMap.mapH_id] at h
    exact congr($h x)

variable {A} {B : CochainComplex AddCommGrpCat.{v} ℤ}

def paddedMap (g : A ⟶ B) : KChainMap (padded A) (padded B) where
  f
    | .ofNat p => (g.f p).hom.toIntLinearMap
    | .negSucc _ => 0
  comm
    | .ofNat _ => LinearMap.ext fun x => ConcreteCategory.congr_hom (g.comm _ _) x
    | .negSucc 0 => LinearMap.ext fun _ => (map_zero _).symm
    | .negSucc (_+1) => LinearMap.ext fun _ => @Subsingleton.elim PUnit _ _ _

theorem inclusion_natural (g : A ⟶ B) :
    (inclusion B).comp (paddedMap g) = (ofAbMap g).comp (inclusion A) := by
  apply KChainMap.ext
  rintro (n|n)
  · rfl
  · ext x
    exact (map_zero _).symm

/-- The actual additive cohomology of a nonnegative category-valued complex,
computed by the shared concrete model. -/
def paddedH (A : CochainComplex AddCommGrpCat.{v} ℤ) [A.IsStrictlyGE 0] (n : ℤ) :
    (padded A).H n ≃+ A.homology n :=
  (AddEquiv.ofBijective ((inclusion A).mapH n).toAddMonoidHom (inclusion_isQuasiIso A n)).trans
    (ofAbHomologyIso A n).addCommGroupIsoToAddEquiv.symm

theorem paddedH_natural (g : A ⟶ B) [A.IsStrictlyGE 0] [B.IsStrictlyGE 0]
    (n : ℤ) (x : (padded A).H n) :
    paddedH B n ((paddedMap g).mapH n x) = homologyMap g n (paddedH A n x) := by
  apply (ofAbHomologyIso B n).addCommGroupIsoToAddEquiv.injective
  have cancel (J : CochainComplex AddCommGrpCat.{v} ℤ) [J.IsStrictlyGE 0] (z : (padded J).H n) :
      (ofAbHomologyIso J n).hom (paddedH J n z) = (inclusion J).mapH n z := by
    exact (ofAbHomologyIso J n).addCommGroupIsoToAddEquiv.apply_symm_apply _
  change (ofAbHomologyIso B n).hom _ = (ofAbHomologyIso B n).hom _
  have h := ConcreteCategory.congr_hom (ofAbHomologyIso_natural g n) (paddedH A n x)
  change (ofAbHomologyIso B n).hom (homologyMap g n _) =
    (ofAbMap g).mapH n ((ofAbHomologyIso A n).hom _) at h
  rw [cancel, h, cancel]
  have hn := congrArg (fun f => KChainMap.mapH f n) (inclusion_natural g)
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at hn
  exact congr($hn x)

theorem paddedMap_isQuasiIso (g : A ⟶ B) [A.IsStrictlyGE 0] [B.IsStrictlyGE 0]
    [QuasiIso g] : (paddedMap g).IsQuasiIso := by
  intro n
  let e := (paddedH A n).trans ((asIso (homologyMap g n)).addCommGroupIsoToAddEquiv.trans
    (paddedH B n).symm)
  have h (x : (padded A).H n) : e x = (paddedMap g).mapH n x := by
    apply (paddedH B n).injective
    change (paddedH B n) ((paddedH B n).symm _) = _
    rw [AddEquiv.apply_symm_apply]
    exact (paddedH_natural g n x).symm
  exact (funext h : ⇑e = ⇑((paddedMap g).mapH n)) ▸ e.bijective

end CycleQ2CechModel
end
end

section
noncomputable section
open HodgeComputer.CechDeRham

namespace CycleQ2CechModel

universe u v
variable {k : Type u} [CommRing k]
variable {A R Z A' R' Z' : KComplex.{u,v} k}

private def eqH {C D : KComplex.{u,v} k} (f : KChainMap C D) (hf : f.IsQuasiIso) (n : ℤ) :
    C.H n ≃+ D.H n :=
  AddEquiv.ofBijective (f.mapH n).toAddMonoidHom (hf n)

/-- A Čech comparison via a common resolution, using the two actual augmentations. -/
def throughResolution (into : KChainMap A Z) (aug : KChainMap R Z)
    (hi : into.IsQuasiIso) (ha : aug.IsQuasiIso) (n : ℤ) :
    A.H n ≃+ R.H n :=
  (eqH into hi n).trans (eqH aug ha n).symm

private theorem aug_through (into : KChainMap A Z) (aug : KChainMap R Z)
    (hi : into.IsQuasiIso) (ha : aug.IsQuasiIso) (n : ℤ) (x : A.H n) :
    aug.mapH n (throughResolution into aug hi ha n x) = into.mapH n x :=
  (eqH aug ha n).apply_symm_apply _

theorem throughResolution_natural (into : KChainMap A Z) (aug : KChainMap R Z)
    (into' : KChainMap A' Z') (aug' : KChainMap R' Z')
    (hi : into.IsQuasiIso) (ha : aug.IsQuasiIso) (hi' : into'.IsQuasiIso) (ha' : aug'.IsQuasiIso)
    (a : KChainMap A A') (r : KChainMap R R') (z : KChainMap Z Z')
    (iSquare : into'.comp a = z.comp into) (aSquare : aug'.comp r = z.comp aug)
    (n : ℤ) (x : A.H n) :
    throughResolution into' aug' hi' ha' n (a.mapH n x) =
      r.mapH n (throughResolution into aug hi ha n x) := by
  apply (ha' n).injective
  rw [aug_through]
  have h₁ := congrArg (fun f => KChainMap.mapH f n) iSquare
  have h₂ := congrArg (fun f => KChainMap.mapH f n) aSquare
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at h₁ h₂
  calc
    _ = z.mapH n (into.mapH n x) := congr($h₁ x)
    _ = z.mapH n (aug.mapH n (throughResolution into aug hi ha n x)) := by rw [aug_through]
    _ = _ := (congr($h₂ (throughResolution into aug hi ha n x))).symm

end CycleQ2CechModel
end
end

section
noncomputable section
namespace CycleQ2CechModel
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex
open CycleQ2InjectiveCech (freeOpenSections freeOpenSections_naturality freeOpen freeOpenMap AbSheaf)
variable {X : TopCat.{0}}
abbrev rowFunctor (U : Opens X) :=
  (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{0}).obj (op U)).mapHomologicalComplex (.up ℤ)
abbrev represented (U : Opens X) :=
  (preadditiveCoyoneda.obj (op (freeOpen U))).mapHomologicalComplex (.up ℤ)

variable (J : CochainComplex (AbSheaf X) ℤ)

def rowRestriction {U V : Opens X} (h : U ≤ V) :
    (rowFunctor V).obj J ⟶ (rowFunctor U).obj J where
  f n := (J.X n).obj.map (homOfLE h).op
  comm' i j _ := (J.d i j).hom.naturality _

private theorem section_postcomp {F G : AbSheaf X} (U : Opens X)
    (v : freeOpen U ⟶ F) (f : F ⟶ G) :
    (f.hom.app (op U)) (freeOpenSections F U v) = freeOpenSections G U (v ≫ f) := by
  change _ = CycleQ2GeometricConeCech.HZero.freeYonedaSections G.obj U
    (((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat).homEquiv _ G) (v ≫ f))
  erw [(sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat).homEquiv_naturality_right]
  rfl

def rowEvaluate (U : Opens X) : (represented U).obj J ≅ (rowFunctor U).obj J := by
  refine Hom.isoOfComponents (fun n => (freeOpenSections (J.X n) U).toAddCommGrpIso) ?_
  intro i j _
  ext x
  exact (section_postcomp U x (J.d i j)).symm

theorem rowEvaluate_coefficient {I : CochainComplex (AbSheaf X) ℤ} (f : J ⟶ I) (U : Opens X) :
    (rowEvaluate J U).hom ≫ (rowFunctor U).map f =
      (represented U).map f ≫ (rowEvaluate I U).hom := by
  ext n x
  exact section_postcomp U x (f.f n)

theorem row_map_quasiIso {I : CochainComplex (AbSheaf X) ℤ} (f : J ⟶ I) (U : Opens X)
    [QuasiIso ((represented U).map f)] : QuasiIso ((rowFunctor U).map f) := by
  have h := rowEvaluate_coefficient J f U
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (rowEvaluate J U) (rowEvaluate I U) h)).mp
    (inferInstance : QuasiIso ((represented U).map f))

end CycleQ2CechModel
end
end

end

/-!
## Sections of an injective complex on an open union

The augmentation computes global sections of a bounded-below complex of injectives and commutes with restriction.
-/

section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace HodgeComputer.CechDeRham.SectionData

variable {X : Scheme.{0}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℤ)
    [∀ n, Injective (J.X n)]

/-- The sections of an injective sheaf complex on the union compute its entire ordered Čech total. -/
theorem injective_augmentation_at {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens)
    (h : ∀ i, V i ≤ W) (hc : W ≤ ⨆ i, V i) :
    (augment (ofSheafComplex J) V W h).IsQuasiIso := by
  let U : FormalCoproduct.{0} (Opens (show TopCat from X)) := ⟨Fin m, V⟩
  apply augment_isQuasiIso
  · intro p
    exact CycleQ2InjectiveTupleRows.augmentAt_injective U (J.X (.ofNat p)) W h hc
  · intro p x hx
    exact (CycleQ2InjectiveTupleRows.augmentAt_exact U (J.X (.ofNat p)) W h hc x hx).exists
  · intro p q x hx
    exact CycleQ2RelativeCechFreeOpen.injective_exact (J.X (.ofNat p)) U q x hx

theorem injective_augmentation (V : FinAffineCover X) :
    (augment (ofSheafComplex J) V.open_ ⊤ (fun _ => le_top)).IsQuasiIso :=
  injective_augmentation_at J V.open_ ⊤ (fun _ => le_top) V.covers.ge

/-- Convert between the cohomology of sections on the union and the ordered cover. -/
def injectiveSectionsEquiv {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens)
    (h : ∀ i, V i ≤ W) (hc : W ≤ ⨆ i, V i) (n : ℤ) :
    ((ofSheafComplex J).complex W).H n ≃+ ((ofSheafComplex J).bicomplex V).tot.H n :=
  AddEquiv.ofBijective ((augment (ofSheafComplex J) V W h).mapH n).toAddMonoidHom
    (injective_augmentation_at J V W h hc n)

/-- The sections recovered from a cover class commute with restricting that class to a
refinement on a smaller union. -/
theorem recovered_restrict {m l : ℕ} (U : Fin m → X.Opens) (V : Fin l → X.Opens)
    {W W' : X.Opens} (g : W' ≤ W) (h : ∀ i, U i ≤ W) (hU : W ≤ ⨆ i, U i)
    (k : ∀ i, V i ≤ W') (hV : W' ≤ ⨆ i, V i) (ρ : Fin l → Fin m) (hρ : ∀ i, V i ≤ U (ρ i))
    (n : ℤ) (z : ((ofSheafComplex J).bicomplex U).tot.H n) :
    (injectiveSectionsEquiv J V W' k hV n).symm
        ((refinement (ofSheafComplex J) U V ρ hρ).totMap.mapH n z) =
      (restrictSections (ofSheafComplex J) g).mapH n ((injectiveSectionsEquiv J U W h hU n).symm z) := by
  let F := ofSheafComplex J
  let e := injectiveSectionsEquiv J U W h hU n
  let v := e.symm z
  apply (injectiveSectionsEquiv J V W' k hV n).injective
  rw [AddEquiv.apply_symm_apply]
  have hv : (augment F U W h).mapH n v = z := e.apply_symm_apply _
  have hh := congrArg (fun f => (KChainMap.mapH f n) v) (restrict_augment F U h V ρ hρ g k)
  change (refinement F U V ρ hρ).totMap.mapH n z =
    (augment F V W' k).mapH n ((restrictSections F g).mapH n v)
  simpa only [KChainMap.mapH_comp, LinearMap.comp_apply, hv] using hh

end HodgeComputer.CechDeRham.SectionData
end
end

/-!
## Ordinary derived sections on a finite cover

Derived cohomology represented by a free open commutes with restriction to a finer cover of a smaller open.
-/

section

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

end

/-!
## Ordinary classes and restriction in Čech de Rham cohomology

An affine comparison of complexes transports a derived class to the shared de Rham cohomology and carries vanishing on an open to the same restriction.
-/

section

section
noncomputable section

namespace CycleQ2AffineHypercohomologyComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite HomologicalComplex
open CochainComplex CycleQ2AcyclicComplexSections

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- A single injective resolution starting in degree `b` computes the sections
of each object for which the terms of the original complex are acyclic. -/
theorem exists_common_injective_sections_resolution [EnoughInjectives C]
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsStrictlyGE b] :
    ∃ (I : CochainComplex C ℤ) (f : K ⟶ I), QuasiIso f ∧
      (∀ n, Injective (I.X n)) ∧ I.IsStrictlyGE b ∧
      ∀ P : C, (∀ i, AcyclicFor P (K.X i)) → QuasiIso ((sectionComplex P).map f) := by
  let := HasDerivedCategory.standard C
  obtain ⟨L, i, hi, hqi, hL, hbound⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective K (b - 1) b
  have : L.IsGE b := by
    have hK : K.IsGE b := inferInstance
    rw [← DerivedCategory.isGE_Q_obj_iff] at hK ⊢
    exact DerivedCategory.TStructure.t.isGE_of_iso (asIso (DerivedCategory.Q.map i)) b
  have : QuasiIso (L.πTruncGE b) := (L.quasiIso_πTruncGE_iff b).mpr inferInstance
  have : Injective (L.opcycles b) :=
    L.injective_opcycles (b - 1) b (L.exactAt_of_isGE b (b - 1))
  have terms (q : ℤ) : Injective ((L.truncGE b).X q) := by
    obtain h | rfl | h := lt_trichotomy q b
    · exact (isZero_of_isStrictlyGE _ b _ h).injective
    · exact Injective.of_iso (L.truncGEXIsoOpcycles q).symm inferInstance
    · exact Injective.of_iso (L.truncGEXIso b q h).symm (hL q)
  have : L.IsKInjective := isKInjective_of_injective L (b - 1)
  have : (L.truncGE b).IsKInjective := isKInjective_of_injective _ b
  have hπ := (IsKInjective.quasiIso_iff (L.πTruncGE b)).mp inferInstance
  refine ⟨L.truncGE b, i ≫ L.πTruncGE b, inferInstance, terms, inferInstance, ?_⟩
  intro P hP
  have : QuasiIso ((sectionComplex P).map i) := sections_quasiIso P i (b - 1) hP
    (fun n j => Ext.subsingleton_of_injective P (L.X n) j)
  have : QuasiIso ((sectionComplex P).map (L.πTruncGE b)) :=
    homotopyEquivalences_le_quasiIso _ _ _ <|
      (preadditiveCoyoneda.obj (op P)).homotopyEquivalences_mapHomologicalComplex_map _ hπ
  rw [Functor.map_comp]
  infer_instance

end CycleQ2AffineHypercohomologyComparison
end
end

section
noncomputable section
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham HomologicalComplex
open HodgeComputer.CechDeRham.SectionData
open CycleQ2InjectiveCech (AbSheaf freeOpen freeOpenMap)
open CycleQ2CechModel (coveredClass coveredClass_natural represented)

namespace CycleQ2MarkedOrdinaryComparison

attribute [local instance] HasDerivedCategory.standard
variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  (s : X ⟶ Spec (CommRingCat.of K))
  {J I : CochainComplex (AbSheaf (show TopCat from X)) ℤ}
  (f : J ⟶ I) [QuasiIso f] [I.IsKInjective] [I.IsStrictlyGE 0]
  [∀ n, Injective (I.X n)] [J.IsStrictlyGE 0]
  (φ : Morphism (differentialFormsInt s) (ofSheafComplex J))
  (hφ : ∀ (U : X.Opens), IsAffineOpen U → (φ.app U).IsQuasiIso)
  (hf : ∀ (U : X.Opens), IsAffineOpen U → QuasiIso ((represented U).map f))
  {m : ℕ} (U : Fin m → X.Opens) (W : X.Opens) (h : ∀ i, U i ≤ W)
  (hw : W ≤ ⨆ i, U i) (hfaces : ∀ q (α : Fin (q+1) → Fin m), IsAffineOpen (opensInter U α))

def comparison (n : ℤ) :
    ((differentialForms s).bicomplex U).tot.H n ≃+
      ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen W) ⟶
       (DerivedCategory.Q.obj J)⟦n⟧) :=
  ((integerEquiv _ U n).symm.trans (AddEquiv.ofBijective
      ((bicomplexMap U φ).totMap.mapH n).toAddMonoidHom
      (total_isQuasiIso U φ (fun q α => hφ _ (hfaces q α)) n))).trans
    (coveredClass I f U W h hw (fun q α => hf _ (hfaces q α)) n)

omit [X.IsSeparated] in
theorem comparison_natural {l : ℕ} (V : Fin l → X.Opens) (σ : Fin l → Fin m)
    (hs : ∀ i, V i ≤ U (σ i)) (W' : X.Opens) (h' : ∀ i, V i ≤ W')
    (hw' : W' ≤ ⨆ i, V i) (hv : ∀ q (α : Fin (q+1) → Fin l), IsAffineOpen (opensInter V α))
    (g : W' ≤ W) (n : ℤ) (x : ((differentialForms s).bicomplex U).tot.H n) :
    comparison s f φ hφ hf V W' h' hw' hv n
      ((refinement (differentialForms s) U V σ hs).totMap.mapH n x) =
      (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map (freeOpenMap g) ≫
        comparison s f φ hφ hf U W h hw hfaces n x := by
  let a := (integerEquiv (differentialForms s) U n).symm x
  have hres : (integerEquiv (differentialForms s) V n).symm
      ((refinement (differentialForms s) U V σ hs).totMap.mapH n x) =
       (refinement (differentialFormsInt s) U V σ hs).totMap.mapH n a := by
    apply (integerEquiv (differentialForms s) V n).injective
    rw [AddEquiv.apply_symm_apply, restrict_integerEquiv]
    simp [a]
  have hnat := congrArg (fun l => (KChainMap.mapH l n) a) (restrict_natural U V σ hs φ)
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hnat
  change coveredClass I f V W' h' hw' (fun q α => hf _ (hv q α)) n
      ((bicomplexMap V φ).totMap.mapH n ((integerEquiv (differentialForms s) V n).symm _)) = _
  rw [hres, hnat]
  exact coveredClass_natural I f U W h hw (fun q α => hf _ (hfaces q α)) V σ hs W' h' hw'
    (fun q α => hf _ (hv q α)) g n _

variable {Y : Scheme.{0}} [Y.IsSeparated] (j : Y ⟶ X) [IsOpenImmersion j]
  (cov : Nonempty (FinAffineCover X)) (covY : Nonempty (FinAffineCover Y))

def ordinaryClass (A : FinAffineCover X) (n : ℤ)
    (γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen ⊤) ⟶
       (DerivedCategory.Q.obj J)⟦n⟧) : H_dR s cov n :=
  H_dR_equiv s cov A n ((comparison s f φ hφ hf A.open_ ⊤ (fun _ => le_top)
    (ge_of_eq A.covers) (fun _ α => A.inter_isAffine α) n).symm γ)

theorem ordinaryClass_restrict_zero (A : FinAffineCover X) (n : ℤ)
    (γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen ⊤) ⟶
       (DerivedCategory.Q.obj J)⟦n⟧)
    (hzero : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
        (freeOpenMap (show j.opensRange ≤ ⊤ from le_top)) ≫ γ = 0) :
    H_dR_pullback (f := j) (sY := s) rfl covY cov n
      (ordinaryClass s f φ hφ hf cov A n γ) = 0 := by
  obtain ⟨V, σ, hs⟩ := FinAffineCover.exists_refining_preimage covY j A
  let B := fun i => j ''ᵁ V.open_ i
  have hfB (q : ℕ) (α : Fin (q+1) → Fin V.m) : IsAffineOpen (opensInter B α) :=
    IsAffineOpen.iInf fun i => (V.isAffine (α i)).image_of_isOpenImmersion j
  let e := comparison s f φ hφ hf A.open_ ⊤ (fun _ => le_top) (ge_of_eq A.covers)
    (fun _ α => A.inter_isAffine α) n
  let x := e.symm γ
  apply open_pullback_zero (j := j) rfl V A σ cov covY hs n x
  have hB : ∀ i, B i ≤ j.opensRange := fun _ _ hy => ⟨hy.choose, hy.choose_spec.2⟩
  have hc : j.opensRange ≤ ⨆ i, B i := (image_family_covers (j := j) V).ge
  let e' := comparison s f φ hφ hf B j.opensRange hB hc hfB n
  apply e'.injective
  rw [map_zero]
  have hnat := comparison_natural s f φ hφ hf A.open_ ⊤ (fun _ => le_top) (ge_of_eq A.covers)
    (fun _ α => A.inter_isAffine α) B σ (fun i => image_le_of_preimage (hs i))
    j.opensRange hB hc hfB le_top n x
  apply hnat.trans
  change _ ≫ e (e.symm γ) = 0
  rwa [AddEquiv.apply_symm_apply]

end CycleQ2MarkedOrdinaryComparison
end
end

section
noncomputable section
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham HomologicalComplex
open HodgeComputer.CechDeRham.SectionData
open CycleQ2InjectiveCech (AbSheaf freeOpen freeOpenMap)
open CycleQ2CechModel (represented)

namespace CycleQ2MarkedOrdinaryComparison
attribute [local instance] HasExt.standard HasDerivedCategory.standard

/-- An injective resolution with the affine section quasi-isomorphisms used by
the Čech comparison. Its resolution map fixes the comparison used to evaluate
a specified derived morphism on the finite cover and its affine refinements. -/
structure SectionResolution {X : Scheme.{0}} (J : CochainComplex (AbSheaf (show TopCat from X)) ℤ) where
  complex : CochainComplex (AbSheaf (show TopCat from X)) ℤ
  map : J ⟶ complex
  quasiIso : QuasiIso map
  terms : ∀ n, Injective (complex.X n)
  bounded : complex.IsStrictlyGE 0
  sections : ∀ P : AbSheaf (show TopCat from X),
    (∀ i, CycleQ2AcyclicComplexSections.AcyclicFor P (J.X i)) →
    QuasiIso ((CycleQ2AffineHypercohomologyComparison.sectionComplex P).map map)

noncomputable def sectionResolution {X : Scheme.{0}}
    (J : CochainComplex (AbSheaf (show TopCat from X)) ℤ) [J.IsStrictlyGE 0] :
    SectionResolution (X := X) J := Classical.choice (show Nonempty (SectionResolution (X := X) J) from by
  obtain ⟨I, f, hq, hi, hb, hs⟩ :=
    CycleQ2AffineHypercohomologyComparison.exists_common_injective_sections_resolution J 0
  exact ⟨⟨I, f, hq, hi, hb, hs⟩⟩)

section
variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  (s : X ⟶ Spec (CommRingCat.of K))
  {J : CochainComplex (AbSheaf (show TopCat from X)) ℤ} [J.IsStrictlyGE 0]
  (R : SectionResolution (X := X) J)
  (φ : Morphism (differentialFormsInt s) (ofSheafComplex J))
  (hφ : ∀ (U : X.Opens), IsAffineOpen U → (φ.app U).IsQuasiIso)
  (hacyc : ∀ (U : X.Opens), IsAffineOpen U → ∀ i, CycleQ2AcyclicComplexSections.AcyclicFor (freeOpen U) (J.X i))
  (cov : Nonempty (FinAffineCover X)) (n : ℤ)

local instance : QuasiIso R.map := R.quasiIso
local instance : R.complex.IsStrictlyGE 0 := R.bounded
local instance (n : ℤ) : Injective (R.complex.X n) := R.terms n

local instance : R.complex.IsKInjective := CochainComplex.isKInjective_of_injective R.complex 0

/-- The actual affine section map, resolved and evaluated on the chosen finite cover. -/
def resolvedEquiv : H_dR s cov n ≃+
    ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen ⊤) ⟶
      (DerivedCategory.Q.obj J)⟦n⟧) :=
  let A := Classical.choice cov
  (H_dR_equiv s cov A n).symm.toAddEquiv.trans
    (comparison s R.map φ hφ (fun U hU => R.sections (freeOpen U) (hacyc U hU))
      A.open_ ⊤ (fun _ => le_top) A.covers.ge (fun _ α => A.inter_isAffine α) n)

/-- Intersect the chosen finite cover with an affine chart and restrict its representative. -/
def restrictToAffine (W : X.affineOpens) (x : H_dR s cov n) :
    ((differentialForms s).bicomplex (fun a => (Classical.choice cov).open_ a ⊓ W.1)).tot.H n :=
  let A := Classical.choice cov
  (refinement (differentialForms s) A.open_ (fun a => A.open_ a ⊓ W.1) id
    (fun _ => inf_le_left)).totMap.mapH n ((H_dR_equiv s cov A n).symm x)

/-- Evaluate a class on the refinement of the chosen cover by the affine chart. -/
def affineEquiv (W : X.affineOpens) :
    ((differentialForms s).bicomplex (fun a => (Classical.choice cov).open_ a ⊓ W.1)).tot.H n ≃+
      ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen W.1) ⟶
        (DerivedCategory.Q.obj J)⟦n⟧) :=
  let A := Classical.choice cov
  comparison s R.map φ hφ (fun U hU => R.sections (freeOpen U) (hacyc U hU))
    (fun a => A.open_ a ⊓ W.1) W.1 (fun _ => inf_le_right)
    (by rw [← iSup_inf_eq, A.covers, top_inf_eq])
    (fun _ α => IsAffineOpen.iInf (fun a => (A.isAffine (α a)).inf W.2)) n

theorem affineEquiv_restrictToAffine (W : X.affineOpens) (x : H_dR s cov n) :
    affineEquiv s R φ hφ hacyc cov n W (restrictToAffine s cov n W x) =
      (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
        (freeOpenMap (show W.1 ≤ ⊤ from le_top)) ≫ resolvedEquiv s R φ hφ hacyc cov n x :=
  let A := Classical.choice cov
  comparison_natural s R.map φ hφ (fun U hU => R.sections (freeOpen U) (hacyc U hU))
    A.open_ ⊤ (fun _ => le_top) A.covers.ge (fun _ α => A.inter_isAffine α)
    (fun a => A.open_ a ⊓ W.1) id (fun _ => inf_le_left) W.1 (fun _ => inf_le_right)
    (by rw [← iSup_inf_eq, A.covers, top_inf_eq])
    (fun _ α => IsAffineOpen.iInf (fun a => (A.isAffine (α a)).inf W.2)) le_top n _

theorem resolvedEquiv_restrict_zero {Y : Scheme.{0}} [Y.IsSeparated] (j : Y ⟶ X)
    [IsOpenImmersion j] (covY : Nonempty (FinAffineCover Y))
    (γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen ⊤) ⟶
      (DerivedCategory.Q.obj J)⟦n⟧)
    (hzero : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
      (freeOpenMap (show j.opensRange ≤ ⊤ from le_top)) ≫ γ = 0) :
    H_dR_pullback (f := j) (sY := s) rfl covY cov n
      ((resolvedEquiv s R φ hφ hacyc cov n).symm γ) = 0 :=
  ordinaryClass_restrict_zero s R.map φ hφ (fun U hU => R.sections (freeOpen U) (hacyc U hU))
    j cov covY (Classical.choice cov) n γ hzero
end

/-- Transport a derived class and its vanishing on every open along a single ordinary
comparison for the whole scheme. All acyclicity hypotheses are termwise on affine opens. -/
theorem exists_comparison_restrict_zero {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K))
    (J : CochainComplex (AbSheaf (show TopCat from X)) ℤ) [J.IsStrictlyGE 0]
    (φ : Morphism (differentialFormsInt s) (ofSheafComplex J))
    (hφ : ∀ (U : X.Opens), IsAffineOpen U → (φ.app U).IsQuasiIso)
    (hacyc : ∀ (U : X.Opens), IsAffineOpen U → ∀ i, CycleQ2AcyclicComplexSections.AcyclicFor (freeOpen U) (J.X i))
    (cov : Nonempty (FinAffineCover X)) (n : ℤ) :
    ∃ e : H_dR s cov n ≃+
        ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen ⊤) ⟶
          (DerivedCategory.Q.obj J)⟦n⟧),
      ∀ (Y : Scheme.{0}) (_ : Y.IsSeparated) (j : Y ⟶ X) (_ : IsOpenImmersion j)
        (covY : Nonempty (FinAffineCover Y)) γ,
        (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
          (freeOpenMap (show j.opensRange ≤ ⊤ from le_top)) ≫ γ = 0 →
        H_dR_pullback (f := j) (sY := s) rfl covY cov n (e.symm γ) = 0 := by
  let R := sectionResolution J
  exact ⟨resolvedEquiv s R φ hφ hacyc cov n, fun _ _ j _ covY γ hzero =>
    resolvedEquiv_restrict_zero s R φ hφ hacyc cov n j covY γ hzero⟩

end CycleQ2MarkedOrdinaryComparison
end
end

end
