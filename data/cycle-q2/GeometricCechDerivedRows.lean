import HodgeComputer.Constructions.CechDeRham.Core
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Embedding.IsSupported
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Category.Grp.Zero
import Proposal.GeometricMonicGenericSupport

/-!
# Comparison with homology of sheaf sections

Degreewise evaluation and signed degree padding compare the finite-cover complex with homology in the derived category.

Prepared for fqlx with OpenAI ChatGPT assistance.
-/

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
