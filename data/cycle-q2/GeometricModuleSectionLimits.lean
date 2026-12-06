import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! Evaluation of kernels and products of scheme modules, and restriction of their sections. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2SeedSectionSheafLimits

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
section ActualLimits

variable {X : Scheme.{0}}

def sectionFunctor (X : Scheme.{0}) (V : X.Opens) : X.Modules ⥤ Ab :=
  Scheme.Modules.toPresheaf X ⋙ (evaluation X.Opensᵒᵖ Ab).obj (op V)

instance (V : X.Opens) : PreservesLimits (sectionFunctor X V) := by
  dsimp only [sectionFunctor]
  haveI : PreservesLimits ((evaluation X.Opensᵒᵖ Ab).obj (op V)) :=
    evaluationPreservesLimits (op V)
  exact comp_preservesLimits (Scheme.Modules.toPresheaf X)
    ((evaluation X.Opensᵒᵖ Ab).obj (op V))

instance (V : X.Opens) : (sectionFunctor X V).Additive where
  map_add := by intros; rfl

def sectionFan {ι : Type} (M : ι → X.Modules) (V : X.Opens) :
    Fan (fun i => Γ(M i, V)) :=
  Fan.mk (AddCommGrpCat.of (∀ i, Γ(M i, V))) fun i =>
    AddCommGrpCat.ofHom
      { toFun := fun s => s i
        map_zero' := rfl
        map_add' := fun _ _ => rfl }

def sectionFanIsLimit {ι : Type} (M : ι → X.Modules) (V : X.Opens) :
    IsLimit (sectionFan M V) :=
  Fan.IsLimit.mk _
    (fun s => AddCommGrpCat.ofHom
      { toFun := fun x i => s.proj i x
        map_zero' := by funext i; exact map_zero (s.proj i).hom
        map_add' := by intro x y; funext i; exact map_add (s.proj i).hom x y })
    (by intro s i; rfl)
    (by
      intro s m hm
      apply AddCommGrpCat.ext
      intro x
      funext i
      exact ConcreteCategory.congr_hom (hm i) x)

/-- Sections of the native categorical product, with its actual projections. -/
def sectionProductEquiv {ι : Type} (M : ι → X.Modules) (V : X.Opens) :
    Γ(∏ᶜ M, V) ≃+ (∀ i, Γ(M i, V)) :=
  (IsLimit.conePointUniqueUpToIso
    (isLimitOfHasProductOfPreservesLimit (sectionFunctor X V) M)
    (sectionFanIsLimit M V)).addCommGroupIsoToAddEquiv

theorem sectionProductEquiv_apply {ι : Type} (M : ι → X.Modules) (V : X.Opens)
    (s : Γ(∏ᶜ M, V)) (i : ι) :
    sectionProductEquiv M V s i = (Pi.π M i).app V s := by
  exact ConcreteCategory.congr_hom
    (IsLimit.conePointUniqueUpToIso_hom_comp
      (isLimitOfHasProductOfPreservesLimit (sectionFunctor X V) M)
      (sectionFanIsLimit M V) (Discrete.mk i)) s

theorem sectionProductEquiv_symm_apply {ι : Type} (M : ι → X.Modules)
    (V : X.Opens) (s : ∀ i, Γ(M i, V)) (i : ι) :
    (Pi.π M i).app V ((sectionProductEquiv M V).symm s) = s i := by
  have h := congrFun ((sectionProductEquiv M V).apply_symm_apply s) i
  simpa only [sectionProductEquiv_apply] using h

/-- Sections of a native sheaf kernel are the kernel of the actual section map. -/
def sectionKernelEquiv {M N : X.Modules} (f : M ⟶ N) (V : X.Opens) :
    Γ(kernel f, V) ≃+ (f.app V).hom.ker :=
  ((PreservesKernel.iso (sectionFunctor X V) f) ≪≫
    AddCommGrpCat.kernelIsoKer ((sectionFunctor X V).map f)).addCommGroupIsoToAddEquiv

theorem sectionKernelEquiv_val {M N : X.Modules} (f : M ⟶ N) (V : X.Opens)
    (s : Γ(kernel f, V)) :
    (sectionKernelEquiv f V s).val = (kernel.ι f).app V s := by
  have h : (PreservesKernel.iso (sectionFunctor X V) f).hom ≫
      (AddCommGrpCat.kernelIsoKer ((sectionFunctor X V).map f)).hom ≫
        AddCommGrpCat.ofHom (AddSubgroup.subtype (((sectionFunctor X V).map f).hom.ker)) =
      (sectionFunctor X V).map (kernel.ι f) := by
    rw [AddCommGrpCat.kernelIsoKer_hom_comp_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  exact ConcreteCategory.congr_hom h s

theorem sectionKernelEquiv_symm_val {M N : X.Modules} (f : M ⟶ N)
    (V : X.Opens) (s : (f.app V).hom.ker) :
    (kernel.ι f).app V ((sectionKernelEquiv f V).symm s) = s.val := by
  have h := sectionKernelEquiv_val f V ((sectionKernelEquiv f V).symm s)
  rw [AddEquiv.apply_symm_apply] at h
  exact h.symm

end ActualLimits
end CycleQ2SeedSectionSheafLimits
namespace CycleQ2SeedSectionSheafLocal
open CategoryTheory Opposite AlgebraicGeometry
variable {X : Scheme.{0}}

def moduleRes (M : X.Modules) {V W : X.Opens} (h : W ≤ V) :
    Γ(M, V) →+ Γ(M, W) := (M.presheaf.map (homOfLE h).op).hom

theorem moduleRes_comp (M : X.Modules) {U V W : X.Opens}
    (hVU : V ≤ U) (hWV : W ≤ V) (s : Γ(M, U)) :
    moduleRes M hWV (moduleRes M hVU s) = moduleRes M (hWV.trans hVU) s := by
  change (M.presheaf.map (homOfLE hVU).op ≫ M.presheaf.map (homOfLE hWV).op) s = _
  rw [← Functor.map_comp] <;> rfl

@[simp] theorem moduleRes_refl (M : X.Modules) (V : X.Opens) (s : Γ(M, V)) :
    moduleRes M (le_refl V) s = s := by
  change M.presheaf.map (𝟙 (op V)) s = s
  simp only [M.presheaf.map_id, ConcreteCategory.id_apply]

theorem moduleRes_app {M N : X.Modules} (f : M ⟶ N)
    {V W : X.Opens} (h : W ≤ V) (s : Γ(M, V)) :
    moduleRes N h (f.app V s) = f.app W (moduleRes M h s) :=
  (ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE h).op) s).symm

end CycleQ2SeedSectionSheafLocal
end
