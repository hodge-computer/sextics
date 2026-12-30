import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Analysis.Complex.Basic

/-!
# Singular cohomology with complex coefficients

Use the actual singular simplicial set. Its n-simplices are continuous
maps from the standard real n-simplex. Cochains are all complex valued
functions on these simplices, with the alternating coface differential.
-/

noncomputable section
namespace EllipticPoints.Singular
open CategoryTheory AlgebraicTopology Opposite

def functions : (Type 0)ᵒᵖ ⥤ ModuleCat.{0} ℂ where
  obj X := ModuleCat.of ℂ (X.unop → ℂ)
  map f := ModuleCat.ofHom (LinearMap.funLeft ℂ ℂ f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def cosimplicial : TopCat.{0}ᵒᵖ ⥤ CosimplicialObject (ModuleCat.{0} ℂ) where
  obj X := (TopCat.toSSet.obj X.unop).rightOp ⋙ functions
  map f := Functor.whiskerRight (TopCat.toSSet.map f.unop).rightOp functions
  map_id X := by
    ext n : 2
    simp
  map_comp f g := by
    ext n : 2
    simp

def cochains : TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℂ) ℕ :=
  cosimplicial ⋙ alternatingCofaceMapComplex _

def cohomology (n : ℕ) : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℂ :=
  cochains ⋙ HomologicalComplex.homologyFunctor _ _ n

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev H (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  (cohomology n).obj (op (TopCat.of X))

def pull (f : C(X,Y)) (n : ℕ) : H Y n →ₗ[ℂ] H X n :=
  ((cohomology n).map (TopCat.ofHom f).op).hom

theorem pull_comp (f : C(X,Y)) (g : C(Y,Z)) (n : ℕ) (r : H Z n) :
    pull (g.comp f) n r = pull f n (pull g n r) := by
  have h : (TopCat.ofHom (g.comp f)).op = (TopCat.ofHom g).op ≫ (TopCat.ofHom f).op := rfl
  unfold pull
  rw [h, Functor.map_comp]
  rfl

theorem pull_id (n : ℕ) (r : H X n) : pull (ContinuousMap.id X) n r = r := by
  have h : (TopCat.ofHom (ContinuousMap.id X)).op = 𝟙 (op (TopCat.of X)) := rfl
  rw [pull,h,(cohomology n).map_id]
  rfl

def inc (U : Set X) : C(U,X) := ⟨Subtype.val, continuous_subtype_val⟩

theorem zero_of_subset {U V : Set X} (h : U ⊆ V) {n : ℕ} {r : H X n}
    (hv : pull (inc V) n r = 0) : pull (inc U) n r = 0 := by
  let f : C(U,V) := ⟨Set.inclusion h, continuous_inclusion h⟩
  have he : inc U = (inc V).comp f := rfl
  rw [he, pull_comp, hv, map_zero]

theorem zero_of_factor {f : C(X,Z)} {g : C(Y,Z)} (l : C(X,Y))
    (h : g.comp l = f) {n : ℕ} {r : H Z n} (hg : pull g n r = 0) :
    pull f n r = 0 := by
  rw [← h, pull_comp, hg, map_zero]

theorem zero_iff_on_image (f : C(X,Y)) (hf : Topology.IsEmbedding f) {U : Set Y}
    (he : Set.range f = U) (n : ℕ) (r : H Y n) :
    pull f n r = 0 ↔ pull (inc U) n r = 0 := by
  subst U
  let e := hf.toHomeomorph
  constructor
  · intro h
    have he' : f.comp (⟨e.symm,e.symm.continuous⟩ : C(Set.range f,X)) = inc (Set.range f) :=
      ContinuousMap.ext fun y => congrArg Subtype.val (e.apply_symm_apply y)
    exact zero_of_factor (⟨e.symm,e.symm.continuous⟩ : C(Set.range f,X)) he' h
  · intro h
    have he' : (inc (Set.range f)).comp (⟨e,e.continuous⟩ : C(X,Set.range f)) = f :=
      ContinuousMap.ext fun _ => rfl
    exact zero_of_factor (⟨e,e.continuous⟩ : C(X,Set.range f)) he' h

end EllipticPoints.Singular
