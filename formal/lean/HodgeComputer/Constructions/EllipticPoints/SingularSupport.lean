import HodgeComputer.Constructions.EllipticPoints.RelativeCycle
import HodgeComputer.Constructions.EllipticPoints.Singular

/-!
# Actual cocycles with support in a closed subset

A singular class restricts to zero on U precisely when some cocycle
representing it is zero on every continuous simplex contained in U.
The proof applies to arbitrary subsets and all degrees.
-/

noncomputable section
namespace EllipticPoints.Singular
open CategoryTheory Opposite AlgebraicTopology Convexity

abbrev simpObj (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  (TopCat.toSSet.obj (TopCat.of X)).obj (op (SimplexCategory.mk n))

abbrev family (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (cochains.obj (op (TopCat.of X))).sc n

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def push (f : C(X,Y)) (n : ℕ) : simpObj X n → simpObj Y n :=
  (TopCat.toSSet.map (TopCat.ofHom f)).app _

abbrev simplex (n : ℕ) := StdSimplex ℝ (Fin (n+1))

def cont {n : ℕ} : simpObj X n ≃ C(simplex n,X) := TopCat.toSSetObjEquiv _ _

theorem push_cont (f : C(X,Y)) (n : ℕ) (σ : simpObj X n) :
    cont (push f n σ) = f.comp (cont σ) := rfl

theorem push_injective (f : C(X,Y)) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (push f n) := by
  intro σ τ h
  apply cont.injective
  have e := congrArg cont h
  rw [push_cont,push_cont] at e
  exact ContinuousMap.ext fun t => hf (DFunLike.congr_fun e t)

def restrict (f : C(X,Y)) (n : ℕ) : family Y n ⟶ family X n :=
  (HomologicalComplex.shortComplexFunctor _ _ n).map (cochains.map (TopCat.ofHom f).op)

theorem extend_cochain (f : C(X,Y)) (hf : Function.Injective f) (n : ℕ) :
    Function.Surjective (restrict f n).τ₁ := by
  let k := (ComplexShape.up ℕ).prev n
  intro p
  change simpObj X k → ℂ at p
  refine ⟨Function.extend (push f k) p (fun _ => 0),?_⟩
  change (Function.extend (push f k) p (fun _ => 0)) ∘ push f k = p
  exact funext ((push_injective f hf k).extend_apply _ _)

/-- Realization of a class as a function on literal continuous simplices. -/
def representative {n : ℕ} (r : H X n) (c : C(simplex n,X) → ℂ) : Prop :=
  Represents (S := family X n) (c ∘ cont) r

def supportedOff (U : Set X) {n : ℕ} (r : H X n) : Prop :=
  ∃ c : C(simplex n,X) → ℂ, representative r c ∧ ∀ σ : C(simplex n,X), Set.range σ ⊆ U → c σ = 0

theorem support_iff (U : Set X) (n : ℕ) (r : H X n) :
    supportedOff U r ↔ pull (inc U) n r = 0 := by
  have h := kernel_iff_representative (restrict (inc U) n)
    (extend_cochain _ Subtype.val_injective n) r
  refine Iff.trans ?_ h.symm
  constructor
  · rintro ⟨c,hc,hz⟩
    refine ⟨_,hc,?_⟩
    change (c ∘ cont) ∘ (push (inc U) n) = (0 : simpObj U n → ℂ)
    funext σ
    apply hz
    rintro _ ⟨t,rfl⟩
    exact (cont σ t).property
  · rintro ⟨c,hc,hz⟩
    change simpObj X n → ℂ at c
    change c ∘ push (inc U) n = (0 : simpObj U n → ℂ) at hz
    refine ⟨c ∘ cont.symm,?_,?_⟩
    · unfold representative
      rwa [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    · intro σ hσ
      let τ : C(simplex n,U) := ⟨fun t => ⟨σ t,hσ ⟨t,rfl⟩⟩, σ.continuous.subtype_mk _⟩
      have he : cont.symm σ = push (inc U) n (cont.symm τ) := by
        apply cont.injective
        rw [Equiv.apply_symm_apply,push_cont,Equiv.apply_symm_apply]
        rfl
      rw [Function.comp_apply,he]
      exact congrFun hz (cont.symm τ)

end EllipticPoints.Singular
