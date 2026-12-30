import HodgeComputer.Constructions.EllipticPoints.AffinePoints

/-!
# Complex-valued points of schemes over ℂ

The point functor here uses actual scheme morphisms. Its map to the
underlying Zariski space takes a morphism to the image of the unique
point of Spec ℂ. Open immersions admit exactly the expected lifts.
-/

noncomputable section
namespace EllipticPoints.Analytic
open AlgebraicGeometry CategoryTheory Forms

abbrev Scalar := space ℂ
abbrev scalarBase := specBase ℂ ℂ

@[ext] structure Pt {X : Scheme} (s : X ⟶ Scalar) where
  mor : Scalar ⟶ X
  overBase : mor ≫ s = scalarBase

variable {X Y Z : Scheme} {s : X ⟶ Scalar} {t : Y ⟶ Scalar} {u : Z ⟶ Scalar}
  {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Pt

def center (x : Pt s) : X := x.mor (⊥ : PrimeSpectrum ℂ)

def push (hf : f ≫ t = s) (x : Pt s) : Pt t :=
  ⟨x.mor ≫ f,by rw [Category.assoc,hf,x.overBase]⟩

theorem center_push (hf : f ≫ t = s) (x : Pt s) : (push hf x).center = f x.center := rfl

theorem push_comp (hf : f ≫ t = s) (hg : g ≫ u = t) (h : (f ≫ g) ≫ u = s) (x : Pt s) :
    push h x = push hg (push hf x) :=
  Pt.ext (Category.assoc _ _ _).symm

theorem injective [Mono f] (hf : f ≫ t = s) : Function.Injective (push hf) :=
  fun _ _ h => Pt.ext ((cancel_mono f).mp (congrArg mor h))

theorem mem_range [IsOpenImmersion f] (hf : f ≫ t = s) (y : Pt t) :
    y ∈ Set.range (push hf) ↔ y.center ∈ f.opensRange := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.center,rfl⟩
  · intro h
    have hsub : Set.range y.mor ⊆ Set.range f := by
      rintro _ ⟨z,rfl⟩
      rw [Subsingleton.elim z (⊥ : PrimeSpectrum ℂ)]
      exact h
    have hl := IsOpenImmersion.lift_fac f y.mor hsub
    refine ⟨⟨IsOpenImmersion.lift f y.mor hsub,?_⟩,Pt.ext hl⟩
    rw [← hf, ← Category.assoc, hl, y.overBase]

end Pt

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

theorem spec_exists {h : space A ⟶ space B}
    (hh : h ≫ specBase ℂ B = specBase ℂ A) :
    ∃ φ : B →ₐ[ℂ] A, specMap φ = h := by
  obtain ⟨k,rfl⟩ := Spec.map_surjective h
  rw [specBase, ← Spec.map_comp, specBase] at hh
  have he := Spec.map_injective hh
  refine ⟨{ toRingHom := k.hom, commutes' := ?_ },rfl⟩
  exact fun z => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) z

namespace AffPt

def point (a : AffPt A) : Pt (specBase ℂ A) :=
  ⟨specMap a.eval,specOver a.eval⟩

theorem point_surjective : Function.Surjective (point (A := A)) := by
  intro x
  obtain ⟨φ,hφ⟩ := spec_exists x.overBase
  exact ⟨⟨φ⟩, Pt.ext hφ⟩

theorem mem_basic (a : AffPt A) (r : A) :
    a.point.center ∈ PrimeSpectrum.basicOpen r ↔ a.eval r ≠ 0 := Iff.rfl

theorem center_injective : Function.Injective (fun a : AffPt A => a.point.center) := by
  intro a b h
  apply AffPt.ext
  apply AlgHom.ext
  intro r
  have he : a.eval (r - algebraMap ℂ A (a.eval r)) = 0 := by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  have ht : b.eval (r - algebraMap ℂ A (a.eval r)) = 0 := by
    change r - algebraMap ℂ A (a.eval r) ∈ (b.point.center : PrimeSpectrum A).asIdeal
    rw [← show a.point.center = b.point.center from h]
    exact he
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] at ht
  exact (sub_eq_zero.mp ht).symm

theorem point_injective : Function.Injective (point (A := A)) :=
  fun _ _ h => center_injective (congrArg Pt.center h)

theorem point_pre (φ : A →ₐ[ℂ] B) (b : AffPt B) :
    (pre φ b).point = Pt.push (specOver φ) b.point :=
  Pt.ext (Spec.map_comp (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom b.eval.toRingHom))

end AffPt
end EllipticPoints.Analytic
