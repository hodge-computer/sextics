import HodgeComputer.Constructions.EllipticPoints.SmoothPart
import HodgeComputer.Constructions.EllipticPoints.DivisorSupport
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smoothness of the structure morphism and of the comparison opens
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory Forms

theorem smooth_spec_iff (A : Type) [CommRing A] [Algebra ℂ A] :
    AlgebraicGeometry.Smooth (specBase ℂ A) ↔ Algebra.Smooth ℂ A :=
  (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).trans
    RingHom.smooth_algebraMap

theorem smooth_X : AlgebraicGeometry.Smooth base := by
  have : IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @AlgebraicGeometry.Smooth.{0}) (f := base)
    (fun i => patch (c i)) standard.covers]
  intro i
  let e := Proj.basicOpenIsoSpec grade (c i) (c_mem i) (by decide)
  have h : AlgebraicGeometry.Smooth (e.inv ≫ (patch (c i)).ι ≫ base) := by
    rw [← Category.assoc]
    change AlgebraicGeometry.Smooth (incl (c_mem i) (by decide) ≫ base)
    rw [incl_over, smooth_spec_iff]
    exact patch_smooth i
  have h' : AlgebraicGeometry.Smooth (e.hom ≫ e.inv ≫ (patch (c i)).ι ≫ base) := by
    infer_instance
  rwa [Iso.hom_inv_id_assoc] at h'

theorem smooth_open {A : Type} [CommRing A] [Algebra ℂ A]
    {i : space A ⟶ X} [IsOpenImmersion i] (hi : i ≫ base = specBase ℂ A) :
    Algebra.Smooth ℂ A := by
  have : AlgebraicGeometry.Smooth base := smooth_X
  rw [← smooth_spec_iff, ← hi]
  infer_instance

theorem smooth_section (s : Section) : Algebra.Smooth ℂ (Part s.value) :=
  smooth_open s.overBase

theorem finite_type_section (s : Section) : Algebra.FiniteType ℂ (Part s.value) := by
  have := smooth_section s
  infer_instance

end EllipticPoints.Projective
