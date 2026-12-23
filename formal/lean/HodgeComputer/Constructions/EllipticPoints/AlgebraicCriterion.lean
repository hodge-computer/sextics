import HodgeComputer.Constructions.EllipticPoints.SelectedPatch
import HodgeComputer.Constructions.EllipticPoints.GlobalResidue

/-!
# Divisor support for the projective algebraic de Rham residue

The conclusion is a statement about the explicit global residue on the
actual Proj and its restrictions. No comparison with analytic or singular
cohomology is assumed or used here.
-/

noncomputable section
namespace EllipticPoints
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham Forms

namespace Cech.ResidueSections

theorem pull_affine {T : Scheme} [T.IsSeparated] {s : T ⟶ Spec (CommRingCat.of ℂ)}
    {V : FinAffineCover T} (R : ResidueSections s V) {A : Type} [CommRing A] [Algebra ℂ A]
    {f : space A ⟶ T} (hf : f ≫ s = specBase ℂ A) (i : Fin V.m)
    (hi : (⊤ : (space A).Opens) ≤ f ⁻¹ᵁ V.open_ i) (hT : Nonempty (FinAffineCover T))
    (ω : deRhamModule ℂ A 4) (hω : deRhamDiff ℂ A 4 ω = 0)
    (h : R.pullbackVertex hf i hi = deRhamMap (sectionAlg ℂ A) 4 ω) :
    H_dR_pullback hf (cover A) hT 4 (R.cohomologyClass hT) =
      affineClass ℂ A 4 (classOf ω hω) := by
  let U := FinAffineCover.ofAffine (space A)
  rw [R.pullback_cohomologyClass hf i hi U]
  apply congrArg (H_dR_equiv _ _ U 4)
  have e {x y : deRhamModule ℂ (Sec (specBase ℂ A) ⊤) 4}
      (hx : deRhamDiff _ _ 4 x = 0) (hy : deRhamDiff _ _ 4 y = 0)
      (hxy : x = y) : classOf x hx = classOf y hy := by subst y; rfl
  exact congrArg ((cechDeRhamAug (specBase ℂ A) U).mapH 4)
    (e (R.pullbackVertex_closed hf i hi) (by rw [← deRhamMap_diff, hω, map_zero]) h)

end Cech.ResidueSections

namespace Projective
open EllipticPoints.Affine

variable (χ : ℂ) (hχ : χ^6 = -1)

theorem pull_normal_vertex {V : X.Opens} {i k : Index} (hi : i = 0) (hk : k = 5)
    (hv : V ≤ patch (c i)) (hg : V ≤ patch (partialF k))
    (h : (⊤ : (space U).Opens) ≤ embedding χ hχ ⁻¹ᵁ V) :
    deRhamMap (secPullback (embedding_over χ hχ) h) 4
      (vertex (frame hv) k (inverseNormal i hg)) = deRhamMap (sectionAlg ℂ U) 4 (form χ) := by
  subst i k
  obtain ⟨a,ha⟩ := (chart_normal χ hχ).exists_right_inv
  have hb := congrArg (secPullback (embedding_over χ hχ) h) (inverse_normal hv hg)
  rw [map_mul, grad_map, pull_coordinates, map_one] at hb
  have hc := congrArg (sectionAlg ℂ U) ha
  rw [map_mul, grad_map, map_one] at hc
  rw [← chart_vertex χ hχ ha, vertex_map, vertex_map, pull_coordinates,
    left_inv_eq_right_inv ((mul_comm _ _).trans hb) hc]

theorem pull_residue_form :
    residueData.pullbackVertex (embedding_over χ hχ) selectedSlot (in_selected χ hχ) =
      deRhamMap (sectionAlg ℂ U) 4 (form χ) :=
  pull_normal_vertex χ hχ frame_selected normal_selected
    (frame_le (u := selectedSlot) le_rfl) (normal_le (u := selectedSlot) le_rfl) (in_selected χ hχ)

theorem pull_residue :
    H_dR_pullback (embedding_over χ hχ) (cover U) covered 4 residue =
      affineClass ℂ U 4 (regularClass χ) :=
  residueData.pull_affine (embedding_over χ hχ) selectedSlot (in_selected χ hχ) covered
    (form χ) (closed_form χ) (pull_residue_form χ hχ)

/-- The algebraic de Rham version of the divisor-support equivalence on page 2. -/
theorem algebraic_criterion : Solvable ↔ DivisorSupport residue := by
  obtain ⟨χ,hχ⟩ := root_exists
  exact divisor_support χ hχ residue (pull_residue χ hχ)

/-- Equivalently, the global residue lifts to cohomology with support
on the zero set of a positive-degree homogeneous equation. -/
theorem supported_residue :
    Solvable ↔ ∃ s : Section, Lifts s.overBase (cover (Part s.value)) residue :=
  algebraic_criterion.trans (divisorSupport_iff_lift residue)

end Projective
end EllipticPoints
