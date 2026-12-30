import HodgeComputer.Constructions.EllipticPoints.PatchPullback
import HodgeComputer.Constructions.EllipticPoints.DivisorSupport
import HodgeComputer.Constructions.EllipticPoints.SelectedForm

/-!
# The distinguished chart factors through the (a,v) member of the cover

The normal derivative 6v⁵ is a unit on Spec U. All projective coordinates
pull back there via the chosen algebra map and the canonical Γ(Spec U) isomorphism.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham Forms
open EllipticPoints.Affine

theorem loc_elem {i : Index} {p : P} {n : ℕ} (hp : p.IsHomogeneous n) :
    HomogeneousLocalization.Away.isLocalizationElem (c_mem i)
      (show q p ∈ grade n from ⟨p,hp,rfl⟩) = MvPolynomial.aeval (ratio i) p := by
  apply valPart_inj
  rw [ratio_eval i p hp, HomogeneousLocalization.Away.isLocalizationElem,
    val_fraction, val_fraction, pow_one]

theorem into_patch {A : Type} [CommRing A] [Algebra ℂ A] {i : Index} {p : P} {n : ℕ}
    (ψ : Part (c i) →ₐ[ℂ] A) (hp : p.IsHomogeneous n) (hn : 0 < n)
    (hu : IsUnit (MvPolynomial.aeval (ψ ∘ ratio i) p)) :
    (⊤ : (space A).Opens) ≤ (specMap ψ ≫ incl (c_mem i) (by decide)) ⁻¹ᵁ patch (q p) := by
  rw [Scheme.Hom.comp_preimage, incl, patch,
    Proj.awayι_preimage_basicOpen grade (c_mem i) (by decide)
      (show q p ∈ grade n from ⟨p,hp,rfl⟩) hn, loc_elem hp, specMap, SpecMap_preimage_basicOpen]
  rw [← eval_map] at hu
  intro z _
  have : z.asIdeal.IsPrime := z.isPrime
  exact z.asIdeal.notMem_of_isUnit hu

variable (χ : ℂ) (hχ : χ^6 = -1)

def chartAlgebraMap : Part (c 0) →ₐ[ℂ] U := j.comp (toChart χ hχ)

theorem chart_map_ratio : chartAlgebraMap χ hχ ∘ ratio 0 = chartCoord χ := by
  rw [← chart_origin]
  funext i
  rw [Function.comp_apply, chartAlgebraMap, AlgHom.comp_apply, toChart_ratio]
  rfl

theorem embedding_eq :
    embedding χ hχ = specMap (chartAlgebraMap χ hχ) ≫ incl (c_mem 0) (by decide) := by
  rw [embedding, patchMap, ← Category.assoc, specMap, specMap, ← Spec.map_comp]
  rfl

theorem in_a : (⊤ : (space U).Opens) ≤ embedding χ hχ ⁻¹ᵁ patch (c 0) := by
  rw [embedding_eq]
  intro z _
  rw [Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply, patch, ← Proj.opensRange_awayι grade
    (c 0) (c_mem 0) (by decide)]
  exact ⟨_,rfl⟩

theorem in_normal : (⊤ : (space U).Opens) ≤ embedding χ hχ ⁻¹ᵁ patch (partialF 5) := by
  rw [embedding_eq]
  exact into_patch (chartAlgebraMap χ hχ) (homogeneous.pderiv (i := 5))
    (by decide) (by rw [chart_map_ratio]; exact chart_normal χ hχ)

theorem in_selected :
    (⊤ : (space U).Opens) ≤ embedding χ hχ ⁻¹ᵁ atlas.open_ selectedSlot := by
  change _ ≤ _ ⁻¹ᵁ atlasOpen selectedSlot
  rw [atlasOpen, frame_selected, normal_selected]
  intro z hz
  exact ⟨in_a χ hχ hz, in_normal χ hχ hz⟩

theorem pull_coordinates {V : X.Opens} (hv : V ≤ patch (c 0))
    (h : (⊤ : (space U).Opens) ≤ embedding χ hχ ⁻¹ᵁ V) :
    secPullback (embedding_over χ hχ) h ∘ frame hv = sectionAlg ℂ U ∘ chartCoord χ := by
  rw [pull_frame _ (embedding_eq χ hχ), chart_map_ratio]

end EllipticPoints.Projective
