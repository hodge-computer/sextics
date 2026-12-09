import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! Original projective coefficient naturality, with the same graded ring maps and public names.
Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceFamilyContainment
open CategoryTheory AlgebraicGeometry

section ProjectiveCoefficientNaturality

variable {A B σ τ : Type} [CommRing A] [CommRing B]
  [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

theorem awayMap_fromZero (f : 𝒜 →+*ᵍ ℬ) (s : A) (a : 𝒜 0) :
    HomogeneousLocalization.Away.map f s
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s) a) =
      HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers (f s))
        (f.gradedZeroRingHom a) := by
  change HomogeneousLocalization.map f _
      (HomogeneousLocalization.mk ⟨0,a,1,by simp⟩) =
    HomogeneousLocalization.mk ⟨0,f.gradedZeroRingHom a,1,by simp⟩
  rw [HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  refine HomogeneousLocalization.NumDenSameDeg.ext _ ?_ ?_ ?_
  · rfl
  · rfl
  · exact map_one f

/-- Naturality of the actual map to the degree-zero affine base. -/
theorem projectiveMap_toSpecZero (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) :
    Proj.map f hf ≫ Proj.toSpecZero 𝒜 =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) := by
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s => ?_
  change (Σ i : ℕ+, 𝒜 (i : ℕ)) at s
  rcases s with ⟨⟨n, hn⟩, s, hs⟩
  change s ∈ 𝒜 n at hs
  change Proj.awayι ℬ (f s) (f.map_mem hs) hn ≫
      Proj.map f hf ≫ Proj.toSpecZero 𝒜 =
    Proj.awayι ℬ (f s) (f.map_mem hs) hn ≫
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom)
  rw [Proj.awayι_comp_map_assoc f hf hn s hs,
    Proj.awayι_toSpecZero, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact awayMap_fromZero f s a

theorem projectiveMap_congr (f g : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    (h : f = g) : Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

theorem projectiveMap_coefficientBase {R : Type} [CommRing R]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (cA : R →+* 𝒜 0) (cB : R →+* ℬ 0)
    (hc : f.gradedZeroRingHom.comp cA = cB) :
    Proj.map f hf ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom cA)) =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom cB) := by
  rw [← Category.assoc, projectiveMap_toSpecZero, Category.assoc, ← Spec.map_comp]
  change Proj.toSpecZero ℬ ≫
      Spec.map (CommRingCat.ofHom (f.gradedZeroRingHom.comp cA)) = _
  rw [hc]

end ProjectiveCoefficientNaturality

end CycleQ2IncidenceFamilyContainment
end

#print axioms CycleQ2IncidenceFamilyContainment.projectiveMap_coefficientBase
