import Proposal.GeometricIncidenceChartMinorCover
import Proposal.GeometricIncidenceSmoothNeighborhood
import Proposal.GeometricFirstOrderNeighborhood

/-!
# The smooth surface family near the seed and its first-order pullback

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## An actual relative-dimension-two open containing the original good open

The spectra of the genuine four-variable Jacobian patches map by open
immersions into the original surface. Their union is smooth of relative
dimension two over the unchanged coefficient base. The comparison of
Jacobian ideals proves that every point of the previous normalized
cone-minor open belongs to this dimension-two open.

All assertions hold for an arbitrary coefficient algebra and incidence
point. No covering premise or fiber-smoothness premise is assumed.
-/

noncomputable section

namespace CycleQ2IncidenceDimensionOpen

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2IncidenceUniversalChart CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartMinor
  CycleQ2IncidenceSmoothSchemeOpens CycleQ2IncidenceChartDimension
  CycleQ2IncidenceChartMinorCover

variable {S : Type} [CommRing S] [Algebra ℂ S]

def jacobianOpen (y : ParameterIndex → S) (i : Fin 4)
    (q : Fin 2 ↪ Option (Fin 3)) : (surface y).Opens :=
  (patchToSurface y i q q.injective).opensRange

theorem jacobianOpen_eq_image (y : ParameterIndex → S) (i : Fin 4)
    (q : Fin 2 ↪ Option (Fin 3)) :
    jacobianOpen y i q =
      affineChartToSurface y i ''ᵁ PrimeSpectrum.basicOpen (chartMinor y i q) := by
  change (patchToAffine y i q q.injective ≫ affineChartToSurface y i).opensRange = _
  rw [Scheme.Hom.opensRange_comp]
  dsimp only [patchToAffine]
  erw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (DehomogenizedRing y i))]
  rw [prePresentation_jacobian]

theorem affineChartToSurface_preimage_jacobianOpen (y : ParameterIndex → S)
    (i : Fin 4) (q : Fin 2 ↪ Option (Fin 3)) :
    affineChartToSurface y i ⁻¹ᵁ jacobianOpen y i q =
      PrimeSpectrum.basicOpen (chartMinor y i q) := by
  rw [jacobianOpen_eq_image, Scheme.Hom.preimage_image_eq]

theorem jacobianOpen_smoothOfRelativeDimension (y : ParameterIndex → S) (i : Fin 4)
    (q : Fin 2 ↪ Option (Fin 3)) :
    AlgebraicGeometry.SmoothOfRelativeDimension 2
      ((jacobianOpen y i q).ι ≫ surfaceToBase y) := by
  let f := patchToSurface y i q q.injective
  have hr : Set.range f = Set.range f.opensRange.ι :=
    congrArg Opens.carrier f.opensRange.opensRange_ι.symm
  let e := IsOpenImmersion.isoOfRangeEq f f.opensRange.ι hr
  apply (MorphismProperty.cancel_left_of_respectsIso
    (P := @AlgebraicGeometry.SmoothOfRelativeDimension 2) e.hom
    ((jacobianOpen y i q).ι ≫ surfaceToBase y)).mp
  have he : e.hom ≫ f.opensRange.ι = f :=
    IsOpenImmersion.isoOfRangeEq_hom_fac f f.opensRange.ι hr
  change AlgebraicGeometry.SmoothOfRelativeDimension 2
    (e.hom ≫ f.opensRange.ι ≫ surfaceToBase y)
  rw [← Category.assoc, he]
  exact patchToSurface_smoothOfRelativeDimension y i q q.injective

abbrev ChartMinorIndex := Fin 4 × (Fin 2 ↪ Option (Fin 3))

def dimensionOpen (y : ParameterIndex → S) : (surface y).Opens :=
  ⨆ q : ChartMinorIndex, jacobianOpen y q.1 q.2

theorem jacobianOpen_le_dimensionOpen (y : ParameterIndex → S) (i : Fin 4)
    (q : Fin 2 ↪ Option (Fin 3)) : jacobianOpen y i q ≤ dimensionOpen y :=
  le_iSup_of_le (i, q) le_rfl

/-- Relative dimension two holds on the actual union, with the original
surface structure map. -/
theorem dimensionOpen_smoothOfRelativeDimension (y : ParameterIndex → S) :
    AlgebraicGeometry.SmoothOfRelativeDimension 2
      ((dimensionOpen y).ι ≫ surfaceToBase y) := by
  let V : ChartMinorIndex → (dimensionOpen y).toScheme.Opens := fun q =>
    (dimensionOpen y).ι ⁻¹ᵁ jacobianOpen y q.1 q.2
  have hV : (⨆ q : ChartMinorIndex, V q) = ⊤ := by
    apply top_le_iff.mp
    intro x _
    have hx : x.1 ∈ dimensionOpen y := x.2
    obtain ⟨q, hq⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨q, hq⟩
  apply IsZariskiLocalAtSource.of_iSup_eq_top
    (P := @AlgebraicGeometry.SmoothOfRelativeDimension 2) V hV
  intro q
  let U := jacobianOpen y q.1 q.2
  let g : (V q).toScheme ⟶ surface y := (V q).ι ≫ (dimensionOpen y).ι
  have hr : Set.range g ⊆ Set.range U.ι := by
    rintro x ⟨a, rfl⟩
    exact ⟨⟨g a, a.2⟩, rfl⟩
  let gLift := IsOpenImmersion.lift U.ι g hr
  have he : gLift ≫ U.ι = g := IsOpenImmersion.lift_fac U.ι g hr
  rw [← Category.assoc]
  change AlgebraicGeometry.SmoothOfRelativeDimension 2 (g ≫ surfaceToBase y)
  rw [← he, Category.assoc]
  exact IsZariskiLocalAtSource.comp
    (jacobianOpen_smoothOfRelativeDimension y q.1 q.2) gLift

/-- The old normalized-cone-minor open is contained in the actual
four-variable Jacobian open. This comparison is uniform in the base. -/
theorem goodOpen_le_dimensionOpen (y : ParameterIndex → S) :
    goodOpen y ≤ dimensionOpen y := by
  intro x hx
  obtain ⟨i, p, hp⟩ := (mem_goodOpen_iff y x).mp hx
  obtain ⟨b, hb⟩ := (mem_minorOpen y i (p 0) (p 1) x).mp hp
  let a := minorToAffine y i (p 0) (p 1) b
  have ha : a ∈ affineChartToSurface y i ⁻¹ᵁ minorOpen y i (p 0) (p 1) := by
    exact ⟨b, rfl⟩
  rw [affineChartToSurface_preimage_minorOpen] at ha
  change normalizedMinor y i (p 0) (p 1) ∉ a.asIdeal at ha
  obtain ⟨q, hq, hminor⟩ := exists_chartMinor_not_mem y i a.asIdeal (p 0) (p 1) ha
  let q' : Fin 2 ↪ Option (Fin 3) := ⟨q, hq⟩
  have haq : a ∈ PrimeSpectrum.basicOpen (chartMinor y i q') := hminor
  rw [← affineChartToSurface_preimage_jacobianOpen] at haq
  apply jacobianOpen_le_dimensionOpen y i q'
  rw [← hb]
  exact haq

end CycleQ2IncidenceDimensionOpen

end

/-!
## The retained seed neighborhood is a proper smooth surface family

The entire previously constructed seedSmoothSource lies in the actual
dimension-two open. Factoring its inclusion through that open specifies
the relative dimension of the original source-to-base map. The same
property descends to its genuine target restriction along the open
immersion seedSmoothBase into the original parameter scheme.

The base neighborhood and the family morphism are exactly the previously
constructed ones; no new seed, coefficient algebra, or shrinking premise
is introduced. Flatness and properness are retained from those objects.
-/

noncomputable section

namespace CycleQ2IncidenceSurfaceNeighborhood

open CategoryTheory AlgebraicGeometry
open CycleQ2IncidenceEtaleParameter CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceSeedFiberCover CycleQ2IncidenceSmoothNeighborhood
  CycleQ2IncidenceDimensionOpen

theorem seedFiber_mem_dimensionOpen (x : surface incidencePoint)
    (hx : surfaceToBase incidencePoint x = seedBasePoint) :
    x ∈ dimensionOpen incidencePoint :=
  goodOpen_le_dimensionOpen incidencePoint (seedFiber_mem_goodOpen x hx)

theorem seedSmoothSource_le_dimensionOpen :
    seedSmoothSource ≤ dimensionOpen incidencePoint :=
  seedSmoothSource_le_goodOpen.trans (goodOpen_le_dimensionOpen incidencePoint)

def sourceToDimensionOpen :
    seedSmoothSource.toScheme ⟶ (dimensionOpen incidencePoint).toScheme :=
  IsOpenImmersion.lift (dimensionOpen incidencePoint).ι seedSmoothSource.ι (by
    rintro x ⟨u, rfl⟩
    exact ⟨⟨u.1, seedSmoothSource_le_dimensionOpen u.2⟩, rfl⟩)

instance sourceToDimensionOpen_isOpenImmersion :
    IsOpenImmersion sourceToDimensionOpen := by
  dsimp only [sourceToDimensionOpen]
  infer_instance

theorem sourceToDimensionOpen_fac :
    sourceToDimensionOpen ≫ (dimensionOpen incidencePoint).ι = seedSmoothSource.ι :=
  IsOpenImmersion.lift_fac _ _ _

theorem seedSmoothSource_smoothOfRelativeDimension :
    AlgebraicGeometry.SmoothOfRelativeDimension 2
      (seedSmoothSource.ι ≫ surfaceToBase incidencePoint) := by
  rw [← sourceToDimensionOpen_fac, Category.assoc]
  exact IsZariskiLocalAtSource.comp
    (dimensionOpen_smoothOfRelativeDimension incidencePoint) sourceToDimensionOpen

/-- Relative dimension two for the genuine restriction of the original
family to the original retained base neighborhood. -/
theorem seedSmoothFamily_smoothOfRelativeDimension :
    AlgebraicGeometry.SmoothOfRelativeDimension 2 seedSmoothFamily := by
  letI : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.SmoothOfRelativeDimension 2) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 2
  change AlgebraicGeometry.SmoothOfRelativeDimension 2
    ((surfaceToBase incidencePoint) ∣_ seedSmoothBase)
  apply MorphismProperty.of_postcomp (W' := @IsOpenImmersion)
    (@AlgebraicGeometry.SmoothOfRelativeDimension 2)
    ((surfaceToBase incidencePoint) ∣_ seedSmoothBase)
    seedSmoothBase.ι (inferInstance : IsOpenImmersion seedSmoothBase.ι)
  simpa only [morphismRestrict_ι, seedSmoothSource] using
    seedSmoothSource_smoothOfRelativeDimension

/-- An actual open containing the retained seed, on which the original
incidence surface family is proper, flat, and smooth of dimension two. -/
theorem exists_seed_surface_neighborhood :
    ∃ V : (Spec (CommRingCat.of ParameterAlgebra)).Opens,
      seedBasePoint ∈ V ∧
      AlgebraicGeometry.SmoothOfRelativeDimension 2
        ((surfaceToBase incidencePoint) ∣_ V) ∧
      AlgebraicGeometry.Flat ((surfaceToBase incidencePoint) ∣_ V) ∧
      IsProper ((surfaceToBase incidencePoint) ∣_ V) :=
  ⟨seedSmoothBase, seed_mem_seedSmoothBase, seedSmoothFamily_smoothOfRelativeDimension,
    seedSmoothFamily_flat, seedSmoothFamily_proper⟩

end CycleQ2IncidenceSurfaceNeighborhood

end

/-!
## The actual first-order ambient surface

Base change of the retained proper smooth surface family along the
original pointed first-order parameter map gives a proper, flat surface
over the dual numbers, smooth of relative dimension two. Pasting the
two pullback squares identifies this as an actual base change of the
original incidence surface, not just of an unrelated local model.

This supplies the first-order ambient family. Flatness of the chosen
curve still needs its regular special-fiber equation to be bound to the
actual base-changed chart rings.
-/

noncomputable section

namespace CycleQ2FirstOrderSurface

open CategoryTheory Limits AlgebraicGeometry
open CycleQ2IncidenceEtaleParameter CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceSmoothNeighborhood CycleQ2IncidenceSurfaceNeighborhood
  CycleQ2IncidenceFirstOrder CycleQ2FirstOrderNeighborhood

def firstOrderSurface : Scheme :=
  pullback seedSmoothFamily firstOrderToSeedBase

def firstOrderSurfaceToBase :
    firstOrderSurface ⟶ Spec (CommRingCat.of (DualNumber ℂ)) :=
  pullback.snd seedSmoothFamily firstOrderToSeedBase

def firstOrderSurfaceToRetained : firstOrderSurface ⟶ seedSmoothSource.toScheme :=
  pullback.fst seedSmoothFamily firstOrderToSeedBase

def firstOrderSurfaceToSurface : firstOrderSurface ⟶ surface incidencePoint :=
  firstOrderSurfaceToRetained ≫ seedSmoothSource.ι

/-- The outer square is the actual pullback of the original incidence
surface along the original dual-number parameter point. -/
theorem firstOrderSurface_isPullback :
    IsPullback firstOrderSurfaceToSurface firstOrderSurfaceToBase
      (surfaceToBase incidencePoint) firstOrderParameterPoint := by
  have h := (IsPullback.of_hasPullback seedSmoothFamily firstOrderToSeedBase).paste_horiz
    (isPullback_morphismRestrict (surfaceToBase incidencePoint) seedSmoothBase).flip
  rw [firstOrderToSeedBase_fac] at h
  exact h

theorem firstOrderSurfaceToSurface_overBase :
    firstOrderSurfaceToSurface ≫ surfaceToBase incidencePoint =
      firstOrderSurfaceToBase ≫ firstOrderParameterPoint :=
  firstOrderSurface_isPullback.w

theorem firstOrderSurfaceToBase_smoothOfRelativeDimension :
    AlgebraicGeometry.SmoothOfRelativeDimension 2 firstOrderSurfaceToBase := by
  letI : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.SmoothOfRelativeDimension 2) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 2
  change AlgebraicGeometry.SmoothOfRelativeDimension 2
    (pullback.snd seedSmoothFamily firstOrderToSeedBase)
  exact MorphismProperty.pullback_snd seedSmoothFamily firstOrderToSeedBase
    seedSmoothFamily_smoothOfRelativeDimension

theorem firstOrderSurfaceToBase_smooth :
    AlgebraicGeometry.Smooth firstOrderSurfaceToBase := by
  letI := firstOrderSurfaceToBase_smoothOfRelativeDimension
  exact AlgebraicGeometry.SmoothOfRelativeDimension.smooth 2 firstOrderSurfaceToBase

theorem firstOrderSurfaceToBase_flat :
    AlgebraicGeometry.Flat firstOrderSurfaceToBase := by
  letI := firstOrderSurfaceToBase_smooth
  infer_instance

theorem firstOrderSurfaceToBase_proper : IsProper firstOrderSurfaceToBase := by
  letI := seedSmoothFamily_proper
  change IsProper (pullback.snd seedSmoothFamily firstOrderToSeedBase)
  infer_instance

end CycleQ2FirstOrderSurface

end
