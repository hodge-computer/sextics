import Proposal.GeometricGenericOrbitAction
import Proposal.GeometricGenericPatchChartBinding
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.RingTheory.Localization.FractionRing

/-!
# A common native residue patch for the three translates

The function field of the native first chart gives the generic point of its closure.
The physical order-three generator preserves the chart and hence this point. Each
nonempty principal residue patch contains it. Intersecting the three inverse
translates and refining at the function point gives a common native patch.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 12000

noncomputable section

namespace CycleQ2OrbitFunctionPoint

open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem fraction_generic {R L : Type} [CommRing R] [IsDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L] (y : Spec (CommRingCat.of L)) :
    Spec.map (CommRingCat.ofHom (algebraMap R L)) y = genericPoint (Spec (CommRingCat.of R)) := by
  rw [genericPoint_eq_bot_of_affine]
  have hy : y = (⊥ : PrimeSpectrum L) := Subsingleton.elim _ _
  rw [hy]
  apply PrimeSpectrum.ext
  ext a
  change algebraMap R L a = 0 ↔ a = 0
  exact map_eq_zero_iff _ (IsFractionRing.injective R L)

theorem fixed_of_stable_chart {R L : Type} [CommRing R] [IsDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L] {T : Scheme}
    (i : Spec (CommRingCat.of R) ⟶ T) (e : T ≅ T)
    (h : e.hom '' Set.range i = Set.range i) (y : Spec (CommRingCat.of L)) :
    e.hom ((Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ i) y) =
      (Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ i) y := by
  rw [Scheme.Hom.comp_apply, fraction_generic]
  have h1 := (genericPoint_spec (Spec (CommRingCat.of R))).image i.continuous
  have h2 := (genericPoint_spec (Spec (CommRingCat.of R))).image (i ≫ e.hom).continuous
  rw [Set.image_univ] at h1 h2
  have hr : Set.range (i ≫ e.hom) = Set.range i :=
    (Set.range_comp e.hom i).trans h
  rw [hr] at h2
  exact h2.eq h1

/-- Conjugating a chart-preserving automorphism carries the parametrized chart range to itself. -/
theorem chart_range_transport {S T Z : Scheme} (v : S ≅ T) (b : S ≅ S)
    (U : S.Opens) (j : Z ≅ U.toScheme) (hb : b.hom ⁻¹ᵁ U = U) :
    (v.symm ≪≫ b ≪≫ v).hom '' Set.range (j.hom ≫ U.ι ≫ v.hom) =
      Set.range (j.hom ≫ U.ι ≫ v.hom) := by
  have hr : Set.range (j.hom ≫ U.ι ≫ v.hom) = v.hom '' (U : Set S) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨U.ι (j.hom y), (j.hom y).property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz⟩ := j.hom.surjective (⟨y,hy⟩ : U.toScheme)
      exact ⟨z, congrArg v.hom (congrArg U.ι hz)⟩
  have h : b.hom '' (U : Set S) = (U : Set S) := by
    calc
      _ = b.hom '' (b.hom ⁻¹' (U : Set S)) := congrArg (Set.image b.hom)
        (congrArg (fun K : S.Opens => (K : Set S)) hb).symm
      _ = _ := Set.image_preimage_eq _ b.hom.surjective
  have fac : v.hom ≫ (v.symm ≪≫ b ≪≫ v).hom = b.hom ≫ v.hom := by
    simp
  rw [hr, ← Set.image_comp]
  change (v.hom ≫ (v.symm ≪≫ b ≪≫ v).hom) '' (U : Set S) = _
  rw [fac]
  exact (Set.image_comp v.hom b.hom _).trans (congrArg (Set.image v.hom) h)

end CycleQ2OrbitFunctionPoint

namespace CycleQ2GenericOrbitAction

open AlgebraicGeometry CategoryTheory
open CycleQ2MonicGenericAmbientChart (K genericChartRing)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericHodgeModel (genericHodgeIso)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2HodgeEulerChartBinding (affineChart)
open CycleQ2GenericProjectiveChart (chartMorphism_zero_toAmbient chartMorphism)
open CycleQ2GenericProperGraphSupport (chart)
open CycleQ2GenericGraphFunctionStalk (chartField functionPoint)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeFrameResidue (spatialNormal spatialNormal_ne_zero)
open CycleQ2NativeNormalResidue (Patch evaluatePatch)
open CycleQ2UniversalWeightedDeRham (W)
open CycleQ2NormalWeightedCotangent (A Cubic cubicIso)
open CycleQ2NativeResidueOffGraph (patchInclusion exists_frame_patch)

/-- The function point of the first chart lies in every nonempty native normal patch. -/
theorem functionPoint_mem_patch (s : A) (hs : s ≠ 0) :
    Set.range functionPoint ⊆ ((patchInclusion s).opensRange : Set genericAmbient) := by
  rintro _ ⟨y,rfl⟩
  let e := Spec.map (CommRingCat.ofHom (evaluatePatch s hs).toRingHom)
  let x := e (default : Spec (CommRingCat.of W))
  let j := Spec.map (CommRingCat.ofHom (algebraMap A (Patch s))) ≫
    Spec.map (CommRingCat.ofHom ((algebraMap Cubic A).comp cubicIso.toRingHom))
  let U := chart ⁻¹ᵁ (patchInclusion s).opensRange
  change Spec.map (CommRingCat.ofHom (algebraMap genericChartRing chartField)) y ∈ U
  rw [CycleQ2OrbitFunctionPoint.fraction_generic]
  apply ((genericPoint_spec (Spec (CommRingCat.of genericChartRing))).mem_open_set_iff U.isOpen).mpr
  exact ⟨j x, Set.mem_univ _, ⟨x, rfl⟩⟩

theorem stable_native_chart (b : CycleQ2GeometricHodgeThreefold.threefold coeff ≅
      CycleQ2GeometricHodgeThreefold.threefold coeff)
    (hb : b.hom ⁻¹ᵁ coordinateOpen coeff 0 = coordinateOpen coeff 0) :
    (genericHodgeIso.symm ≪≫ b ≪≫ genericHodgeIso).hom '' Set.range chart = Set.range chart := by
  have hci : (affineChart coeff 0).inv ≫ (coordinateOpen coeff 0).ι ≫ genericHodgeIso.hom = chart :=
    (Category.assoc _ _ _).symm.trans chartMorphism_zero_toAmbient
  have hr := congrArg (fun a : Spec (CommRingCat.of genericChartRing) ⟶ genericAmbient =>
    Set.range a) hci
  exact ((congrArg (Set.image (genericHodgeIso.symm ≪≫ b ≪≫ genericHodgeIso).hom) hr).symm.trans
    (CycleQ2OrbitFunctionPoint.chart_range_transport genericHodgeIso b
      (coordinateOpen coeff 0) (affineChart coeff 0).symm hb)).trans hr

theorem generator_stable_chart : generator.hom '' Set.range chart = Set.range chart :=
  stable_native_chart (modelIso coeff primitive primitive_root.pow_eq_one)
    (model_preimage_coordinate coeff primitive primitive_root.pow_eq_one 0)

theorem generator_fixed (y : Spec (CommRingCat.of chartField)) :
    generator.hom (functionPoint y) = functionPoint y :=
  CycleQ2OrbitFunctionPoint.fixed_of_stable_chart chart generator generator_stable_chart y

theorem smaller_patch_of_fixed (g : genericAmbient ⟶ genericAmbient)
    (hg : ∀ y : Spec (CommRingCat.of chartField), g (functionPoint y) = functionPoint y)
    (large : A) (hlarge : large ≠ 0) :
    let U := (patchInclusion (large * spatialNormal)).opensRange
    ∃ f : A, f ≠ 0 ∧ (patchInclusion (f * spatialNormal)).opensRange ≤
      U ⊓ g ⁻¹ᵁ U ⊓ (g ≫ g) ⁻¹ᵁ U := by
  apply exists_frame_patch
  rintro _ ⟨y,rfl⟩
  let U := (patchInclusion (large * spatialNormal)).opensRange
  have hy : functionPoint y ∈ U :=
    functionPoint_mem_patch _ (mul_ne_zero hlarge spatialNormal_ne_zero) (Set.mem_range_self y)
  refine ⟨⟨hy, ?_⟩, ?_⟩
  · change g (functionPoint y) ∈ U
    simpa only [hg] using hy
  · change g (g (functionPoint y)) ∈ U
    simpa only [hg] using hy

/-- In particular, start with a prescribed nonempty frame patch and shrink for the full orbit. -/
theorem exists_smaller_orbit_patch (large : A) (hlarge : large ≠ 0) :
    let U := (patchInclusion (large * spatialNormal)).opensRange
    ∃ g : A, g ≠ 0 ∧ (patchInclusion (g * spatialNormal)).opensRange ≤
      U ⊓ generator.hom ⁻¹ᵁ U ⊓ (generator.hom ≫ generator.hom) ⁻¹ᵁ U :=
  smaller_patch_of_fixed generator.hom generator_fixed large hlarge

end CycleQ2GenericOrbitAction
#print axioms CycleQ2GenericOrbitAction.functionPoint_mem_patch
#print axioms CycleQ2GenericOrbitAction.generator_fixed
#print axioms CycleQ2GenericOrbitAction.exists_smaller_orbit_patch

end
