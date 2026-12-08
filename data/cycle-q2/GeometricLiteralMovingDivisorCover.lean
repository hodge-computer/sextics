import Proposal.GeometricLiteralNativeGaugeSections
import Proposal.GeometricSeedProjectiveImageCocycle
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! The native coordinate charts and matrix pivots cover the marked surface.
Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle

namespace CycleQ2SeedSectionInvertible

section UnitIdeal

variable {R S : Type*} [CommRing R] [CommRing S]

theorem span_map_top {ι : Type*} (a : ι → R)
    (ha : Ideal.span (Set.range a) = ⊤) (φ : R →+* S) :
    Ideal.span (Set.range (fun i => φ (a i))) = ⊤ := by
  have h := congrArg (Ideal.map φ) ha
  simpa only [Ideal.map_span, ← Set.range_comp, Ideal.map_top, Function.comp_def] using h

theorem exists_unit_of_span_top {ι : Type*} [IsLocalRing R] (a : ι → R)
    (ha : Ideal.span (Set.range a) = ⊤) : ∃ i, IsUnit (a i) := by
  classical
  by_contra! h
  have hle : Ideal.span (Set.range a) ≤ IsLocalRing.maximalIdeal R := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal (R := R) (a i)).mpr (h i)
  have hone : (1 : R) ∈ IsLocalRing.maximalIdeal R := hle (by rw [ha]; trivial)
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

end UnitIdeal

def pivotOpen (i : Fin 3) (p : Fin 3 × Fin 3) : Surface.Opens :=
  Surface.basicOpen (sectionMatrix i (Patch i) le_rfl p.1 p.2)

theorem pivotOpen_le (i : Fin 3) (p : Fin 3 × Fin 3) : pivotOpen i p ≤ Patch i :=
  Surface.basicOpen_le _

end CycleQ2SeedSectionInvertible

namespace CycleQ2LiteralMovingDivisorChern

open CycleQ2SeedSectionInvertible CycleQ2LiteralNativeGaugeSections CycleQ2LiteralProjectiveIntersections

abbrev VertexIndex := Vertex × (Fin 3 × Fin 3)

def pivotCover (a : VertexIndex) : Surface.Opens := cover a.1 ⊓ pivotOpen a.1.2 a.2

theorem cover_le_patch (v : Vertex) : cover v ≤ Patch v.2 := by
  rw [cover, CycleQ2ProjectiveCartierIdeal.refinedOpen_eq]
  refine inf_le_right.trans ?_
  obtain ⟨i,j⟩ := v
  fin_cases j <;> exact le_rfl

theorem pivotCover_covers : (⨆ a, pivotCover a) = ⊤ := by
  apply top_unique
  intro x _
  have hx : x ∈ ⨆ v, cover v := by rw [cover_covers]; trivial
  obtain ⟨v, hv⟩ := Opens.mem_iSup.mp hx
  have hi := cover_le_patch v hv
  let i := v.2
  let φ : AffineRing i →+* Surface.presheaf.stalk x :=
    (Surface.presheaf.germ (Patch i) x hi).hom.comp (chartSectionMap i (Patch i) le_rfl)
  have hspan := span_map_top (fun p : Fin 3 × Fin 3 =>
    (chartFactorData i).matrix p.1 p.2) (chartFactorData i).entries_generate φ
  obtain ⟨p, hp⟩ := exists_unit_of_span_top _ hspan
  exact Opens.mem_iSup.mpr ⟨(v,p), hv, (Surface.mem_basicOpen _ x hi).mpr hp⟩

end CycleQ2LiteralMovingDivisorChern

end

#print axioms CycleQ2LiteralMovingDivisorChern.pivotCover_covers
