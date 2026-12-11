import Proposal.GeometricSmoothSurfaceGysin
import HodgeComputer.Constructions.CechDeRham.RegularImmersionCharts
import HodgeComputer.Constructions.CechDeRham.ResidueTraceBinding

/-!
# The supported class of a smooth surface in the shared Čech–de Rham model

A smooth surface closed in a smooth fourfold over a field of characteristic zero has a
differential chart around each of its points: two equations generating its ideal whose
differentials are part of a basis of the Kähler differentials. The shared atlas construction
then gives the supported fundamental class of the surface in degree four, as an element of
the supported cohomology groups of `HodgeComputer.CechDeRham`. Its image in de Rham
cohomology restricts to zero on every scheme mapping into the complement of the surface.

Prepared for fqlx with AI assistance (Claude). See solution.md.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2SurfaceAtlasClass

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2ClosedGraphSupport (complement)

variable {k : Type} [Field k] [CharZero k] {X Y : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ Spec (CommRingCat.of k))
  (i : X ⟶ Y) [IsClosedImmersion i] (hi : i ≫ q = p)
  [SmoothOfRelativeDimension 2 p] [SmoothOfRelativeDimension 4 q]

omit [CharZero k] in
include hi in
/-- Around each point of a smooth surface closed in a smooth fourfold there is an affine
chart on which the surface is cut out by two members of a system of differential
coordinates. -/
theorem exists_differentialChart (x : X) :
    ∃ V : Y.Opens, i x ∈ V ∧ Nonempty (DifferentialChart q i.ker 0 V) := by
  obtain ⟨U, f, g, hxU, -, hframe, heq⟩ :=
    CycleQ2SmoothSurfaceGysin.exists_chart p q i hi x ⊤ trivial
  obtain ⟨T, e, hxT, w, ⟨b, hb⟩, hw0, hw1⟩ :=
    CycleQ2SmoothSurfaceGysin.adapted_chart p q i hi ⟨U, f, g, hframe, heq⟩ x hxU
  have hrange : Set.range ![w 0, w 1] = ({w 0, w 1} : Set Γ(Y, T.1)) := by
    ext y
    constructor
    · rintro ⟨n, rfl⟩
      fin_cases n
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact ⟨0, h.symm⟩
      · exact ⟨1, (Set.mem_singleton_iff.mp h).symm⟩
  have hideal : i.ker.ideal T = Ideal.span (Set.range ![w 0, w 1]) := by
    rw [hrange, hw0, hw1, ← i.ker.map_ideal (U := T) (V := U) e, ← heq, Ideal.map_span,
      Set.image_pair]
    rfl
  let b' : Module.Basis (Fin 4) (Sec q T.1) (KaehlerDifferential k (Sec q T.1)) := b
  have hb' : ∀ j, b' j = KaehlerDifferential.D k (Sec q T.1) (w j) := hb
  refine ⟨T.1, hxT, ⟨{
    isAffine := T.2
    generators := ![w 0, w 1]
    ideal_eq := hideal
    coordinates := ⟨2, b'.reindex (finSumFinEquiv (m := 2) (n := 2)).symm, fun l ↦ ?_⟩ }⟩⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm]
  fin_cases l
  · exact hb' 0
  · exact hb' 1

omit [Field k] [CharZero k] in
/-- The complement of a closed immersion is the complement of the support of its ideal
sheaf. -/
theorem mem_complement_iff {Z W : Scheme.{0}} (j : Z ⟶ W) [IsClosedImmersion j] (y : W) :
    y ∈ complement j ↔ y ∉ j.ker.support := by
  have h : (j.ker.support : Set W) = Set.range j :=
    (Scheme.Hom.support_ker j).trans j.isClosedEmbedding.isClosed_range.closure_eq
  change y ∈ (Set.range j)ᶜ ↔ y ∉ (j.ker.support : Set W)
  rw [h]
  rfl

variable [Y.IsSeparated] [CompactSpace Y]
variable (hY : Nonempty (FinAffineCover Y))
variable (hW : Nonempty (FinAffineCover (complement i).toScheme))

omit [CharZero k] [Y.IsSeparated] in
include hi hW in
/-- A finite atlas of differential charts and charts in the complement. -/
theorem exists_atlas :
    ∃ V : FinAffineCover Y, ∀ l : Fin V.m, V.open_ l ≤ complement i ∨
      Nonempty (DifferentialChart q i.ker 0 (V.open_ l)) := by
  refine exists_differentialAtlas q i.ker (complement i) (Classical.choice hW) ?_
  intro y hy
  have hy' : y ∈ Set.range i := by
    by_contra h
    exact hy h
  obtain ⟨x, rfl⟩ := hy'
  exact exists_differentialChart p q i hi x

/-- The chosen finite atlas of the surface. -/
def atlas : FinAffineCover Y := (exists_atlas p q i hi hW).choose

omit [CharZero k] [Y.IsSeparated] in
/-- Every chart of the chosen atlas is a differential chart or lies in the complement. -/
theorem atlas_chart (l : Fin (atlas p q i hi hW).m) :
    (atlas p q i hi hW).open_ l ≤ complement i ∨
      Nonempty (DifferentialChart q i.ker 0 ((atlas p q i hi hW).open_ l)) :=
  (exists_atlas p q i hi hW).choose_spec l

/-- The supported fundamental class of a smooth surface closed in a smooth fourfold. On
each chart of the atlas it is the normalized class of the two local equations. -/
def supportedClass :
    H_dR_support (j := (complement i).ι) (sX := q) rfl hY hW 4 :=
  letI : Smooth q := SmoothOfRelativeDimension.smooth 4 q
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  atlasFundamentalClass q i.ker (atlas p q i hi hW) (complement i) (Classical.choice hW)
    (q := 0) (atlas_chart p q i hi hW) (mem_complement_iff i) hY hW

/-- The class of the surface in the de Rham cohomology of the fourfold. -/
def ordinaryClass : H_dR q hY 4 :=
  H_dR_support_to_H_dR (j := (complement i).ι) (sX := q) rfl hY hW 4
    (supportedClass p q i hi hY hW)

/-- The class of the surface restricts to zero on every scheme over the fourfold whose
image avoids the surface. -/
theorem pullback_ordinaryClass_eq_zero {M : Scheme.{0}} [M.IsSeparated]
    {sM : M ⟶ Spec (CommRingCat.of k)} (f : M ⟶ Y) (hf : f ≫ q = sM)
    (hM : Nonempty (FinAffineCover M)) (hfW : ∀ z : M, f z ∈ complement i) :
    H_dR_pullback hf hM hY 4 (ordinaryClass p q i hi hY hW) = 0 := by
  let g : M ⟶ (complement i).toScheme :=
    IsOpenImmersion.lift (complement i).ι f (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hfW z)
  have hg : g ≫ (complement i).ι = f := IsOpenImmersion.lift_fac _ _ _
  exact H_dR_pullback_support_to_H_dR_of_factor hf rfl hg hY hW hM 4
    (supportedClass p q i hi hY hW)

end CycleQ2SurfaceAtlasClass

end

#print axioms CycleQ2SurfaceAtlasClass.exists_differentialChart
#print axioms CycleQ2SurfaceAtlasClass.supportedClass
#print axioms CycleQ2SurfaceAtlasClass.pullback_ordinaryClass_eq_zero
