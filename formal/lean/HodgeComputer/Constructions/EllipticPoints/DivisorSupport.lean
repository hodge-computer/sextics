import HodgeComputer.Constructions.EllipticPoints.Fourfold
import HodgeComputer.Constructions.EllipticPoints.OpenRestriction
import HodgeComputer.Constructions.EllipticPoints.ChartSupport

/-!
# Support on a hypersurface of the projective sextic

We prove the support criterion for every global algebraic de Rham class
whose restriction to the branch-free chart is the specified class. The
formulation via the mapping fiber also gives an actual lift with support.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory TopologicalSpace HodgeComputer.CechDeRham Forms
open EllipticPoints.Affine

abbrev Cohomology (n : ℤ) := H_dR base covered n

namespace Section
variable (s : Section)
abbrev inclusion := incl s.value_mem s.pos

theorem overBase : s.inclusion ≫ base = specBase ℂ (Part s.value) := incl_over _ _
theorem range : s.inclusion.opensRange = s.complement := Proj.opensRange_awayι _ _ _ _

end Section

variable {n : ℤ}

/-- Divisor support witnessed by the complement of a hypersurface section. -/
def DivisorSupport (r : Cohomology n) : Prop := ∃ s : Section,
  Vanishes s.overBase (cover (Part s.value)) r

/-- The equivalent formulation by lifting to cohomology with support. -/
theorem divisorSupport_iff_lift (r : Cohomology n) :
    DivisorSupport r ↔ ∃ s : Section, Lifts s.overBase (cover (Part s.value)) r :=
  exists_congr fun s => vanishes_iff_lifts s.overBase (cover (Part s.value)) r

/-- Vanishing on any nonempty open admitting a finite affine cover suffices. -/
theorem support_of_open {Y : Scheme} [Y.IsSeparated] {sY : Y ⟶ Spec (CommRingCat.of ℂ)}
    {i : Y ⟶ X} [IsOpenImmersion i] (hi : i ≫ base = sY) (hY : Nonempty (FinAffineCover Y))
    (hne : i.opensRange ≠ ⊥) {r : Cohomology n}
    (h : Vanishes hi hY r) : DivisorSupport r := by
  obtain ⟨s,hs⟩ := refine_open hne
  refine ⟨s, vanishes_mono hi s.overBase (cover (Part s.value)) ?_ h⟩
  rw [s.range]
  exact hs.trans (inf_le_left.trans inf_le_left)

/-- Every nonempty principal open in a chart gives a nonempty open of X. -/
theorem chart_range {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    (e : space A ⟶ X) [IsOpenImmersion e] {a : A} (ha : a ≠ 0) :
    (specMap (away ℂ a) ≫ e).opensRange ≠ ⊥ := by
  obtain ⟨_,x,rfl⟩ := (Opens.ne_bot_iff_nonempty _).mp (principal_nonempty ℂ ha)
  exact (Opens.ne_bot_iff_nonempty _).mpr ⟨_,x,rfl⟩

/-- The nonempty intersection with an arbitrary divisor complement
contains a nonempty principal open in the chosen chart. -/
theorem shrink {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    (e : space A ⟶ X) [IsOpenImmersion e] (V : X.Opens) (hV : V ≠ ⊥) :
    ∃ a : A, a ≠ 0 ∧ (specMap (away ℂ a) ≫ e).opensRange ≤ V := by
  have hr : e.opensRange ≠ ⊥ := (Opens.ne_bot_iff_nonempty _).mpr
    ⟨_,Classical.choice (inferInstanceAs (Nonempty (PrimeSpectrum A))),rfl⟩
  obtain ⟨x,hx⟩ := Scheme.Hom.mem_opensRange.mp (contains_generic hr)
  have hx' : x ∈ e ⁻¹ᵁ V := by change e x ∈ V; rw [hx]; exact contains_generic hV
  obtain ⟨a,ha,hle⟩ := principal_inside ℂ ((Opens.ne_bot_iff_nonempty _).mpr ⟨x,hx'⟩)
  refine ⟨a,ha,?_⟩
  rintro z ⟨y,rfl⟩
  exact hle (show specMap (away ℂ a) y ∈ (specMap (away ℂ a)).opensRange from ⟨y,rfl⟩)

theorem support_iff_chart {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    (e : space A ⟶ X) [IsOpenImmersion e] (he : e ≫ base = specBase ℂ A)
    (r : Cohomology n) (w : (deRhamComplex ℂ A).H n)
    (hw : H_dR_pullback he (cover A) covered n r = affineClass ℂ A n w) :
    DivisorSupport r ↔ ∃ a : A, a ≠ 0 ∧ (deRhamComplexMap (away ℂ a)).mapH n w = 0 := by
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨a,ha,hle⟩ := shrink e s.complement s.nonempty
    refine ⟨a,ha,(restrict_chart e he r w hw a).mp (vanishes_mono s.overBase
      (j := specMap (away ℂ a) ≫ e)
      (show _ = specBase ℂ (Localization.Away a) from by rw [Category.assoc,he,specOver])
      (cover (Localization.Away a)) ?_ hs)⟩
    rw [s.range]
    exact hle
  · rintro ⟨a,ha,h⟩
    exact support_of_open _ _ (chart_range e ha) ((restrict_chart e he r w hw a).mpr h)

variable (χ : ℂ) (hχ : χ^6 = -1)

abbrev patchMap : space R ⟶ space (Part (c 0)) := specMap (toChart χ hχ)

instance patchIso : IsIso (patchMap χ hχ) := by
  let e := (chartIso χ hχ).toRingEquiv.toCommRingCatIso
  exact inferInstanceAs (IsIso (Spec.map e.hom))

/-- Spec R[1/w] as an open subscheme of the specified Proj. -/
abbrev embedding : space U ⟶ X := specMap j ≫ patchMap χ hχ ≫ incl (c_mem 0) (by decide)

instance open_embedding : IsOpenImmersion (embedding χ hχ) := by
  have : IsOpenImmersion (specMap j) := principal_immersion ℂ W
  unfold embedding
  infer_instance

theorem embedding_over : embedding χ hχ ≫ base = specBase ℂ U := by
  rw [embedding, Category.assoc, Category.assoc, incl_over, patchMap, specOver, specOver]

/-- The projective divisor-support statement for any global class restricting
to the computed residue in the affine chart. -/
theorem divisor_support (r : Cohomology 4)
    (h : H_dR_pullback (embedding_over χ hχ) (cover _) covered 4 r =
      affineClass ℂ U 4 (regularClass χ)) : Solvable ↔ DivisorSupport r :=
  (principal_support χ hχ).trans (support_iff_chart _ (embedding_over χ hχ) r _ h).symm

end EllipticPoints.Projective
