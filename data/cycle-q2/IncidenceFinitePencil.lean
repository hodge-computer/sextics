import Proposal.GeometricMarkedProjectionSurvives
import Proposal.IncidenceLocalCurve
import Proposal.GeometricAffineResidueEvaluation
import HodgeComputer.Constructions.CechDeRham.KunnethPullback
import HodgeComputer.Constructions.CechDeRham.LaurentTensor
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeComputer.Constructions.CechDeRham.LaurentTrace
import HodgeComputer.Constructions.CechDeRham.LaurentRationalCurve
import HodgeComputer.Constructions.CechDeRham.LaurentComponent

/-!
# The marked boundary pencil over the local time rings

The two linear forms avoiding the projected boundary give a finite map on
the base change of the whole closure to each missing time stalk. Both
affine charts and their original linear forms survive this base change.

Prepared for fqlx with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceBoundaryProjection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

section BaseChange

variable {Z C T S A : Scheme.{0}} [IsAffine S] [IsAffine A]
  (c : C ⟶ S) (t : T ⟶ S) (e : Z ⟶ pullback c t) [IsAffineHom e]
  (p : Z ⟶ C) (hp : e ≫ pullback.fst c t = p) (u : A ⟶ C)

include hp in
/-- Affineness over the target after an arbitrary affine change of time base. -/
theorem target_affine :
    IsAffineHom (pullback.fst p u ≫ e ≫ pullback.snd c t) := by
  let P := pullback.fst c t
  let l := pullback.lift (pullback.fst p u ≫ e) (pullback.snd p u)
    (show (pullback.fst p u ≫ e) ≫ P = pullback.snd p u ≫ u by
      rw [Category.assoc, show e ≫ P = p from hp, pullback.condition])
  have hl : IsPullback (pullback.fst p u) l e (pullback.fst P u) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback P u)
    rw [show l ≫ pullback.snd P u = pullback.snd p u from pullback.lift_snd _ _ _,
      show e ≫ P = p from hp]
    exact IsPullback.of_hasPullback p u
  let : IsAffineHom l := MorphismProperty.of_isPullback hl inferInstance
  have hs : IsPullback (pullback.snd P u)
      (pullback.fst P u ≫ pullback.snd c t) (u ≫ c) t :=
    (IsPullback.of_hasPullback P u).flip.paste_vert (IsPullback.of_hasPullback c t)
  let : IsAffineHom (u ≫ c) := isAffineHom_of_isAffine _
  let : IsAffineHom (pullback.fst P u ≫ pullback.snd c t) :=
    MorphismProperty.of_isPullback hs inferInstance
  rw [← Category.assoc, hl.w, Category.assoc]
  infer_instance

end BaseChange

private theorem fiber_dimension {Z C : Scheme.{0}} (p : Z ⟶ C) (B : Set Z)
    (hdim : topologicalKrullDim B ≤ 1) (x : C) (hx : p ⁻¹' {x} ⊆ B) :
    topologicalKrullDim (p.fiber x) ≤ 1 := by
  let g : p.fiber x → B := fun z => ⟨p.fiberι x z, hx (p.fiberHomeo x z).property⟩
  have hg : IsInducing g := IsInducing.subtypeVal.of_comp_iff.mp
    (p.fiberι x).isEmbedding.isInducing
  exact hg.topologicalKrullDim_le.trans hdim

open CycleQ2LiteralIncidenceRelativeSpread CycleQ2LiteralIncidenceNormalizedSlice
  CycleQ2LiteralIncidenceRelativeCompletion CycleQ2LiteralIncidenceGenericCorrespondence
  CycleQ2GenericSmoothCurveGraph
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericHodgeModel (genericHodgeIso)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2LiteralIncidenceRelativeCorrespondence (ambientStructure)
open CycleQ2MarkedClosureBoundaryDimension (boundary_dimensions boundary_eq_time_preimage)
open CycleQ2MarkedBoundaryPencil (exists_time_neighborhood)

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c]

include hc in
/-- Every scheme-theoretic fiber added to the marked closure has dimension at most one. -/
theorem special_fiber_dimension
    (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t)) (x : C) (hx : x ∉ Set.range j) :
    let m := fromTest V t r j a ha
    topologicalKrullDim ((m.imageι ≫ toCurve V t r).fiber x) ≤ 1 := by
  let m := fromTest V t r j a ha
  refine fiber_dimension (m.imageι ≫ toCurve V t r) (Set.range m.toImage)ᶜ
    (boundary_dimensions V t r c j a ha hc hs).1 x ?_
  rw [boundary_eq_time_preimage V t r c j a ha]
  exact Set.preimage_mono (Set.singleton_subset_iff.mpr hx)

open CycleQ2RelativeHodgePencil (lineMap productMap productMap_fst productMap_snd
  preimage_zero preimage_infinity)
open CycleQ2LaurentProjectiveLine (openZero openInfinity)

local notation "L" => CycleQ2ProjectiveLineStructure.structureMap genericField

/-- The pencil gives a finite projection to the relative projective line.
The two standard open sets pull back to the prescribed homogeneous opens,
and the second projection is the map of their common pencil. -/
def HasProjection {N A : Scheme.{0}} (p : N ⟶ C) (q : N ⟶ threefold coeff)
    (u : A ⟶ C) (a₀ a₁ : Fin 4 → genericField) : Prop :=
  ∃ f : pullback p u ⟶ pullback (u ≫ c) (L),
    IsFinite f ∧ f ≫ pullback.fst _ _ = pullback.snd p u ∧
    f ⁻¹ᵁ (pullback.snd (u ≫ c) (L) ⁻¹ᵁ openZero genericField) =
      pullback.fst p u ⁻¹ᵁ (q ⁻¹ᵁ linearOpen coeff a₀) ∧
    f ⁻¹ᵁ (pullback.snd (u ≫ c) (L) ⁻¹ᵁ openInfinity genericField) =
      pullback.fst p u ⁻¹ᵁ (q ⁻¹ᵁ linearOpen coeff a₁) ∧
    ∃ h, f ≫ pullback.snd _ _ = lineMap coeff (pullback.fst p u ≫ q) a₀ a₁ h

omit [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] in
theorem projection_over_affine {N A : Scheme.{0}} [IsAffine A]
    (ν : N ⟶ (fromTest V t r j a ha).image) [IsFinite ν]
    (a₀ a₁ : Fin 4 → genericField) (W : C.Opens)
    (hW : ((fromTest V t r j a ha).imageι ≫ toCurve V t r) ⁻¹ᵁ W ≤
      ((fromTest V t r j a ha).imageι ≫ target V t r c hc ≫ genericHodgeIso.inv) ⁻¹ᵁ
        (linearOpen coeff a₀ ⊔ linearOpen coeff a₁))
    (u : A ⟶ C) (hu : ∀ y, u y ∈ W) :
    let m := fromTest V t r j a ha
    HasProjection c (ν ≫ m.imageι ≫ toCurve V t r)
      (ν ≫ m.imageι ≫ target V t r c hc ≫ genericHodgeIso.inv) u a₀ a₁ := by
  let m := fromTest V t r j a ha
  let p := ν ≫ m.imageι ≫ toCurve V t r
  let q := ν ≫ m.imageι ≫ target V t r c hc ≫ genericHodgeIso.inv
  let e := ν ≫ m.imageι ≫ embeddingGeneric V t r c hc
  let y := pullback.snd ambientStructure CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint
  let : IsAffineHom e :=
    inferInstanceAs (IsAffineHom (ν ≫ m.imageι ≫ embeddingGeneric V t r c hc))
  have hp : e ≫ pullback.fst c y = p := by
    simp only [e, p, y, Category.assoc, embeddingGeneric_toCurve]
  have hq : e ≫ pullback.snd c y ≫ genericHodgeIso.inv = q := by
    simp only [e, q, y, Category.assoc, embeddingGeneric_toAmbient_assoc]
  let q' := pullback.fst p u ≫ q
  let : IsAffineHom q' := by
    let : IsAffineHom (pullback.fst p u ≫ e ≫ pullback.snd c y) := target_affine c y e p hp u
    have h : IsAffineHom ((pullback.fst p u ≫ e ≫ pullback.snd c y) ≫ genericHodgeIso.inv) :=
      inferInstance
    simpa only [Category.assoc, hq] using h
  let : IsProper p := inferInstanceAs (IsProper (ν ≫ m.imageι ≫ toCurve V t r))
  let : IsProper (pullback.snd p u) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p u) inferInstance
  have he : p ≫ c = q ≫ toBase coeff := by
    rw [← hp, ← hq, Category.assoc e, Category.assoc e, Category.assoc (pullback.snd c y),
      CycleQ2GenericHodgeModel.genericHodgeIso_inv_over, pullback.condition]
  have hpq : pullback.snd p u ≫ u ≫ c = q' ≫ toBase coeff := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc, he, ← Category.assoc]
  have hcover : ∀ z : (pullback p u : Scheme.{0}), q' z ∈ linearOpen coeff a₀ ⊔ linearOpen coeff a₁ := by
    intro z
    have hz : (pullback.fst p u ≫ p) z ∈ W := by
      rw [pullback.condition]
      exact hu _
    exact hW (show (m.imageι ≫ toCurve V t r) (ν (pullback.fst p u z)) ∈ W from hz)
  exact ⟨productMap coeff (u ≫ c) (pullback.snd p u) q' hpq a₀ a₁ hcover,
    CycleQ2RelativeHodgePencil.finite coeff (u ≫ c) (pullback.snd p u) q' hpq a₀ a₁ hcover,
    productMap_fst coeff (u ≫ c) (pullback.snd p u) q' hpq a₀ a₁ hcover,
    preimage_zero coeff (u ≫ c) (pullback.snd p u) q' hpq a₀ a₁ hcover,
    preimage_infinity coeff (u ≫ c) (pullback.snd p u) q' hpq a₀ a₁ hcover,
    hcover, productMap_snd coeff (u ≫ c) (pullback.snd p u) q' hpq a₀ a₁ hcover⟩

/-- One pair of constant linear forms works for every boundary point and for
every finite model over the closure. For any affine local base specializing
to a missing time point the projection is finite on the entire base change. -/
theorem exists_projection
    (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t)) :
    let m := fromTest V t r j a ha
    ∃ a₀ a₁ : Fin 4 → genericField, ∀ {N : Scheme.{0}} (ν : N ⟶ m.image) [IsFinite ν],
      ∀ {R : CommRingCat.{0}} [IsLocalRing R] (u : Spec R ⟶ C),
      u (IsLocalRing.closedPoint R) ∉ Set.range j →
      HasProjection c (ν ≫ m.imageι ≫ toCurve V t r)
        (ν ≫ m.imageι ≫ target V t r c hc ≫ genericHodgeIso.inv) u a₀ a₁ := by
  obtain ⟨a₀, a₁, W, hcov, hW⟩ := exists_time_neighborhood V t r c hc j a ha hs
  refine ⟨a₀, a₁, ?_⟩
  intro N ν _ R _ u hu
  refine projection_over_affine V t r c hc j a ha ν a₀ a₁ W hW u ?_
  intro z
  apply ((IsLocalRing.specializes_closedPoint z).map u.continuous).mem_open W.isOpen
  have hx : u (IsLocalRing.closedPoint R) ∈ j.opensRange ⊔ W := by rw [hcov]; trivial
  exact hx.resolve_left hu

/-- The simultaneous projection applies in particular over the actual time
stalks of the proper curve. The finite model can be the closure itself or
its given relative normalization. -/
theorem exists_stalk_projection
    (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t)) :
    let m := fromTest V t r j a ha
    ∃ a₀ a₁ : Fin 4 → genericField, ∀ x : C, x ∉ Set.range j →
      topologicalKrullDim ((m.imageι ≫ toCurve V t r).fiber x) ≤ 1 ∧
      ∀ {N : Scheme.{0}} (ν : N ⟶ m.image) [IsFinite ν],
        HasProjection c (ν ≫ m.imageι ≫ toCurve V t r)
          (ν ≫ m.imageι ≫ target V t r c hc ≫ genericHodgeIso.inv) (C.fromSpecStalk x) a₀ a₁ := by
  obtain ⟨a₀, a₁, h⟩ := exists_projection V t r c hc j a ha hs
  refine ⟨a₀, a₁, fun x hx => ⟨special_fiber_dimension V t r c hc j a ha hs x hx, ?_⟩⟩
  intro N ν _
  apply h ν (C.fromSpecStalk x)
  rwa [Scheme.fromSpecStalk_closedPoint]

end CycleQ2IncidenceBoundaryProjection

#print axioms CycleQ2IncidenceBoundaryProjection.special_fiber_dimension
#print axioms CycleQ2IncidenceBoundaryProjection.exists_stalk_projection
end

/-!
## Compatible pencils over all omitted points

The marked pencil covers the closure above an open neighborhood of all
missing points of the parameter curve. When there is a missing point,
this open also contains the generic point. On each base change the line
coordinate factors through the same open of the threefold. Uniqueness of
that factorization gives equality of the two line coordinates on the
generic fiber, while the projections to the base agree by construction.
-/

noncomputable section
namespace CycleQ2IncidenceBoundaryProjection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CycleQ2IncidenceBoundaryGenericFiber
open CycleQ2LiteralIncidenceRelativeSpread CycleQ2LiteralIncidenceNormalizedSlice
  CycleQ2LiteralIncidenceRelativeCompletion CycleQ2LiteralIncidenceGenericCorrespondence
  CycleQ2GenericSmoothCurveGraph
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericHodgeModel (genericHodgeIso)
open CycleQ2HodgeBoundaryPencil (linearOpen pencil)
open CycleQ2RelativeHodgePencil (lineMap)
open CycleQ2LiteralIncidenceRelativeCorrespondence (ambientStructure)
open CycleQ2MarkedBoundaryPencil (exists_time_neighborhood)

private theorem lineMap_comp {k : Type} [Field k] [Infinite k]
    (φ : CycleQ2GenericSexticGradient.CoeffRing →+* k) {X Y : Scheme.{0}}
    (e : X ⟶ Y) (q : Y ⟶ threefold φ) (q' : X ⟶ threefold φ)
    (he : e ≫ q = q') (a b : Fin 4 → k)
    (h : ∀ y, q y ∈ linearOpen φ a ⊔ linearOpen φ b)
    (h' : ∀ x, q' x ∈ linearOpen φ a ⊔ linearOpen φ b) :
    e ≫ lineMap φ q a b h = lineMap φ q' a b h' := by
  let O := linearOpen φ a ⊔ linearOpen φ b
  have hq : Set.range q ⊆ Set.range O.ι := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨q y, h y⟩, rfl⟩
  have hq' : Set.range q' ⊆ Set.range O.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨q' x, h' x⟩, rfl⟩
  change e ≫ IsOpenImmersion.lift O.ι q hq ≫ pencil φ a b =
    IsOpenImmersion.lift O.ι q' hq' ≫ pencil φ a b
  rw [← Category.assoc]
  refine congrArg (fun f => f ≫ pencil φ a b) ?_
  apply (cancel_mono O.ι).1
  rw [Category.assoc, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac, he]

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V)

local notation "M" => fromTest V t r j a ha
local notation "L" => CycleQ2ProjectiveLineStructure.structureMap genericField

/-- The actual projection from the finite model to the monic threefold. -/
def spatialMap {N : Scheme.{0}} (ν : N ⟶ (M).image) : N ⟶ threefold coeff :=
  ν ≫ (M).imageι ≫ target V t r c hc ≫ genericHodgeIso.inv

@[reassoc]
theorem spatialMap_over {N : Scheme.{0}} (ν : N ⟶ (M).image) :
    spatialMap V t r c hc j a ha ν ≫ toBase coeff =
      (ν ≫ (M).imageι ≫ toCurve V t r) ≫ c := by
  have h : target V t r c hc ≫ pullback.snd ambientStructure
      CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint = toCurve V t r ≫ c := by
    rw [← embeddingGeneric_toAmbient V t r c hc, Category.assoc, ← pullback.condition,
      ← Category.assoc, embeddingGeneric_toCurve]
  simp only [spatialMap, Category.assoc, CycleQ2GenericHodgeModel.genericHodgeIso_inv_over]
  exact congrArg (fun f => ν ≫ (M).imageι ≫ f) h

variable [IsIntegral C] [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c]

include hc in
/-- The projection of the common generic fiber and its extensions to each
local model commute in both coordinates after passing to the fraction field.
The second projection remembers the two linear forms defining the pencil. -/
theorem exists_simultaneous_projection_linear (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
    {N : Scheme.{0}} (ν : N ⟶ (M).image) [IsFinite ν] (x₀ : C) (hx₀ : x₀ ∉ j.opensRange) :
    let p := ν ≫ (M).imageι ≫ toCurve V t r
    let q := spatialMap V t r c hc j a ha ν
    ∃ P : XL c p ⟶ pullback (fromGeneric c ≫ c) (L),
      IsFinite P ∧ P ≫ pullback.fst _ _ = pullback.snd p (fromGeneric c) ∧
      (∃ a₀ a₁ : Fin 4 → genericField, ∃ h,
        P ≫ pullback.snd _ _ = lineMap coeff (pullback.fst p (fromGeneric c) ≫ q) a₀ a₁ h) ∧
      ∀ x : C, x ∉ j.opensRange →
        ∃ Q : pullback p (C.fromSpecStalk x) ⟶ pullback (C.fromSpecStalk x ≫ c) (L),
          IsFinite Q ∧ Q ≫ pullback.fst _ _ = pullback.snd p (C.fromSpecStalk x) ∧
          g c p x ≫ Q ≫ pullback.fst _ _ = P ≫ pullback.fst _ _ ≫ fractionMap c x ∧
          g c p x ≫ Q ≫ pullback.snd _ _ = P ≫ pullback.snd _ _ := by
  let p := ν ≫ (M).imageι ≫ toCurve V t r
  let q := spatialMap V t r c hc j a ha ν
  obtain ⟨a₀, a₁, W, hcov, hW⟩ := exists_time_neighborhood V t r c hc j a ha hs
  have hlocal (x : C) (hx : x ∉ j.opensRange) (z : Spec (C.presheaf.stalk x)) :
      C.fromSpecStalk x z ∈ W := by
    apply ((IsLocalRing.specializes_closedPoint z).map (C.fromSpecStalk x).continuous).mem_open
      W.isOpen
    rw [Scheme.fromSpecStalk_closedPoint]
    have h : x ∈ j.opensRange ⊔ W := by rw [hcov]; trivial
    exact h.resolve_left hx
  have hgeneric (z : Spec (CommRingCat.of (CycleQ2CurveGenericSections.GenericField c))) :
      fromGeneric c z ∈ W := by
    rw [← fractionMap_fromSpecStalk c x₀]
    exact hlocal x₀ hx₀ (fractionMap c x₀ z)
  have hP : HasProjection c p q (fromGeneric c) a₀ a₁ :=
    projection_over_affine V t r c hc j a ha ν a₀ a₁ W hW (fromGeneric c) hgeneric
  obtain ⟨P, hPf, hP₁, _, _, hPG, hP₂⟩ := hP
  refine ⟨P, hPf, hP₁, ⟨a₀, a₁, hPG, hP₂⟩, ?_⟩
  intro x hx
  have hQ : HasProjection c p q (C.fromSpecStalk x) a₀ a₁ :=
    projection_over_affine V t r c hc j a ha ν a₀ a₁ W hW (C.fromSpecStalk x) (hlocal x hx)
  obtain ⟨Q, hQf, hQ₁, _, _, hQG, hQ₂⟩ := hQ
  refine ⟨Q, hQf, hQ₁, ?_, ?_⟩
  · rw [hQ₁, g_snd, ← Category.assoc P, hP₁]
  · rw [hQ₂, hP₂]
    exact lineMap_comp coeff (g c p x) _ _ (g_fst_assoc c p x q) a₀ a₁ hQG hPG

include hc in
/-- The projection of the common generic fiber and its extensions to each
local model commute in both coordinates after passing to the fraction field. -/
theorem exists_simultaneous_projection (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
    {N : Scheme.{0}} (ν : N ⟶ (M).image) [IsFinite ν] (x₀ : C) (hx₀ : x₀ ∉ j.opensRange) :
    let p := ν ≫ (M).imageι ≫ toCurve V t r
    ∃ P : XL c p ⟶ pullback (fromGeneric c ≫ c) (L),
      IsFinite P ∧ P ≫ pullback.fst _ _ = pullback.snd p (fromGeneric c) ∧
      ∀ x : C, x ∉ j.opensRange →
        ∃ Q : pullback p (C.fromSpecStalk x) ⟶ pullback (C.fromSpecStalk x ≫ c) (L),
          IsFinite Q ∧ Q ≫ pullback.fst _ _ = pullback.snd p (C.fromSpecStalk x) ∧
          g c p x ≫ Q ≫ pullback.fst _ _ = P ≫ pullback.fst _ _ ≫ fractionMap c x ∧
          g c p x ≫ Q ≫ pullback.snd _ _ = P ≫ pullback.snd _ _ := by
  obtain ⟨P, hPf, hP₁, _, hext⟩ :=
    exists_simultaneous_projection_linear V t r c hc j a ha hs ν x₀ hx₀
  exact ⟨P, hPf, hP₁, hext⟩

end CycleQ2IncidenceBoundaryProjection

#print axioms CycleQ2IncidenceBoundaryProjection.spatialMap_over
#print axioms CycleQ2IncidenceBoundaryProjection.exists_simultaneous_projection
end

/-!
## The integral overlap of a finite pencil

Pull the two affine charts of the line back along a finite morphism
over an affine base. The ring on their intersection is finite over
the Laurent ring of the base by the section map of this morphism.
-/

noncomputable section

namespace CycleQ2IncidenceBoundaryProjection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HodgeComputer.CechDeRham
open CycleQ2LaurentProjectiveLine
open CycleQ2ProjectiveLineStructure
open CycleQ2AffineResidueEvaluation (specBase sectionEquiv)
open scoped TensorProduct Polynomial LaurentPolynomial

variable {k D : Type} [Field k] [CommRing D]

section Sections
variable [Algebra k D]
variable {X Y : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  {sY : Y ⟶ Spec (CommRingCat.of k)}

theorem finite_sec {f : X ⟶ Y} [IsFinite f] (hf : f ≫ sY = sX)
    (U : Y.Opens) (hU : IsAffineOpen U) :
    RingHom.Finite (secPullback hf (show f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U from le_rfl)).toRingHom := by
  change RingHom.Finite (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom
  rw [Scheme.Hom.appLE_eq_app]
  exact f.finite_app U hU

variable {A : Type} [CommRing A] [Algebra k A]

def chartEquiv (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
    (hj : j ≫ sY = specBase k A) (V : Y.Opens) (hV : j.opensRange = V) :
    A ≃ₐ[k] Sec sY V := by
  have hr : j ''ᵁ ⊤ = V := by rw [Scheme.Hom.image_top_eq_opensRange, hV]
  have he : ⊤ ≤ j ⁻¹ᵁ V := by rw [← hr, j.preimage_image_eq]
  exact (sectionEquiv k A).trans (AlgEquiv.ofBijective (secPullback hj he)
    (KunnethPullbackAux.bijective_appLE_of_eq j hr he)).symm

variable (sD : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of k)) (hD : sD = specBase k D)

def baseEquiv : D ≃ₐ[k] Sec sD ⊤ := by
  subst sD
  exact sectionEquiv k D

def rectangleEquiv (V : Y.Opens) (hV : IsAffineOpen V) (e : A ≃ₐ[k] Sec sY V) :
    D ⊗[k] A ≃ₐ[k] Sec (pullback.fst sD sY ≫ sD) (pullback.snd sD sY ⁻¹ᵁ V) := by
  let P := KProdData.ofPullback sD sY
  have eq : prodRect P.π₁ P.π₂ ⊤ V = pullback.snd sD sY ⁻¹ᵁ V := by
    rw [prodRect, Scheme.Hom.preimage_top, top_inf_eq]
    rfl
  rw [← eq]
  exact (Algebra.TensorProduct.congr (baseEquiv sD hD) e).trans
    (AlgEquiv.ofBijective _ (P.rect_bij (isAffineOpen_top _) hV))

end Sections

section Charts
variable (sD : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of k))
  {X : Scheme.{0}} (f : X ⟶ pullback sD (structureMap k))

def U₀ := f ⁻¹ᵁ (pullback.snd sD (structureMap k) ⁻¹ᵁ openZero k)
def Uinf := f ⁻¹ᵁ (pullback.snd sD (structureMap k) ⁻¹ᵁ openInfinity k)

theorem affine_preimage (V : (line k).Opens) (hV : IsAffineOpen V) :
    IsAffineOpen (pullback.snd sD (structureMap k) ⁻¹ᵁ V) := by
  let : IsAffineHom sD := isAffineHom_of_isAffine _
  let : IsAffineHom (pullback.snd sD (structureMap k)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback sD (structureMap k)) inferInstance
  exact hV.preimage _

theorem cover_eq : U₀ sD f ⊔ Uinf sD f = ⊤ := by
  rw [U₀, Uinf, ← Scheme.Hom.preimage_sup, ← Scheme.Hom.preimage_sup, cover,
    Scheme.Hom.preimage_top, Scheme.Hom.preimage_top]

variable [IsFinite f]

theorem affine_zero : IsAffineOpen (U₀ sD f) :=
  (affine_preimage sD _ (isAffineOpen_opensRange (chartZero k))).preimage f

theorem affine_infty : IsAffineOpen (Uinf sD f) :=
  (affine_preimage sD _ (isAffineOpen_opensRange (chartInfinity k))).preimage f

theorem affine_overlap_base : IsAffineOpen (openZero k ⊓ openInfinity k) := by
  rw [overlap]
  exact isAffineOpen_opensRange _

theorem affine_overlap : IsAffineOpen (U₀ sD f ⊓ Uinf sD f) :=
  (affine_preimage sD _ (affine_overlap_base (k := k))).preimage f

def affineCover : FinAffineCover X where
  m := 2
  open_ := ![U₀ sD f, Uinf sD f]
  isAffine i := by
    fin_cases i
    · exact affine_zero sD f
    · exact affine_infty sD f
  covers := by
    apply top_unique
    rw [← cover_eq sD f]
    exact sup_le (le_iSup (fun i => ![U₀ sD f, Uinf sD f] i) 0)
      (le_iSup (fun i => ![U₀ sD f, Uinf sD f] i) 1)

end Charts

section Algebra
variable [Algebra k D]
variable (sD : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of k)) (hD : sD = specBase k D)
  {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  (f : X ⟶ pullback sD (structureMap k))
  (hf : f ≫ pullback.fst sD (structureMap k) ≫ sD = sX)

def overlapEquiv :
    D[T;T⁻¹] ≃ₐ[k] Sec (pullback.fst sD (structureMap k) ≫ sD)
      (pullback.snd sD (structureMap k) ⁻¹ᵁ (openZero k ⊓ openInfinity k)) :=
  (LaurentTensor.laurent k D).symm.trans
    (rectangleEquiv sD hD _ affine_overlap_base
      (chartEquiv (chartTorus k) (chartTorus_over k) _ (overlap k).symm))

def overlapHom : D[T;T⁻¹] →ₐ[k] Sec sX (U₀ sD f ⊓ Uinf sD f) :=
  (secPullback hf (show f ⁻¹ᵁ _ ≤ f ⁻¹ᵁ _ from le_rfl)).comp
    (overlapEquiv sD hD).toAlgHom

@[instance_reducible] def overlapAlgebra : Algebra D[T;T⁻¹] (Sec sX (U₀ sD f ⊓ Uinf sD f)) :=
  (overlapHom sD hD f hf).toRingHom.toAlgebra

theorem overlap_tower :
    let := overlapAlgebra sD hD f hf
    IsScalarTower k D[T;T⁻¹] (Sec sX (U₀ sD f ⊓ Uinf sD f)) :=
  IsScalarTower.of_algHom (overlapHom sD hD f hf)

variable [IsFinite f]

theorem overlap_finite :
    let := overlapAlgebra sD hD f hf
    Module.Finite D[T;T⁻¹] (Sec sX (U₀ sD f ⊓ Uinf sD f)) := by
  let := overlapAlgebra sD hD f hf
  apply RingHom.finite_algebraMap.mp
  exact (finite_sec hf _ (affine_preimage sD _ affine_overlap_base)).comp
    (RingHom.Finite.of_surjective _ (overlapEquiv sD hD).surjective)

theorem overlap_integral :
    let := overlapAlgebra sD hD f hf
    Algebra.IsIntegral D[T;T⁻¹] (Sec sX (U₀ sD f ⊓ Uinf sD f)) := by
  let := overlapAlgebra sD hD f hf
  let := overlap_finite sD hD f hf
  exact Algebra.IsIntegral.of_finite _ _

end Algebra

#print axioms affineCover
#print axioms overlap_tower
#print axioms overlap_integral

end CycleQ2IncidenceBoundaryProjection
end

/-!
## Dominance of a finite pencil on the generic curve

A finite morphism cannot collapse a strict specialization. On a polynomial
chart over a field the only point with a strict specialization is the
generic point. The nonempty common chart makes that point generic for the
whole line. This gives an injection on the Laurent sections independently
of whether the source is integral.
-/

noncomputable section

namespace CycleQ2IncidenceBoundaryProjection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HodgeComputer.CechDeRham
open CycleQ2LaurentProjectiveLine CycleQ2ProjectiveLineStructure
open CycleQ2AffineResidueEvaluation (specBase)
open scoped Polynomial LaurentPolynomial

section Specialization

variable {X Y : Scheme.{0}} {L : Type} [Field L]

private theorem strict_specialization (hdim : 1 ≤ topologicalKrullDim X) :
    ∃ x y : X, x ⤳ y ∧ x ≠ y := by
  by_contra! hn
  have h : topologicalKrullDim X ≤ 0 := by
    refine Order.krullDim_nonpos_iff_forall_isMax.mpr fun A B hAB y hy => ?_
    have g := B.isIrreducible.isGenericPoint_genericPoint B.isClosed
    obtain ⟨x, hx⟩ := A.isIrreducible.nonempty
    rw [← hn _ _ (g.specializes hy), hn _ _ (g.specializes (hAB hx))]
    exact hx
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) (hdim.trans h)

private def chartHomeo {U : Y.Opens} (hU : IsAffineOpen U) (e : L[X] ≃+* Γ(Y,U)) :
    U ≃ₜ PrimeSpectrum L[X] :=
  hU.isoSpec.hom.homeomorph.trans (PrimeSpectrum.homeomorphOfRingEquiv e.symm)

private theorem polynomial_generic {x y : PrimeSpectrum L[X]} (h : x ⤳ y) (hne : x ≠ y) :
    x = ⊥ := by
  apply PrimeSpectrum.ext
  rw [PrimeSpectrum.asIdeal_bot]
  by_contra hn
  apply hne
  exact PrimeSpectrum.ext ((x.isPrime.isMaximal_of_ne_bot hn).eq_of_le
    y.isPrime.ne_top ((PrimeSpectrum.le_iff_specializes x y).mpr h))

private theorem chart_generic {U : Y.Opens} (e : U ≃ₜ PrimeSpectrum L[X])
    {x y : Y} (h : x ⤳ y) (hne : x ≠ y) (hy : y ∈ U) :
    ∀ z : Y, z ∈ U → x ⤳ z := by
  let x' : U := ⟨x, h.mem_open U.isOpen hy⟩
  let y' : U := ⟨y, hy⟩
  have hxy := ((subtype_specializes_iff x' y').mpr h).map e.continuous
  have hb := polynomial_generic hxy (fun he => hne (congrArg Subtype.val (e.injective he)))
  intro z hz
  apply (subtype_specializes_iff x' ⟨z, hz⟩).mp
  erw [← e.isInducing.specializes_iff, ← PrimeSpectrum.le_iff_specializes, hb]
  exact bot_le

private theorem cross_chart {U V : Y.Opens} (e : V ≃ₜ PrimeSpectrum L[X])
    (hne : Nonempty (U ⊓ V : Y.Opens)) {x : Y} (hx : ∀ z : Y, z ∈ U → x ⤳ z) :
    ∀ z : Y, z ∈ V → x ⤳ z := by
  let p := e.symm ⊥
  have hp (z : Y) (hz : z ∈ V) : p.val ⤳ z := by
    apply (subtype_specializes_iff p ⟨z, hz⟩).mp
    erw [← e.isInducing.specializes_iff, ← PrimeSpectrum.le_iff_specializes,
      show e p = ⊥ from e.apply_symm_apply _]
    exact bot_le
  obtain ⟨⟨w, hw, hw'⟩⟩ := hne
  exact fun z hz => (hx _ ((hp w hw').mem_open U.isOpen hw)).trans (hp z hz)

private theorem generic_image (f : X ⟶ Y) [IsFinite f] (hdim : 1 ≤ topologicalKrullDim X)
    {U V : Y.Opens} (e : U ≃ₜ PrimeSpectrum L[X]) (e' : V ≃ₜ PrimeSpectrum L[X])
    (hc : U ⊔ V = ⊤) (hne : Nonempty (U ⊓ V : Y.Opens)) :
    ∃ x : X, ∀ z : Y, f x ⤳ z := by
  obtain ⟨x, y, hxy, hne'⟩ := strict_specialization hdim
  have hf : f x ≠ f y := fun h =>
    hne' ((f.isDiscrete_preimage_singleton (f y)).eq_of_specializes hxy h rfl)
  have h : f x ⤳ f y := hxy.map f.continuous
  have cov (z : Y) : z ∈ U ⊔ V := by rw [hc]; trivial
  refine ⟨x, ?_⟩
  rcases cov (f y) with hy | hy
  · have hx := chart_generic e h hf hy
    exact fun z => Or.elim (cov z) (hx z) (cross_chart e' hne hx z)
  · have hx := chart_generic e' h hf hy
    exact fun z => Or.elim (cov z) (cross_chart e (inf_comm U V ▸ hne) hx z) (hx z)

private theorem app_injective_generic (f : X ⟶ Y) [IsFinite f]
    (x : X) (hx : ∀ y : Y, f x ⤳ y) (U : Y.Opens)
    (hU : IsAffineOpen U) [IsDomain Γ(Y,U)] :
    Function.Injective (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom := by
  have hy : hU.fromSpec (⊥ : PrimeSpectrum Γ(Y,U)) ∈ U :=
    (hU.isoSpec.inv (⊥ : PrimeSpectrum Γ(Y,U))).property
  have hxU : f x ∈ U := (hx _).mem_open U.isOpen hy
  have hb : hU.primeIdealOf ⟨f x, hxU⟩ = ⊥ := by
    apply eq_bot_iff.mpr
    apply (PrimeSpectrum.le_iff_specializes _ _).mpr
    apply hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
    rw [hU.fromSpec_primeIdealOf]
    exact hx _
  have he := IsAffineOpen.comap_primeIdealOf_appLE (f := f) (x := x)
    U hU (f ⁻¹ᵁ U) (hU.preimage f) le_rfl hxU
  rw [hb] at he
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply eq_bot_iff.mpr
  rw [← PrimeSpectrum.asIdeal_bot, ← he]
  exact Ideal.ker_le_comap _

end Specialization

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  (sL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) (hL : sL = specBase k L)
  {X : Scheme.{0}} (f : X ⟶ pullback sL (structureMap k)) [IsFinite f]

local notation "Y" => pullback sL (structureMap k)
local notation "sY" => pullback.fst sL (structureMap k) ≫ sL
local notation "p" => pullback.snd sL (structureMap k)
private abbrev overlapOpen := (p) ⁻¹ᵁ (openZero k ⊓ openInfinity k)
local notation "O" => overlapOpen sL

private def chart_poly (j : affineLine k ⟶ line k) [IsOpenImmersion j]
    (hj : j ≫ structureMap k = affineStructure k) :
    ((p) ⁻¹ᵁ j.opensRange) ≃ₜ PrimeSpectrum L[X] :=
  chartHomeo (affine_preimage sL _ (isAffineOpen_opensRange j))
    (((LaurentTensor.poly k L).symm.trans
      (rectangleEquiv sL hL _ (isAffineOpen_opensRange j) (chartEquiv j hj _ rfl))).toRingEquiv.trans
        (secToΓ (sY) _))

include hL in
private theorem overlap_domain : IsDomain Γ(Y,O) :=
  Function.Injective.isDomain _ (((overlapEquiv sL hL).toRingEquiv.trans
    (secToΓ (sY) (O))).symm.injective)

include hL in
private theorem has_generic_image (hdim : 1 ≤ topologicalKrullDim X) :
    ∃ x : X, ∀ z : ((Y) : Scheme.{0}), f x ⤳ z := by
  have hO : IsAffineOpen (O) := affine_preimage sL _ affine_overlap_base
  have := overlap_domain sL hL
  refine generic_image f hdim (chart_poly sL hL (chartZero k) (chartZero_over k))
    (chart_poly sL hL (chartInfinity k) (chartInfinity_over k)) ?_ ?_
  · change (p) ⁻¹ᵁ openZero k ⊔ (p) ⁻¹ᵁ openInfinity k = ⊤
    rw [← Scheme.Hom.preimage_sup, cover, Scheme.Hom.preimage_top]
  · exact ⟨hO.isoSpec.inv (⊥ : PrimeSpectrum Γ(Y,O))⟩

include hL in
/-- A finite pencil from a scheme of positive dimension dominates the base-changed line. -/
theorem dominant (hdim : 1 ≤ topologicalKrullDim X) : IsDominant f := by
  obtain ⟨x, hx⟩ := has_generic_image sL hL f hdim
  exact ⟨fun z => closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self x))
    (hx z).mem_closure⟩

include hL in
/-- The induced Laurent algebra structure on the affine overlap is faithful. -/
theorem overlap_injective {sX : X ⟶ Spec (CommRingCat.of k)}
    (hf : f ≫ pullback.fst sL (structureMap k) ≫ sL = sX)
    (hdim : 1 ≤ topologicalKrullDim X) :
    Function.Injective (overlapHom sL hL f hf) := by
  obtain ⟨x, hx⟩ := has_generic_image sL hL f hdim
  have := overlap_domain sL hL
  exact (app_injective_generic f x hx (O) (affine_preimage sL _ affine_overlap_base)).comp
    (overlapEquiv sL hL).injective

end CycleQ2IncidenceBoundaryProjection

#print axioms CycleQ2IncidenceBoundaryProjection.dominant
#print axioms CycleQ2IncidenceBoundaryProjection.overlap_injective
end

/-!
## Base change and restrictions for a finite pencil

The two pencils before and after a change of the affine base agree on
a pure tensor by compatibility with both projections. In particular
the overlap map on sections is over Laurent coefficient base change.
-/

noncomputable section

namespace CycleQ2IncidenceBoundaryProjection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HodgeComputer.CechDeRham HodgeComputer.CechDeRham.IntegralTrace
open CycleQ2LaurentProjectiveLine
open CycleQ2ProjectiveLineStructure
open CycleQ2AffineResidueEvaluation (specBase sectionEquiv)
open scoped TensorProduct Polynomial LaurentPolynomial

variable {k D : Type} [Field k] [CommRing D] [Algebra k D]

section Pullback
variable {X Y Z : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  {sY : Y ⟶ Spec (CommRingCat.of k)} {sZ : Z ⟶ Spec (CommRingCat.of k)}

private theorem pull_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (e : V ≤ g ⁻¹ᵁ U) (e' : W ≤ f ⁻¹ᵁ V) (x : Sec sZ U) :
    secPullback hf e' (secPullback hg e x) =
      secPullback (f := f ≫ g) (sX := sX) (sY := sZ) (by rw [Category.assoc, hg, hf])
        (e'.trans (f.preimage_mono e)) x :=
  KunnethPullbackAux.appLE_appLE_apply f g U V W e e' x

private theorem pull_eq {f g : X ⟶ Y} (h : f = g)
    (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    {U : Y.Opens} {V : X.Opens} (ef : V ≤ f ⁻¹ᵁ U) (eg : V ≤ g ⁻¹ᵁ U)
    (x : Sec sY U) : secPullback hf ef x = secPullback hg eg x := by
  subst g
  rfl

variable {A : Type} [CommRing A] [Algebra k A]
  (sD : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of k)) (hD : sD = specBase k D)

private theorem rectangle_tmul_aux (V : Y.Opens) (hV : IsAffineOpen V)
    (e : A ≃ₐ[k] Sec sY V) (d : D) (a : A)
    (P : KProdData sD sY sZ) (U : Z.Opens) (he : U = prodRect P.π₁ P.π₂ ⊤ V)
    (hU : U ≤ P.π₂ ⁻¹ᵁ V) :
    ((congrArg (fun W => D ⊗[k] A ≃ₐ[k] Sec sZ W) he).mpr
      ((Algebra.TensorProduct.congr (baseEquiv sD hD) e).trans
        (AlgEquiv.ofBijective _ (P.rect_bij (isAffineOpen_top _) hV)))) (d ⊗ₜ[k] a) =
      secPullback P.h₁ (le_preimage_top _ U) (baseEquiv sD hD d) *
      secPullback P.h₂ hU (e a) := by
  subst U
  rfl

theorem rectangle_tmul (V : Y.Opens) (hV : IsAffineOpen V)
    (e : A ≃ₐ[k] Sec sY V) (d : D) (a : A) :
    rectangleEquiv sD hD V hV e (d ⊗ₜ[k] a) =
      secPullback (f := pullback.fst sD sY) (sY := sD) rfl
        (le_preimage_top _ (pullback.snd sD sY ⁻¹ᵁ V)) (baseEquiv sD hD d) *
      secPullback (f := pullback.snd sD sY) (sY := sY) pullback.condition.symm
        (show pullback.snd sD sY ⁻¹ᵁ V ≤ pullback.snd sD sY ⁻¹ᵁ V from le_rfl) (e a) := by
  exact rectangle_tmul_aux sD hD V hV e d a (KProdData.ofPullback sD sY) _
    (by rw [prodRect, Scheme.Hom.preimage_top, top_inf_eq]) le_rfl

end Pullback

section Naturality

variable {L : Type} [CommRing L] [Algebra k L] [Algebra D L] [IsScalarTower k D L]
  (sD : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of k)) (hD : sD = specBase k D)
  {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  (f : X ⟶ pullback sD (structureMap k))
  (hf : f ≫ pullback.fst sD (structureMap k) ≫ sD = sX)
  (sL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) (hL : sL = specBase k L)
  {Y : Scheme.{0}} {sY : Y ⟶ Spec (CommRingCat.of k)}
  (g : Y ⟶ pullback sL (structureMap k))
  (hg : g ≫ pullback.fst sL (structureMap k) ≫ sL = sY)
  (j : Y ⟶ X) (hj : j ≫ sX = sY)
  (hfst : j ≫ f ≫ pullback.fst _ _ = g ≫ pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap D L)))
  (hsnd : j ≫ f ≫ pullback.snd _ _ = g ≫ pullback.snd _ _)

include hD hL in
theorem specBase_over : Spec.map (CommRingCat.ofHom (algebraMap D L)) ≫ sD = sL := by
  rw [hD, hL, specBase, specBase, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (IsScalarTower.algebraMap_eq k D L).symm

theorem baseEquiv_natural (d : D) :
    secPullback (specBase_over sD hD sL hL) (le_preimage_top _ ⊤) (baseEquiv sD hD d) =
      baseEquiv sL hL (algebraMap D L d) := by
  subst sD
  subst sL
  change ((Spec.map (CommRingCat.ofHom (algebraMap D L))).appLE ⊤ ⊤ le_top).hom
    ((Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom d) =
      (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom (algebraMap D L d)
  erw [Scheme.Hom.appLE_eq_app]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap D L)))).symm d

omit [Algebra k D] [Algebra k L] [Algebra D L] [IsScalarTower k D L] in
include hsnd in
theorem preimage_chart (V : (line k).Opens) :
    j ⁻¹ᵁ (f ⁻¹ᵁ (pullback.snd sD (structureMap k) ⁻¹ᵁ V)) =
      g ⁻¹ᵁ (pullback.snd sL (structureMap k) ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.comp_preimage f, ← Scheme.Hom.comp_preimage j, hsnd,
    Scheme.Hom.comp_preimage]

include hfst hsnd in
theorem rectangle_natural {A : Type} [CommRing A] [Algebra k A]
    (V : (line k).Opens) (hV : IsAffineOpen V) (e : A ≃ₐ[k] Sec (structureMap k) V)
    (hU : g ⁻¹ᵁ (pullback.snd sL (structureMap k) ⁻¹ᵁ V) ≤
      j ⁻¹ᵁ (f ⁻¹ᵁ (pullback.snd sD (structureMap k) ⁻¹ᵁ V))) (x : D ⊗[k] A) :
    secPullback hj hU (secPullback hf le_rfl (rectangleEquiv sD hD V hV e x)) =
      secPullback hg le_rfl (rectangleEquiv sL hL V hV e
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k D L) (AlgHom.id k A) x)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]
  | tmul d a =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, rectangle_tmul, rectangle_tmul,
      map_mul, map_mul, map_mul]
    congr 1
    · change _ = secPullback hg _ (secPullback _ _ (baseEquiv sL hL (algebraMap D L d)))
      rw [← baseEquiv_natural sD hD sL hL]
      simp only [pull_comp]
      apply pull_eq
      simpa only [Category.assoc] using hfst
    · simp only [pull_comp]
      apply pull_eq
      simpa only [Category.assoc] using hsnd

theorem overlapHom_tensor (x : D ⊗[k] k[T;T⁻¹]) :
    overlapHom sD hD f hf (LaurentTensor.laurent k D x) =
      secPullback hf le_rfl (rectangleEquiv sD hD _ affine_overlap_base
        (chartEquiv (chartTorus k) (chartTorus_over k) _ (overlap k).symm) x) := by
  let e := chartEquiv (chartTorus k) (chartTorus_over k) _ (overlap k).symm
  change secPullback hf le_rfl (rectangleEquiv sD hD _ affine_overlap_base e
    ((LaurentTensor.laurent k D).symm (LaurentTensor.laurent k D x))) = _
  rw [AlgEquiv.symm_apply_apply]

include hfst hsnd in
theorem overlap_natural (hU : U₀ sL g ⊓ Uinf sL g ≤ j ⁻¹ᵁ (U₀ sD f ⊓ Uinf sD f))
    (x : D[T;T⁻¹]) :
    letI := overlapAlgebra sD hD f hf
    letI := overlapAlgebra sL hL g hg
    secPullback hj hU (algebraMap D[T;T⁻¹] (Sec sX (U₀ sD f ⊓ Uinf sD f)) x) =
      algebraMap L[T;T⁻¹] (Sec sY (U₀ sL g ⊓ Uinf sL g)) (laurentBaseChangeAlgHom k D L x) := by
  obtain ⟨t, rfl⟩ := (LaurentTensor.laurent k D).surjective x
  change secPullback hj hU (overlapHom sD hD f hf (LaurentTensor.laurent k D t)) =
    overlapHom sL hL g hg (laurentBaseChangeAlgHom k D L (LaurentTensor.laurent k D t))
  have he := DFunLike.congr_fun (LaurentTensor.laurent_natural (IsScalarTower.toAlgHom k D L)) t
  change LaurentTensor.laurent k L _ = laurentBaseChangeAlgHom k D L (LaurentTensor.laurent k D t)
    at he
  rw [← he, overlapHom_tensor, overlapHom_tensor]
  exact rectangle_natural sD hD f hf sL hL g hg j hj hfst hsnd
    _ affine_overlap_base (chartEquiv (chartTorus k) (chartTorus_over k) _ (overlap k).symm) hU t

end Naturality

#print axioms overlap_natural

end CycleQ2IncidenceBoundaryProjection
end

/-!
## Polynomial charts and Laurent restrictions

Each affine chart of the finite pencil is finite over its polynomial
ring. On restricting to the overlap, the chart variables become the
Laurent coordinate and its inverse respectively.
-/

noncomputable section
namespace CycleQ2IncidenceBoundaryProjection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HodgeComputer.CechDeRham HodgeComputer.CechDeRham.IntegralTrace
open CycleQ2LaurentProjectiveLine CycleQ2ProjectiveLineStructure
open CycleQ2AffineResidueEvaluation (specBase sectionEquiv)
open scoped TensorProduct Polynomial LaurentPolynomial

variable {k D : Type} [Field k] [CommRing D] [Algebra k D]

section Restriction
variable {X Y : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  {sY : Y ⟶ Spec (CommRingCat.of k)} {f : X ⟶ Y}

private theorem pull_res (hf : f ≫ sY = sX) {U V : Y.Opens} {W : X.Opens}
    (h : V ≤ U) (e : W ≤ f ⁻¹ᵁ V) (x : Sec sY U) :
    secPullback hf e (secRes sY h x) = secPullback hf (e.trans (f.preimage_mono h)) x := by
  change (Y.presheaf.map (homOfLE h).op ≫ f.appLE V W e).hom x = _
  rw [Scheme.Hom.map_appLE]
  rfl

private theorem res_pull (hf : f ≫ sY = sX) {U : Y.Opens} {V W : X.Opens}
    (h : W ≤ V) (e : V ≤ f ⁻¹ᵁ U) (x : Sec sY U) :
    secRes sX h (secPullback hf e x) = secPullback hf (h.trans e) x := by
  change (f.appLE U V e ≫ X.presheaf.map (homOfLE h).op).hom x = _
  rw [Scheme.Hom.appLE_map]
  rfl

variable {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (hj : j ≫ sY = specBase k A) (V : Y.Opens) (hV : j.opensRange = V)

private theorem chartEquiv_pull (e : ⊤ ≤ j ⁻¹ᵁ V) (a : A) :
    (j.appLE V ⊤ e).hom (chartEquiv j hj V hV a) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a := by
  have hr : j ''ᵁ ⊤ = V := by rw [j.image_top_eq_opensRange, hV]
  let q := AlgEquiv.ofBijective (secPullback hj e)
    (KunnethPullbackAux.bijective_appLE_of_eq j hr e)
  exact q.apply_symm_apply (sectionEquiv k A a)

theorem chartEquiv_res (j' : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j']
    (hj' : j' ≫ sY = specBase k B) (V' : Y.Opens) (hV' : j'.opensRange = V')
    (h : V' ≤ V) (φ : A →ₐ[k] B) (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j = j')
    (a : A) :
    secRes sY h (chartEquiv j hj V hV a) = chartEquiv j' hj' V' hV' (φ a) := by
  have hr : j ''ᵁ ⊤ = V := by rw [j.image_top_eq_opensRange, hV]
  have hr' : j' ''ᵁ ⊤ = V' := by rw [j'.image_top_eq_opensRange, hV']
  have e : ⊤ ≤ j ⁻¹ᵁ V := by rw [← hr, j.preimage_image_eq]
  have e' : ⊤ ≤ j' ⁻¹ᵁ V' := by rw [← hr', j'.preimage_image_eq]
  let l := Spec.map (CommRingCat.ofHom φ.toRingHom)
  apply (KunnethPullbackAux.bijective_appLE_of_eq j' hr' e').injective
  rw [chartEquiv_pull]
  change (secPullback hj' e') (secRes sY h _) = _
  rw [pull_res]
  change (j'.appLE V ⊤ _).hom _ = _
  rw [KunnethPullbackAux.appLE_eq_of_eq hφ.symm]
  refine (KunnethPullbackAux.appLE_appLE_apply l j V ⊤ ⊤ e (le_preimage_top _ ⊤) _).symm.trans ?_
  rw [chartEquiv_pull]
  erw [Scheme.Hom.appLE_eq_app]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom))).symm a

variable (sD : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of k)) (hD : sD = specBase k D)

theorem rectangle_res {V V' : Y.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (e : A ≃ₐ[k] Sec sY V) (e' : B ≃ₐ[k] Sec sY V') (h : V' ≤ V)
    (φ : A →ₐ[k] B) (hφ : ∀ a, secRes sY h (e a) = e' (φ a)) (x : D ⊗[k] A) :
    secRes (pullback.fst sD sY ≫ sD) ((pullback.snd sD sY).preimage_mono h)
        (rectangleEquiv sD hD V hV e x) =
      rectangleEquiv sD hD V' hV' e'
        (Algebra.TensorProduct.map (AlgHom.id k D) φ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul d a =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, rectangle_tmul, rectangle_tmul,
      map_mul, res_pull, res_pull, ← hφ, pull_res]

end Restriction

section Charts
variable (sD : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of k)) (hD : sD = specBase k D)
  {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  (f : X ⟶ pullback sD (structureMap k))
  (hf : f ≫ pullback.fst sD (structureMap k) ≫ sD = sX)
  (j : affineLine k ⟶ line k) [IsOpenImmersion j] (hj : j ≫ structureMap k = affineStructure k)

def polynomialEquiv :
    D[X] ≃ₐ[k] Sec (pullback.fst sD (structureMap k) ≫ sD)
      (pullback.snd sD (structureMap k) ⁻¹ᵁ j.opensRange) :=
  (LaurentTensor.poly k D).symm.trans
    (rectangleEquiv sD hD _ (isAffineOpen_opensRange j) (chartEquiv j hj _ rfl))

def polynomialHom :
    D[X] →ₐ[k] Sec sX (f ⁻¹ᵁ (pullback.snd sD (structureMap k) ⁻¹ᵁ j.opensRange)) :=
  (secPullback hf (show f ⁻¹ᵁ _ ≤ f ⁻¹ᵁ _ from le_rfl)).comp
    (polynomialEquiv sD hD j hj).toAlgHom

theorem polynomialHom_finite [IsFinite f] :
    RingHom.Finite (polynomialHom sD hD f hf j hj).toRingHom :=
  (finite_sec hf _ (affine_preimage sD _ (isAffineOpen_opensRange j))).comp
    (RingHom.Finite.of_surjective _ (polynomialEquiv sD hD j hj).surjective)

theorem polynomialHom_tensor (x : D ⊗[k] k[X]) :
    polynomialHom sD hD f hf j hj (LaurentTensor.poly k D x) =
      secPullback hf le_rfl (rectangleEquiv sD hD _ (isAffineOpen_opensRange j)
        (chartEquiv j hj _ rfl) x) := by
  change secPullback hf le_rfl (rectangleEquiv sD hD _ (isAffineOpen_opensRange j)
    (chartEquiv j hj _ rfl) ((LaurentTensor.poly k D).symm (LaurentTensor.poly k D x))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem polynomial_res (h : openZero k ⊓ openInfinity k ≤ j.opensRange)
    (φ : k[X] →ₐ[k] k[T;T⁻¹]) (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j = chartTorus k)
    (ψ : D[X] →ₐ[k] D[T;T⁻¹])
    (hψ : (LaurentTensor.laurent k D).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k D) φ) =
        ψ.comp (LaurentTensor.poly k D).toAlgHom) (p : D[X]) :
    secRes sX (f.preimage_mono ((pullback.snd sD (structureMap k)).preimage_mono h))
        (polynomialHom sD hD f hf j hj p) = overlapHom sD hD f hf (ψ p) := by
  obtain ⟨x, rfl⟩ := (LaurentTensor.poly k D).surjective p
  have he := DFunLike.congr_fun hψ x
  change LaurentTensor.laurent k D (Algebra.TensorProduct.map (AlgHom.id k D) φ x) = ψ (LaurentTensor.poly k D x) at he
  rw [← he, polynomialHom_tensor, overlapHom_tensor, res_pull]
  have hr := rectangle_res sD hD (isAffineOpen_opensRange j) affine_overlap_base
    (chartEquiv j hj _ rfl) (chartEquiv (chartTorus k) (chartTorus_over k) _ (overlap k).symm)
    h φ (chartEquiv_res j hj _ rfl (chartTorus k) (chartTorus_over k) _ (overlap k).symm h φ hφ) x
  rw [← hr, pull_res]

def zeroHom : D[X] →ₐ[k] Sec sX (U₀ sD f) :=
  polynomialHom sD hD f hf (chartZero k) (chartZero_over k)

def inftyHom : D[X] →ₐ[k] Sec sX (Uinf sD f) :=
  polynomialHom sD hD f hf (chartInfinity k) (chartInfinity_over k)

theorem zeroHom_finite [IsFinite f] : RingHom.Finite (zeroHom sD hD f hf).toRingHom :=
  polynomialHom_finite sD hD f hf (chartZero k) (chartZero_over k)

theorem inftyHom_finite [IsFinite f] : RingHom.Finite (inftyHom sD hD f hf).toRingHom :=
  polynomialHom_finite sD hD f hf (chartInfinity k) (chartInfinity_over k)

theorem zero_res (p : D[X]) :
    secRes sX (inf_le_left (b := Uinf sD f)) (zeroHom sD hD f hf p) =
      overlapHom sD hD f hf (toLaurentAlgHom k D p) :=
  polynomial_res sD hD f hf (chartZero k) (chartZero_over k) inf_le_left
    (LaurentTensor.zero k k) (torus_zero k) (LaurentTensor.zero k D)
    (LaurentTensor.laurent_map_zero k D) p

theorem infty_res (p : D[X]) :
    secRes sX (inf_le_right (a := U₀ sD f)) (inftyHom sD hD f hf p) =
      overlapHom sD hD f hf (toLaurentInvAlgHom k D p) := by
  have he : Spec.map (CommRingCat.ofHom (LaurentTensor.infty k k).toRingHom) ≫
      chartInfinity k = chartTorus k := by
    have h := torus_infinity k
    rw [infinityMap, inversion, zeroMap, ← Spec.map_comp] at h
    exact h
  have hψ := LaurentTensor.laurent_map_infty k D
  rw [LaurentTensor.infty_eq_aeval k D] at hψ
  exact polynomial_res sD hD f hf (chartInfinity k) (chartInfinity_over k) inf_le_right
    (LaurentTensor.infty k k) he (toLaurentInvAlgHom k D) hψ p

end Charts

#print axioms zeroHom_finite
#print axioms inftyHom_finite
#print axioms zero_res
#print axioms infty_res

end CycleQ2IncidenceBoundaryProjection
end

/-!
## A two-open residue of the finite pencil

An evaluation of the Laurent overlap in a finite field extension of
the rational functions gives a residue on the two affine opens. The
two vanishing conditions follow from finiteness on the respective
polynomial charts.
-/

noncomputable section
namespace CycleQ2IncidenceBoundaryProjection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeComputer.CechDeRham HodgeComputer.CechDeRham.IntegralTrace.LaurentRational
open CycleQ2ProjectiveLineStructure
open CycleQ2AffineResidueEvaluation (specBase)
open scoped LaurentPolynomial KaehlerDifferential

variable {k : Type} [Field k] [CharZero k]

section Residue
variable {D : Type} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] [Algebra k D]
  (sD : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of k)) (hD : sD = specBase k D)
  {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  (f : X ⟶ pullback sD (structureMap k)) [IsFinite f]
  (hf : f ≫ pullback.fst sD (structureMap k) ≫ sD = sX)
  (L M : Type) [Field L] [Field M] [Algebra k L] [Algebra D L] [IsScalarTower k D L]
  [IsFractionRing D L] [Algebra k M] [Algebra (RatFunc L) M] [IsScalarTower k (RatFunc L) M]
  [FiniteDimensional (RatFunc L) M] (e : Module.Basis (Fin 1) D Ω[D⁄k])

local notation "B" => Sec sX (U₀ sD f ⊓ Uinf sD f)

variable [Algebra (Sec sX (U₀ sD f ⊓ Uinf sD f)) M]
  [IsScalarTower k (Sec sX (U₀ sD f ⊓ Uinf sD f)) M]
  (hM : ∀ x : D[T;T⁻¹], algebraMap (Sec sX (U₀ sD f ⊓ Uinf sD f)) M (overlapHom sD hD f hf x) =
    algebraMap (RatFunc L) M (laurentMap D L x))

def pencilResidue :
    TwoOpenResidue sX (U₀ sD f) (Uinf sD f) 2 (deRhamModule k D 1) := by
  letI := overlapAlgebra sD hD f hf
  letI := overlap_tower sD hD f hf
  letI := overlap_integral sD hD f hf
  exact twoOpenResidueOfRestriction L M e sX hM
    (zeroHom sD hD f hf) (inftyHom sD hD f hf)
    (zeroHom_finite sD hD f hf).to_isIntegral (inftyHom_finite sD hD f hf).to_isIntegral
    (zero_res sD hD f hf) (infty_res sD hD f hf)

theorem pencilResidue_apply (θ : deRhamModule k B 2) :
    letI := overlapAlgebra sD hD f hf
    letI := overlap_tower sD hD f hf
    letI := overlap_integral sD hD f hf
    (pencilResidue sD hD f hf L M e hM).residue θ = residue L M e B hM θ := rfl

end Residue

section Component
variable {L : Type} [Field L] [Algebra k L]
  (sL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) (hL : sL = specBase k L)
  {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  (f : X ⟶ pullback sL (structureMap k)) [IsFinite f]
  (hf : f ≫ pullback.fst sL (structureMap k) ≫ sL = sX)

local notation "B" => Sec sX (U₀ sL f ⊓ Uinf sL f)

theorem exists_pencilResidue (e : Module.Basis (Fin 1) L Ω[L⁄k])
    (hinj : Function.Injective (overlapHom sL hL f hf)) :
    letI := overlapAlgebra sL hL f hf
    letI := overlap_tower sL hL f hf
    letI := overlap_integral sL hL f hf
    ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra (RatFunc L) M)
      (_ : IsScalarTower k (RatFunc L) M) (_ : FiniteDimensional (RatFunc L) M)
      (_ : Algebra B M) (_ : IsScalarTower k B M)
      (hM : ∀ z : L[T;T⁻¹], algebraMap B M (algebraMap L[T;T⁻¹] B z) =
        algebraMap (RatFunc L) M (laurentMap L L z))
      (T : TwoOpenResidue sX (U₀ sL f) (Uinf sL f) 2 (deRhamModule k L 1)),
      ∀ θ, T.residue θ = residue L M e B hM θ := by
  let := overlapAlgebra sL hL f hf
  let := overlap_tower sL hL f hf
  let := overlap_finite sL hL f hf
  obtain ⟨M, _, _, _, _, _, _, _, hM⟩ := exists_component k L B hinj
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hM, pencilResidue sL hL f hf L M e hM,
    pencilResidue_apply sL hL f hf L M e hM⟩

end Component

#print axioms pencilResidue_apply
#print axioms exists_pencilResidue

end CycleQ2IncidenceBoundaryProjection
end
