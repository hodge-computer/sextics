import Proposal.IncidenceTraceExtension
import Proposal.GeometricAffineResidueEvaluation
import Proposal.GeometricMarkedProjectionSurvives

/-!
# The local parameter ring at a missing point of the test curve

A point outside a nonempty open of the integral curve is non-generic.
Its prime in any affine chart is therefore nonzero, and the corresponding
localization of the Dedekind chart ring is a DVR. The cotangent module is
free there and has the same rank as at the generic point. All fraction maps
use the specialization to the generic stalk from the extension criterion.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceTraceExtension

open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections CycleQ2CurveNormalGeometry
open scoped KaehlerDifferential

variable {k : Type} [Field k] {C : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of k))

instance stalkLocalRing (x : C) : IsLocalRing (Stalk c x) :=
  inferInstanceAs (IsLocalRing (C.presheaf.stalk x))

instance stalkDomain (x : C) : IsDomain (Stalk c x) :=
  inferInstanceAs (IsDomain (C.presheaf.stalk x))

instance stalkFieldAlgebra (x : C) : Algebra (Stalk c x) (GenericField c) :=
  inferInstanceAs (Algebra (C.presheaf.stalk x) C.functionField)

instance stalkFieldTower (x : C) : IsScalarTower k (Stalk c x) (GenericField c) :=
  IsScalarTower.of_algebraMap_eq fun a => ((stalkToField c x).commutes a).symm

instance stalkFractionRing (x : C) : IsFractionRing (Stalk c x) (GenericField c) :=
  inferInstanceAs (IsFractionRing (C.presheaf.stalk x) C.functionField)

instance stalkCharZero [CharZero k] (x : C) : CharZero (Stalk c x) :=
  charZero_of_injective_algebraMap (algebraMap k (Stalk c x)).injective

instance genericCharZero [CharZero k] : CharZero (GenericField c) :=
  charZero_of_injective_algebraMap (algebraMap k (GenericField c)).injective

/-- The fraction map used for the local trace is the map defining regularity. -/
theorem regularAt_of_mem_range (x : C) (ξ : deRhamModule k (GenericField c) 1)
    (hξ : ξ ∈ LinearMap.range (deRhamMap
      (IsScalarTower.toAlgHom k (Stalk c x) (GenericField c)) 1)) :
    RegularAt c x ξ := hξ

private theorem prime_ne_bot {W : C.Opens} (hW : IsAffineOpen W) (x : C) (hx : x ∈ W)
    (hne : x ≠ genericPoint C) : (hW.primeIdealOf ⟨x, hx⟩).asIdeal ≠ ⊥ := by
  let : Nonempty W := ⟨⟨x, hx⟩⟩
  intro h
  have he : hW.primeIdealOf ⟨x, hx⟩ = genericPoint (Spec Γ(C, W)) := by
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext h
  apply hne
  rw [← hW.primeIdealOf_genericPoint] at he
  exact (hW.fromSpec_primeIdealOf ⟨x, hx⟩).symm.trans
    ((congrArg hW.fromSpec he).trans (hW.fromSpec_primeIdealOf _))

variable [CharZero k] [LocallyOfFiniteType c] {D : Scheme.{0}} [Nonempty D]
  (j : D ⟶ C) [IsOpenImmersion j]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))

include hstalk hdim in
/-- Every missing point has a discrete valuation ring as its actual stalk. -/
theorem boundary_dvr (x : C) (hx : x ∉ j.opensRange) :
    IsDiscreteValuationRing (Stalk c x) := by
  obtain ⟨d⟩ := (inferInstance : Nonempty D)
  let : Nonempty j.opensRange := ⟨⟨j d, Set.mem_range_self d⟩⟩
  have hne : x ≠ genericPoint C := fun e => hx (e.symm ▸ generic_mem j.opensRange)
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, _⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ Set.univ from trivial)
      isOpen_univ
  let : Nonempty W := ⟨⟨x, hxW⟩⟩
  let : IsDedekindDomain Γ(C,W) := sections_dedekind c hstalk hdim W hW
  let : Algebra Γ(C,W) (Stalk c x) :=
    TopCat.Presheaf.algebra_section_stalk C.presheaf ⟨x, hxW⟩
  let q := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  let : q.IsPrime := (hW.primeIdealOf ⟨x, hxW⟩).isPrime
  let : IsLocalization.AtPrime (Stalk c x) q := hW.isLocalization_stalk ⟨x, hxW⟩
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain Γ(C,W)
    (prime_ne_bot hW x hxW hne) (Stalk c x)

include hstalk hdim in
private theorem local_smooth (x : C) :
    Algebra.FormallySmooth k (Stalk c x) ∧ Algebra.EssFiniteType k (Stalk c x) := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, _⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ Set.univ from trivial)
      isOpen_univ
  let : Nonempty W := ⟨⟨x, hxW⟩⟩
  let : IsDedekindDomain (Sec c W) := sections_dedekind c hstalk hdim W hW
  let : Algebra.FiniteType k (Sec c W) := sections_finiteType c W hW
  let : Algebra.Smooth k (Sec c W) := CycleQ2AffinePrimitiveSmooth.smooth_of_isDedekindDomain
  let : Algebra (Sec c W) (Stalk c x) :=
    TopCat.Presheaf.algebra_section_stalk C.presheaf ⟨x, hxW⟩
  let : IsScalarTower k (Sec c W) (Stalk c x) :=
    IsScalarTower.of_algebraMap_eq fun a => ((toStalk c hxW).commutes a).symm
  let q : Ideal (Sec c W) := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  let : q.IsPrime := (hW.primeIdealOf ⟨x, hxW⟩).isPrime
  let : IsLocalization.AtPrime (Stalk c x) q := hW.isLocalization_stalk ⟨x, hxW⟩
  let : Algebra.FormallySmooth (Sec c W) (Stalk c x) :=
    Algebra.FormallySmooth.of_isLocalization (Rₘ := Stalk c x) q.primeCompl
  let : Algebra.EssFiniteType (Sec c W) (Stalk c x) :=
    Algebra.EssFiniteType.of_isLocalization _ q.primeCompl
  exact ⟨Algebra.FormallySmooth.comp k (Sec c W) _, Algebra.EssFiniteType.comp k (Sec c W) _⟩

variable [SmoothOfRelativeDimension 1 c]

include hstalk hdim in
/-- A basis of the local cotangent module, including at the omitted points. -/
def stalkBasis (x : C) : Module.Basis (Fin 1) (Stalk c x) Ω[Stalk c x⁄k] := by
  let : Algebra.FormallySmooth k (Stalk c x) := (local_smooth c hstalk hdim x).1
  let : Algebra.EssFiniteType k (Stalk c x) := (local_smooth c hstalk hdim x).2
  let : Module.Free (Stalk c x) Ω[Stalk c x⁄k] := Module.free_of_flat_of_isLocalRing
  let S := nonZeroDivisors (Stalk c x)
  let f := KaehlerDifferential.map k k (Stalk c x) (GenericField c)
  let : IsLocalizedModule S f := KaehlerDifferential.isLocalizedModule_map _ _ _ S
  have h := Module.finrank_of_isLocalizedModule_of_free (GenericField c) S f
  exact (Module.finBasis (Stalk c x) Ω[Stalk c x⁄k]).reindex
    (finCongr (h.symm.trans (generic_rank_of_smooth c 1)))

end CycleQ2IncidenceTraceExtension
end

/-!
## A common generic fiber for all boundary stalks

The generic point of the integral time curve determines a single base change
of the total family. For each local time ring the map from that fiber to the
local model is the base change of the fraction map. We retain the original
structural coefficients on the generic field and all stalks.
-/

noncomputable section

namespace CycleQ2IncidenceBoundaryGenericFiber

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2IncidenceTraceExtension (Stalk)
open CycleQ2AffineResidueEvaluation (specBase)

variable {k : Type} [Field k] {C : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of k))

/-- The canonical morphism of the generic point, independent of a local chart. -/
def fromGeneric : Spec (CommRingCat.of (GenericField c)) ⟶ C :=
  C.fromSpecStalk (genericPoint C)

/-- The fraction map used for the local trace. -/
abbrev fractionMap (x : C) : Spec (CommRingCat.of (GenericField c)) ⟶
    Spec (C.presheaf.stalk x) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Stalk c x) (GenericField c)))

@[reassoc (attr := simp)]
theorem fractionMap_fromSpecStalk (x : C) :
    fractionMap c x ≫ C.fromSpecStalk x = fromGeneric c :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec C).specializes
    (show x ∈ Set.univ from trivial))

omit [IsIntegral C] in
@[reassoc]
theorem fromSpecStalk_base (x : C) :
    C.fromSpecStalk x ≫ c = specBase k (Stalk c x) := by
  change C.fromSpecStalk x ≫ c = Spec.map (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    c.appLE ⊤ (c ⁻¹ᵁ ⊤) le_rfl) ≫ C.presheaf.germ ⊤ x trivial)
  rw [Scheme.Hom.appLE_eq_app]
  change C.fromSpecStalk x ≫ c = Spec.map (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    c.appTop) ≫ C.presheaf.germ ⊤ x trivial)
  rw [Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ, Category.assoc, Spec.map_comp,
    ← Category.assoc C.toSpecΓ, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

@[reassoc]
theorem fromGeneric_base : fromGeneric c ≫ c = specBase k (GenericField c) :=
  fromSpecStalk_base c (genericPoint C)

@[reassoc]
theorem fractionMap_base (x : C) :
    fractionMap c x ≫ specBase k (Stalk c x) = specBase k (GenericField c) := by
  erw [← fromSpecStalk_base, fractionMap_fromSpecStalk_assoc, fromGeneric_base]

variable {N : Scheme.{0}} (p : N ⟶ C)

/-- One generic fiber for the entire family. -/
abbrev XL := pullback p (fromGeneric c)

/-- Comparison of the common generic fiber with the model at a point of the curve. -/
def g (x : C) : XL c p ⟶ pullback p (C.fromSpecStalk x) :=
  pullback.lift (pullback.fst p (fromGeneric c))
    (pullback.snd p (fromGeneric c) ≫ fractionMap c x)
    (by rw [Category.assoc, fractionMap_fromSpecStalk, pullback.condition])

@[reassoc (attr := simp)]
theorem g_fst (x : C) :
    g c p x ≫ pullback.fst p (C.fromSpecStalk x) = pullback.fst p (fromGeneric c) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem g_snd (x : C) :
    g c p x ≫ pullback.snd p (C.fromSpecStalk x) =
      pullback.snd p (fromGeneric c) ≫ fractionMap c x :=
  pullback.lift_snd _ _ _

theorem g_isPullback (x : C) :
    IsPullback (g c p x) (pullback.snd p (fromGeneric c))
      (pullback.snd p (C.fromSpecStalk x)) (fractionMap c x) := by
  refine IsPullback.of_right ?_ (g_snd c p x) (IsPullback.of_hasPullback p (C.fromSpecStalk x))
  rw [g_fst, fractionMap_fromSpecStalk]
  exact IsPullback.of_hasPullback p (fromGeneric c)

instance g_affine (x : C) : IsAffineHom (g c p x) :=
  MorphismProperty.of_isPullback (g_isPullback c p x).flip (isAffineHom_of_isAffine _)

@[reassoc]
theorem g_over (x : C) :
    g c p x ≫ pullback.snd p (C.fromSpecStalk x) ≫ C.fromSpecStalk x ≫ c =
      pullback.snd p (fromGeneric c) ≫ fromGeneric c ≫ c := by
  rw [g_snd_assoc, fractionMap_fromSpecStalk_assoc]

@[reassoc]
theorem g_over_base (x : C) :
    g c p x ≫ pullback.snd p (C.fromSpecStalk x) ≫ specBase k (Stalk c x) =
      pullback.snd p (fromGeneric c) ≫ specBase k (GenericField c) := by
  erw [g_snd_assoc, fractionMap_base]

section Separated

variable [IsSeparated p]

omit [IsIntegral C] in
private theorem separated_baseChange {S : Scheme.{0}} [S.IsSeparated] (u : S ⟶ C) :
    (pullback p u).IsSeparated := by
  refine ⟨?_⟩
  rw [← terminal.comp_from (pullback.snd p u)]
  infer_instance

theorem genericSeparated : (XL c p).IsSeparated :=
  separated_baseChange p (fromGeneric c)

omit [IsIntegral C] in
theorem stalkSeparated (_c : C ⟶ Spec (CommRingCat.of k)) (q : N ⟶ C) [IsSeparated q]
    (x : C) : (pullback q (C.fromSpecStalk x)).IsSeparated :=
  separated_baseChange q (C.fromSpecStalk x)

end Separated

end CycleQ2IncidenceBoundaryGenericFiber
end

/-!
## The marked time test omits a point

The test open also embeds in the affine generic fiber of the marked
neighborhood. If it covered the whole proper curve, that embedding would
be finite, making the curve affine and therefore finite over the ground
field. This contradicts smooth relative dimension one.
-/

noncomputable section

namespace CycleQ2IncidenceBoundaryPoint

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

section Curve

variable {k : Type} [Field k] {C D B : Scheme.{0}} [Nonempty C]
  (c : C ⟶ Spec (CommRingCat.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]

include c in
/-- A nonempty smooth proper curve cannot be affine. -/
theorem not_affine : ¬ IsAffine C := by
  intro hC
  have : IsFinite c := IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨inferInstance, isAffineHom_of_isAffine _⟩
  have : IsLocallyArtinian C := IsLocallyArtinian.of_locallyQuasiFinite c
  have hd : 1 ≤ topologicalKrullDim C := by
    simpa only [Nat.cast_one] using CycleQ2SmoothDimensionLower.le_topologicalKrullDim 1 c
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0)
    (hd.trans (topologicalKrullDim_zero_of_discreteTopology C))

/-- An open of the proper curve admitting an open immersion into an affine
scheme over the same field has nonempty complement. -/
theorem exists_boundary (j : D ⟶ C) [IsOpenImmersion j]
    [IsAffine B] (b : B ⟶ Spec (CommRingCat.of k))
    (v : D ⟶ B) [IsOpenImmersion v] (hv : v ≫ b = j ≫ c) :
    ∃ x : C, x ∉ j.opensRange := by
  by_contra! h
  have : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j
    (top_unique (fun x _ => h x))
  have : IsProper (v ≫ b) := by rw [hv]; infer_instance
  have : IsProper v := IsProper.of_comp v b
  have : IsFinite v := IsFinite.of_isProper_of_locallyQuasiFinite v
  exact not_affine c (isAffine_of_isAffineHom (inv j ≫ v))

end Curve

open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing monicBase toRaw)
open CycleQ2LiteralIncidenceRelativeSpread (Time)
open CycleQ2LiteralIncidenceRelativeNormalization (normalizedMap openInclusion)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField)
open CycleQ2LiteralIncidenceGenericModel (inclusion projection genericMorphism)
open CycleQ2LiteralIncidenceGenericSmoothCurve (testMap)
open CycleQ2MarkedGenericSurvives (SeedCompatible)

variable {C D : Scheme.{0}} [Nonempty C]

/-- The preimage of the marked affine chart is affine over the generic field. -/
theorem test_affine (V : parameterScheme.Opens) {U : (Time toRaw V).Opens}
    (hU : IsAffineOpen U) : IsAffineOpen ((testMap V) ⁻¹ᵁ U) := by
  have : IsAffine monicBase := inferInstanceAs (IsAffine (Spec (CommRingCat.of MonicRing)))
  have h : IsAffineHom genericMorphism := isAffineHom_of_isAffine _
  have pb := (IsPullback.of_hasPullback (pullback.snd genericMorphism (normalizedMap V))
    (openInclusion V)).flip.paste_vert (IsPullback.of_hasPullback genericMorphism (normalizedMap V)).flip
  have : IsAffineHom (testMap V) := MorphismProperty.of_isPullback pb.flip h
  exact hU.preimage (testMap V)

theorem exists_of_chart (V : parameterScheme.Opens) {U : (Time toRaw V).Opens}
    (hU : IsAffineOpen U) (c : C ⟶ Spec (CommRingCat.of genericField))
    [IsProper c] [SmoothOfRelativeDimension 1 c] (j : D ⟶ C) [IsOpenImmersion j]
    (v : D ⟶ ((testMap V) ⁻¹ᵁ U).toScheme) [IsOpenImmersion v]
    (hv : v ≫ ((testMap V) ⁻¹ᵁ U).ι ≫ inclusion V ≫ projection V = j ≫ c) :
    ∃ x : C, x ∉ j.opensRange := by
  have : IsAffine ((testMap V) ⁻¹ᵁ U).toScheme := test_affine V hU
  exact exists_boundary c j _ v hv

/-- Apply the criterion to the same time open used in the marked calculation. -/
theorem exists_of_seed (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
    (c : C ⟶ Spec (CommRingCat.of genericField)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (r : C ⟶ Completion V) (j : D ⟶ C) [IsOpenImmersion j] (a : D ⟶ Time toRaw V)
    (hSeed : SeedCompatible t V hV c r j a) :
    ∃ x : C, x ∉ j.opensRange := by
  obtain ⟨_, U, hU, _, _, _, _, rK, v, hv, _, _, hvr, hrc, _⟩ := hSeed
  refine exists_of_chart V hU c j v ?_
  rw [← Category.assoc _ (inclusion V), ← Category.assoc, hvr, Category.assoc, hrc]

end CycleQ2IncidenceBoundaryPoint
end

/-!
## Dimension of the generic curve of the incidence closure

The generic time point factors through the nonempty test open. The pullback
square of the test family persists after factoring through its scheme-theoretic
image. Thus the generic fiber of the closure is itself a smooth curve.
Its nonemptiness follows from openness of the smooth projection and the
marked point of the test surface.
-/

noncomputable section

namespace CycleQ2IncidenceBoundaryDimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open CycleQ2IncidenceBoundaryGenericFiber (XL fromGeneric)
open CycleQ2CurveGenericSections (GenericField generic_mem)

section Family

variable {k : Type} [Field k] {C D Z Y : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of k)) (q : Z ⟶ D) (m : Z ⟶ Y) (j : D ⟶ C)
  (f : Y ⟶ C) (h : IsPullback q m j f)

omit [IsIntegral C] in
include h in
/-- Factoring one side through the image leaves the test pullback unchanged. -/
theorem test_image_square : IsPullback q m.toImage j (m.imageι ≫ f) := by
  have hi : IsPullback (𝟙 Z) m.toImage m m.imageι :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, Scheme.Hom.toImage_imageι]⟩
  simpa only [Category.id_comp] using hi.paste_horiz h

variable [IsOpenImmersion j]

/-- The generic point of an integral scheme lies in any nonempty open
subscheme. This gives a factorization on schemes. -/
theorem generic_lift [Nonempty D] :
    ∃ v : Spec (CommRingCat.of (GenericField c)) ⟶ D, v ≫ j = fromGeneric c := by
  obtain ⟨d⟩ := (inferInstance : Nonempty D)
  let : Nonempty j.opensRange := ⟨⟨j d, Set.mem_range_self d⟩⟩
  have hr : Set.range (fromGeneric c) ⊆ Set.range j := by
    change Set.range (C.fromSpecStalk (genericPoint C)) ⊆ Set.range j
    rw [Scheme.range_fromSpecStalk]
    intro y hy
    exact hy.mem_open j.opensRange.isOpen (generic_mem j.opensRange)
  exact ⟨IsOpenImmersion.lift j _ hr, IsOpenImmersion.lift_fac _ _ _⟩

include h in
theorem generic_image_smooth [Nonempty D] (hq : SmoothOfRelativeDimension 1 q) :
    SmoothOfRelativeDimension 1 (pullback.snd (m.imageι ≫ f) (fromGeneric c)) := by
  obtain ⟨v, hv⟩ := generic_lift c j
  have hs : IsPullback (pullback.snd (m.imageι ≫ f) (fromGeneric c))
      (pullback.fst (m.imageι ≫ f) (fromGeneric c)) (v ≫ j) (m.imageι ≫ f) := by
    rw [hv]
    exact (IsPullback.of_hasPullback _ _).flip
  have hpb := IsPullback.of_bot' hs (test_image_square q m j f h)
  exact (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback hpb.flip hq

include h in
theorem generic_image_nonempty [Nonempty Z] (hq : SmoothOfRelativeDimension 1 q) :
    Nonempty (XL c (m.imageι ≫ f)) := by
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have ho : IsOpen (Set.range (q ≫ j)) := (q ≫ j).isOpenMap.isOpen_range
  have hmem : genericPoint C ∈ Set.range (q ≫ j) :=
    ((genericPoint_spec C).mem_open_set_iff ho).mpr (by simpa using Set.range_nonempty (q ≫ j))
  obtain ⟨z, hz⟩ := hmem
  let x := IsLocalRing.closedPoint (C.presheaf.stalk (genericPoint C))
  have hx : (m.imageι ≫ f) (m.toImage z) = fromGeneric c x := by
    rw [← Scheme.Hom.comp_apply, ← (test_image_square q m j f h).w, hz]
    exact Scheme.fromSpecStalk_closedPoint.symm
  obtain ⟨y, _⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hx
  exact ⟨y⟩

end Family

open CycleQ2LiteralIncidenceRelativeSpread CycleQ2LiteralIncidenceNormalizedSlice
  CycleQ2LiteralIncidenceRelativeCompletion CycleQ2LiteralIncidenceGenericCorrespondence
  CycleQ2GenericSmoothCurveGraph
open CycleQ2IncidenceEtaleParameter (parameterScheme)

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}} [IsIntegral C]
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V)
  [IsOpenImmersion j]

/-- The common generic fiber of the closure has a smooth structure morphism
of relative dimension one. -/
theorem generic_smooth [Nonempty D] (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t)) :
    let m := fromTest V t r j a ha
    SmoothOfRelativeDimension 1 (pullback.snd (m.imageι ≫ toCurve V t r) (fromGeneric c)) := by
  exact generic_image_smooth c _ _ j _ (test_square V t r j a ha)
    ((smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback a (curveMap toRaw V t)).flip hs)

/-- Any point on the test surface ensures that the generic fiber is nonempty. -/
theorem generic_nonempty [Nonempty (TestSurface V t a)]
    (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t)) :
    let m := fromTest V t r j a ha
    Nonempty (XL c (m.imageι ≫ toCurve V t r)) :=
  generic_image_nonempty c _ _ j _ (test_square V t r j a ha)
    ((smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback a (curveMap toRaw V t)).flip hs)

/-- The marked test point ensures that the generic fiber has dimension at least one. -/
theorem generic_dimension [Nonempty (TestSurface V t a)]
    (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t)) :
    let m := fromTest V t r j a ha
    1 ≤ topologicalKrullDim (XL c (m.imageι ≫ toCurve V t r)) := by
  let m := fromTest V t r j a ha
  let p := m.imageι ≫ toCurve V t r
  obtain ⟨z⟩ := (inferInstance : Nonempty (TestSurface V t a))
  have : Nonempty D := ⟨pullback.fst a (curveMap toRaw V t) z⟩
  have : Nonempty (XL c p) := generic_nonempty V t r c j a ha hs
  have : SmoothOfRelativeDimension 1 (pullback.snd p (fromGeneric c)) :=
    generic_smooth V t r c j a ha hs
  simpa only [Nat.cast_one] using
    CycleQ2SmoothDimensionLower.le_topologicalKrullDim 1 (pullback.snd p (fromGeneric c))

end CycleQ2IncidenceBoundaryDimension
end

#print axioms CycleQ2IncidenceTraceExtension.boundary_dvr
#print axioms CycleQ2IncidenceTraceExtension.stalkBasis
#print axioms CycleQ2IncidenceTraceExtension.regularAt_of_mem_range
#print axioms CycleQ2IncidenceBoundaryPoint.exists_of_seed
#print axioms CycleQ2IncidenceBoundaryDimension.generic_dimension
