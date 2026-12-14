import Proposal.IncidenceNativeIntegration
import Proposal.ActualNormalizedGraphGeometry
import Proposal.GeometricIncidenceAtlasClass

section

/-!
# Comparing the generic graph with the marked time family

The closure retains the original family over the test open. Pulling this
square back to the time function field identifies the generic pencil's
source with the fiber of the local time family. The two spatial projections
agree after transport through the monic threefold.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2IncidenceTimeTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceRelativeCorrespondence (ambientStructure ambientProjection)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField genericPoint genericAmbient genericAmbientProjection)
open CycleQ2LiteralIncidenceCylinderMap (universalAmbientToBase universalPoint)
open CycleQ2GenericSmoothCurveGraph
open CycleQ2IncidenceBoundaryGenericFiber (XL fromGeneric)
open CycleQ2IncidenceBoundaryDimension (test_image_square)
open CycleQ2IncidenceBoundaryProjection (spatialMap spatialMap_over target_affine)
open CycleQ2IncidenceBoundaryTrace (spatial_over)
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2MonicGenericAmbientChart (rawPoint genericCoeff basePoint)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (toBase threefold)
open CycleQ2GeometricHodgeThreefoldIncidence (nativeIso)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeFibreIso genericHodgeFibreIso_toRaw generic_cartesian)
open CycleQ2NativeGenericSmooth (nativeComparison base rawP)

section Spatial

/-- The raw coefficient map is also the projection from the generic
incidence ambient followed by the universal hypersurface isomorphism. -/
theorem genericHodgeIso_raw :
    genericHodgeIso.inv ≫ rawMap =
      pullback.fst ambientStructure genericPoint ≫ pullback.snd toRaw universalAmbientToBase ≫
        (nativeIso universalPoint).inv := by
  have h : nativeComparison.hom ≫ pullback.fst ambientStructure genericPoint ≫
        pullback.snd toRaw universalAmbientToBase =
      pullback.snd base rawP ≫ (nativeIso universalPoint).hom := by
    have hs : ((pullbackRightPullbackFstIso toRaw universalAmbientToBase basePoint).inv ≫
        (pullbackSymmetry genericPoint ambientStructure).hom) ≫
        pullback.fst ambientStructure genericPoint ≫ pullback.snd toRaw universalAmbientToBase =
          pullback.snd (basePoint ≫ toRaw) universalAmbientToBase := by
      erw [Category.assoc, pullbackSymmetry_hom_comp_fst_assoc, pullbackRightPullbackFstIso_inv_snd_snd]
    unfold nativeComparison
    rw [Iso.trans_hom, Category.assoc]
    refine (congrArg (fun z => _ ≫ z) hs).trans ?_
    exact IsPullback.isoPullback_hom_snd _
  apply (cancel_epi genericHodgeIso.hom).mp
  rw [Iso.hom_inv_id_assoc, genericHodgeIso, Iso.trans_hom, Category.assoc,
    ← Category.assoc (pullback.fst _ _), ← Category.assoc nativeComparison.hom, h,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact genericHodgeFibreIso_toRaw.symm

theorem modelMap_eq_of_raw {X Y : Scheme}
    (s : X ⟶ Spec (CommRingCat.of genericField)) (g : Y ⟶ threefold rawPoint) (f : X ⟶ Y)
    (hf : f ≫ g ≫ toBase rawPoint = s ≫ Spec.map (CommRingCat.ofHom genericCoeff))
    (q : X ⟶ threefold coeff) (hq : q ≫ toBase coeff = s) (e : f ≫ g = q ≫ rawMap) :
    modelMap s g f hf = q :=
  generic_cartesian.hom_ext ((modelMap_over s g f hf).trans hq.symm)
    ((modelMap_raw s g f hf).trans e)

end Spatial

theorem spatial_affine (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
    [IsIntegral C] (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
    (hc : r ≫ structureMap V = c ≫ CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint)
    (j : D ⟶ C) (a : D ⟶ Time toRaw V)
    (ha : j ≫ r = a ≫ CycleQ2LiteralIncidenceRelativeCompletion.inclusion V) :
    let m := fromTest V t r j a ha
    let p := 𝟙 m.image ≫ m.imageι ≫ toCurve V t r
    let q := spatialMap V t r c hc j a ha (𝟙 m.image)
    IsAffineHom (pullback.fst p (fromGeneric c) ≫ q) := by
  intro m p q
  let e := 𝟙 m.image ≫ m.imageι ≫ embeddingGeneric V t r c hc
  let y := pullback.snd ambientStructure CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint
  have hp : e ≫ pullback.fst c y = p := by
    simp only [e, p, y, Category.assoc, embeddingGeneric_toCurve]
  have hq : e ≫ pullback.snd c y ≫ genericHodgeIso.inv = q := by
    simp only [e, q, spatialMap, m, y, Category.assoc, embeddingGeneric_toAmbient_assoc]
  let : IsAffineHom e := by unfold e; infer_instance
  let : IsAffineHom (pullback.fst p (fromGeneric c) ≫ e ≫ pullback.snd c y) :=
    target_affine c y e p hp (fromGeneric c)
  have h : IsAffineHom ((pullback.fst p (fromGeneric c) ≫ e ≫ pullback.snd c y) ≫
      genericHodgeIso.inv) := inferInstance
  simpa only [Category.assoc, hq] using h

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ inclusion V)

local notation "m" => fromTest V t r j a ha
local notation "p" => 𝟙 (Scheme.Hom.image (m)) ≫ Scheme.Hom.imageι (m) ≫ toCurve V t r
local notation "q" => spatialMap V t r c hc j a ha (𝟙 (Scheme.Hom.image (m)))
local notation "z" => pullback.snd a (curveMap toRaw V t)

/-- This equality keeps track of the projection on the original test
surface before extending scalars to the time function field. -/
theorem test_spatial :
    (m).toImage ≫ (q) ≫ rawMap = (z) ≫ project t V := by
  have ht : toGenericGraph V t r c hc ≫ genericAmbientProjection V t ≫
      pullback.fst ambientStructure genericPoint =
      toGraph V t r ≫ ambientProjection V t := by
    simp only [genericAmbientProjection,
      CycleQ2CoefficientBaseChange.changeMap_fst, toGenericGraph, pullback.lift_fst_assoc]
  simp only [spatialMap, Category.id_comp, Category.assoc, Scheme.Hom.toImage_imageι_assoc,
    genericHodgeIso_raw]
  rw [← Category.assoc (genericAmbientProjection V t), ← Category.assoc (toGenericGraph V t r c hc), ht,
    ← Category.assoc (m), test_to_original_ambient, Category.assoc]
  rfl

variable [IsIntegral C] {B : Type} [CommRing B] (u : Spec (CommRingCat.of B) ⟶ Time toRaw V)
  (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)
  (φ : B →+* GenericField c) (hφ : Spec.map (CommRingCat.ofHom φ) ≫ u = v ≫ a)

local notation "Y" => XL c (p)
local notation "x₁" => pullback.fst (p) (fromGeneric c)
local notation "x₂" => pullback.snd (p) (fromGeneric c)
local notation "sZ" => (x₂) ≫ fromGeneric c ≫ c

include hv hφ in
theorem generic_family_square :
    ∃ f : (Y) ⟶ family t V u,
      IsPullback f (x₂) (overTime t V u) (Spec.map (CommRingCat.ofHom φ)) ∧
        f ≫ projection t V u = ((x₁) ≫ (q)) ≫ rawMap := by
  have hs : IsPullback (x₂) (x₁) (v ≫ j) (p) := by
    rw [hv]
    exact (IsPullback.of_hasPullback _ _).flip
  have hi : IsPullback (pullback.fst a (curveMap toRaw V t)) (m).toImage j (p) := by
    rw [Category.id_comp]
    exact test_image_square _ _ _ _ (test_square V t r j a ha)
  obtain ⟨w, hw, hw'⟩ : ∃ w : (Y) ⟶ TestSurface V t a,
      IsPullback (x₂) w v (pullback.fst a (curveMap toRaw V t)) ∧ w ≫ (m).toImage = (x₁) :=
    ⟨_, hs.of_bot' hi, hi.lift_snd _ _ _⟩
  have h := hw.paste_vert (IsPullback.of_hasPullback a (curveMap toRaw V t))
  rw [← hφ] at h
  have ht := IsPullback.of_hasPullback u (curveMap toRaw V t)
  refine ⟨_, (h.of_bot' ht).flip, ?_⟩
  unfold projection
  rw [IsPullback.lift_snd_assoc, Category.assoc, ← test_spatial V t r c hc j a ha,
    ← Category.assoc w, hw', Category.assoc (x₁)]

local notation "sL" => fromGeneric c ≫ c
local notation "line" => CycleQ2ProjectiveLineStructure.structureMap genericField

include hv hφ in
/-- A pencil on the generic graph computes the trace on the actual generic
fiber of the marked family, using precisely the gradient charts. -/
theorem exists_generic_family
    (π : (Y) ⟶ pullback (sL) (line))
    (hπ : π ≫ pullback.fst (sL) (line) = (x₂)) :
    ∃ f : (Y) ⟶ family t V u,
      IsPullback f (π ≫ pullback.fst (sL) (line)) (overTime t V u) (Spec.map (CommRingCat.ofHom φ)) ∧
      f ≫ projection t V u = ((x₁) ≫ (q)) ≫ rawMap ∧
      f ≫ overCoefficients t V u = (sZ) ≫ Spec.map (CommRingCat.ofHom genericRaw) ∧
      (∀ i, IsAffineOpen (f ⁻¹ᵁ grad t V u i)) ∧ (⨆ i, f ⁻¹ᵁ grad t V u i) = ⊤ := by
  obtain ⟨f, cart, e⟩ := generic_family_square V t r c hc j a ha u v hv φ hφ
  have hq := spatial_over c (p) (q) (spatialMap_over V t r c hc j a ha (𝟙 (m).image)) (fromGeneric c)
  have hf : f ≫ overCoefficients t V u = (sZ) ≫ Spec.map (CommRingCat.ofHom genericRaw) := by
    change f ≫ projection t V u ≫ toBase rawPoint = (sZ) ≫ Spec.map (CommRingCat.ofHom genericCoeff)
    rw [← Category.assoc f, e, Category.assoc ((x₁) ≫ (q)), raw_over,
      ← Category.assoc ((x₁) ≫ (q)), hq]
  refine ⟨f, by rw [hπ]; exact cart, e, hf, ?_, generic_cover (sZ) (projection t V u) f hf⟩
  intro i
  have : IsAffineHom ((x₁) ≫ (q)) := spatial_affine V t r c hc j a ha
  change IsAffineOpen (f ⁻¹ᵁ (projection t V u ⁻¹ᵁ CycleQ2RelativeColumn.patch rawPoint i))
  rw [← Scheme.Hom.comp_preimage, patch_eq _ _ e.symm i]
  exact (CycleQ2GenericDoublePoleAtlas.gradientPatch_affine i).preimage _

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.exists_generic_family
#print axioms CycleQ2IncidenceTimeTrace.modelMap_eq_of_raw

end

section

/-!
## The first column and the generic trace line

Lift the marked generator by Nakayama and clear a time denominator.
Every class on the generic curve is then a multiple of the specialized
first column. Identifying that column with the native spatial edge makes
the result independent of the construction of the pencil.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTimeTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2MarkedTimeCohomology (timeComplex forgetTime)
open CycleQ2RelativeRowSpecialization (onClass)
open scoped TensorProduct

section Generic

variable {R k B L : Type} [CommRing R] [CommRing k] [CommRing B] [Field L] [Algebra B L]
    {X Y : Scheme} (s : X ⟶ Spec (CommRingCat.of k)) (t : Y ⟶ Spec (CommRingCat.of R))
    (f : X ⟶ Y) (q : X ⟶ Spec (CommRingCat.of L)) (p : Y ⟶ Spec (CommRingCat.of B))
    (cart : IsPullback f q p (Spec.map (CommRingCat.ofHom (algebraMap B L))))
    {m : ℕ} (U : Fin m → Y.Opens)

private abbrev invFamily := fun i => f ⁻¹ᵁ U i

include cart in
theorem specialize_forget (φ : R →+* k)
    (hf : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom φ))
    (y : (cechCohomComplex t U 2).H 1) :
    timeSpecialize φ s t hf (algebraMap B L) q p cart.w U ((forgetTime t p U 2).symm y) =
      (forgetTime s q (invFamily f U) 2).symm
        (onClass φ s t hf (invFamily f U) U id (fun _ => le_rfl) 2 y) := by
  apply (forgetTime s q (invFamily f U) 2).injective
  change (forgetTime s q (invFamily f U) 2)
    ((forgetTime s q (invFamily f U) 2).symm
      (onClass φ s t hf (invFamily f U) U id (fun _ => le_rfl) 2
        (forgetTime t p U 2 ((forgetTime t p U 2).symm y)))) = _
  simp only [AddEquiv.apply_symm_apply]

open IsLocalRing (ResidueField maximalIdeal)

variable [Algebra R k] [Algebra.FormallyUnramified R k]
    [IsDomain B] [IsLocalRing B] [IsFractionRing B L] [NoetherianSpace Y]
    [Module.Finite B ((timeComplex t p U 2).H 1)]

include cart in
theorem generic_span (hf : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom (algebraMap R k)))
    (hd : Module.finrank (ResidueField B)
      (ResidueField B ⊗[B] (timeComplex t p U 2).H 1) ≤ 1)
    (x : (timeComplex t p U 2).H 1)
    (hx : x ∉ maximalIdeal B • (⊤ : Submodule B ((timeComplex t p U 2).H 1)))
    (z : (timeComplex s q (invFamily f U) 2).H 1) :
    ∃ a : L, a • timeSpecialize (algebraMap R k) s t hf (algebraMap B L) q p cart.w U x = z := by
  obtain ⟨r, hr, y, hy⟩ := clear_time s t f hf q p cart U z
  obtain ⟨b, rfl⟩ := generate_of_marked hd hx y
  have hr' := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hr
  rw [map_smulₛₗ] at hy
  exact ⟨(algebraMap B L r)⁻¹ * algebraMap B L b, by rw [mul_smul, ← hy, inv_smul_smul₀ hr']⟩

end Generic

open CycleQ2MonicGenericAmbientChart (rawPoint genericCoeff)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2RelativeColumn (patch projectivePullClass)
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing)
open CycleQ2IncidenceTimeCurve (SexticRing)
open IsLocalRing (ResidueField maximalIdeal)

local notation "K" => FractionRing MonicRing

section Universal

variable {B L : Type} [CommRing B] [IsDomain B] [IsLocalRing B]
  [Field L] [Algebra B L] [IsFractionRing B L]
  {X Y : Scheme.{0}} [NoetherianSpace Y] (s : X ⟶ Spec (CommRingCat.of K))
  (g : Y ⟶ threefold rawPoint) (f : X ⟶ Y)
  (hf : f ≫ g ≫ toBase rawPoint = s ≫ Spec.map (CommRingCat.ofHom genericCoeff))
  (q : X ⟶ Spec (CommRingCat.of L)) (p : Y ⟶ Spec (CommRingCat.of B))
  (cart : IsPullback f q p (Spec.map (CommRingCat.ofHom (algebraMap B L))))
  (hA : ∀ i, IsAffineOpen (f ⁻¹ᵁ g ⁻¹ᵁ patch rawPoint i))

private abbrev atlas := fun i => g ⁻¹ᵁ patch rawPoint i
local notation "T" => timeComplex (g ≫ toBase rawPoint) p (atlas g) 2
local notation "N" => timeComplex s q (invFamily f (atlas g)) 2

include cart in
theorem native_span [Module.Finite B ((T).H 1)]
    (hd : Module.finrank (ResidueField B) (ResidueField B ⊗[B] (T).H 1) ≤ 1)
    (hx : (forgetTime (g ≫ toBase rawPoint) p (atlas g) 2).symm
      (projectivePullClass rawPoint (g ≫ toBase rawPoint) g rfl 0) ∉
      maximalIdeal B • (⊤ : Submodule B ((T).H 1)))
    (z : (N).H 1) :
    ∃ d : L, d • (forgetTime s q (invFamily f (atlas g)) 2).symm
      (nativeEdge s g f hf hA) = z := by
  let := genericCoeff.toAlgebra
  have : Algebra.FormallyUnramified SexticRing K := genericRaw_unramified
  obtain ⟨d, he⟩ := generic_span s (g ≫ toBase rawPoint) f q p cart (atlas g) hf hd _ hx z
  have e := specialize_forget s (g ≫ toBase rawPoint) f q p cart (atlas g) genericCoeff hf
    (projectivePullClass rawPoint (g ≫ toBase rawPoint) g rfl 0)
  refine ⟨d, ?_⟩
  have hc := native_class s g f hf hA
  exact (congrArg (fun y => d • (forgetTime s q (invFamily f (atlas g)) 2).symm y)
    hc.symm).trans ((congrArg (fun y => d • y) e.symm).trans he)

end Universal

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.native_span

end

section

/-!
## A marked normalized parameter curve with a nonempty test cover

Keep the valuation stalks and affine dimension bounds of the normalized
curve together with the marked test. Removing empty charts ensures every
chart of the test cover may be used to evaluate a generic differential.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2GenericSmoothCurveGraph (TestSurface)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2MarkedGenericSurvives (SeedCompatible)
open CycleQ2ActualNormalizedGraphGeometry (exists_compatible_marked_point_with_geometry)
open CycleQ2IncidenceAtlasClass (testOpen_isSeparated testOpen_hasCover)
open CycleQ2NativeWeightedCover (ambientToField ambient_proper)
open CycleQ2CurveNormalGeometry (exists_nonempty_cover)

/-- All the marked curve, cover and regularity data for the incidence degree test. -/
theorem exists_marked_context :
    ∃ (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (C D : Scheme.{0})
      (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
      (_ : r ≫ structureMap V = c ≫ genericPoint)
      (j : D ⟶ C) (a : D ⟶ Time toRaw V) (_ : j ≫ r = a ≫ inclusion V)
      (_ : IsOpenImmersion j) (_ : IsProper c) (_ : SmoothOfRelativeDimension 1 c)
      (_ : D.IsSeparated) (_ : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
      (U : FinAffineCover D) (_ : IsIntegral C) (_ : ∀ i, Nonempty (U.open_ i))
      (_ : Nonempty D) (_ : Nonempty (TestSurface V t a)) (_ : C.IsSeparated)
      (hV : seedBasePoint ∈ V) (_ : AlgebraicIndependent ℚ t)
      (_ : ∀ i, ChartRegular t i) (_ : SeedCompatible t V hV c r j a)
      (_ : ∀ x : C, ValuationRing (C.presheaf.stalk x))
      (_ : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))
      (_ : Nonempty (FinAffineCover C)) (_ : Nonempty (FinAffineCover D))
      (_ : Nonempty (FinAffineCover genericAmbient)), Nonempty (Fin U.m) := by
  obtain ⟨t, ht, V, hV, C, c, r, hc, D, j, a, ha, seed, ⟨hI, hstalk, hdim⟩,
    _, hp, hc₁, _, hj, _, hs, _, _, _, z, _⟩ := exists_compatible_marked_point_with_geometry
  obtain ⟨reg, _⟩ := seed.1
  obtain ⟨U, hU⟩ := exists_nonempty_cover (testOpen_hasCover c j)
  let d := pullback.fst a (curveMap toRaw V t) z
  have hd : d ∈ ⨆ i, U.open_ i := by rw [U.covers]; trivial
  obtain ⟨i, _⟩ := Opens.mem_iSup.mp hd
  have : IsProper ambientToField := ambient_proper
  exact ⟨t, V, C, D, r, c, hc, j, a, ha, hj, hp, hc₁, testOpen_isSeparated c j, hs,
    U, hI, hU, ⟨d⟩, ⟨z⟩, testOpen_isSeparated c (𝟙 C), hV, ht, reg, seed, hstalk,
    hdim, testOpen_hasCover c (𝟙 C), ⟨U⟩, testOpen_hasCover ambientToField (𝟙 genericAmbient), ⟨i⟩⟩

end CycleQ2IncidenceCupGlobal
end

#print axioms CycleQ2IncidenceCupGlobal.exists_marked_context

end

section

/-!
## The generic graph edge generates the time cohomology

The pullback of the gradient cover computes the cohomology in which the
marked first column generates after localization. Its spatial morphism
agrees with the one defining the component traces of the pencil.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTimeTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceRelativeSpread (Time)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField genericPoint)
open CycleQ2GenericSmoothCurveGraph (fromTest toCurve)
open CycleQ2IncidenceBoundaryGenericFiber (XL fromGeneric)
open CycleQ2IncidenceBoundaryProjection (spatialMap spatialMap_over)
open CycleQ2IncidenceBoundaryTrace (spatial_over)
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (toBase threefold)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2MarkedTimeCohomology (timeComplex forgetTime)
open CycleQ2GenericDoublePoleAtlas (gradientCover gradientPatch)
open CycleQ2IncidenceBoundaryColumn (edgeClass)
open CycleQ2IncidenceTraceRow (column)
open IsLocalRing (ResidueField)
open scoped TensorProduct

open CycleQ2MonicGenericAmbientChart (rawPoint genericCoeff)
open CycleQ2RelativeColumn (coefficients patch projectivePullClass)

private theorem generic_refines {X Y : Scheme}
    (g : Y ⟶ threefold rawPoint) (f : X ⟶ Y) (G : X ⟶ threefold coeff)
    (he : G ≫ rawMap = f ≫ g) :
    ∀ i : Fin 16, f ⁻¹ᵁ g ⁻¹ᵁ patch rawPoint i ≤ G ⁻¹ᵁ gradientPatch i := by
  intro i
  rw [← Scheme.Hom.comp_preimage, patch_eq G _ he i]

/-- The spatial map determines the native edge, so we may compute the span
with any presentation of that map over the raw threefold. -/
private theorem generator_of_projection {B L : Type} [CommRing B] [IsDomain B] [IsLocalRing B]
    [Field L] [Algebra B L] [IsFractionRing B L]
    {X Y : Scheme.{0}} [NoetherianSpace Y] (s : X ⟶ Spec (CommRingCat.of genericField))
    (p : X ⟶ Spec (CommRingCat.of L)) (q : Y ⟶ Spec (CommRingCat.of B))
    (u : Y ⟶ threefold coefficients) (f : X ⟶ Y)
    (cart : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap B L))))
    (hf : f ≫ u ≫ toBase coefficients = s ≫ Spec.map (CommRingCat.ofHom genericCoeff))
    (hA : ∀ i, IsAffineOpen (f ⁻¹ᵁ u ⁻¹ᵁ patch coefficients i))
    (g : X ⟶ threefold coeff) (hg : g ≫ toBase coeff = s)
    (he : f ≫ u = g ≫ rawMap) :
    let T := timeComplex (u ≫ toBase coefficients) q (fun i => u ⁻¹ᵁ patch coefficients i) 2
    Module.Finite B (T.H 1) →
    Module.finrank (ResidueField B) (ResidueField B ⊗[B] T.H 1) ≤ 1 →
    (forgetTime (u ≫ toBase coefficients) q (fun i => u ⁻¹ᵁ patch coefficients i) 2).symm
      (projectivePullClass coefficients (u ≫ toBase coefficients) u rfl 0) ∉
      IsLocalRing.maximalIdeal B • (⊤ : Submodule B (T.H 1)) →
    ∃ (W : FinAffineCover X) (σ : Fin W.m → Fin gradientCover.m)
      (hσ : ∀ i, W.open_ i ≤ g ⁻¹ᵁ gradientCover.open_ (σ i)),
      ∀ z : (timeComplex s p W.open_ 2).H 1,
        ∃ d : L, d • (forgetTime s p W.open_ 2).symm
          (edgeClass hg W gradientCover σ hσ column) = z := by
  intro T fm hd hx
  have eq := modelMap_eq_of_raw s u f hf g hg he
  subst g
  refine ⟨genericCover s u f hf hA, id, generic_refines u f _ (modelMap_raw s u f hf), ?_⟩
  exact native_span s u f hf p q cart hA hd hx

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ inclusion V)
  [IsIntegral C] {B : Type} [CommRing B] (u : Spec (CommRingCat.of B) ⟶ Time toRaw V)
  (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)
  [IsLocalRing B] [IsDomain B] [NoetherianSpace (family t V u)]
  [fm : Module.Finite B ((coherentRow t V u).H 1)]
  [Algebra B (GenericField c)] [IsFractionRing B (GenericField c)]
  (hφ : Spec.map (CommRingCat.ofHom (algebraMap B (GenericField c))) ≫ u = v ≫ a)

local notation "m" => fromTest V t r j a ha
local notation "p" => 𝟙 (Scheme.Hom.image (m)) ≫ Scheme.Hom.imageι (m) ≫ toCurve V t r
local notation "q" => spatialMap V t r c hc j a ha (𝟙 (Scheme.Hom.image (m)))
local notation "hq" => spatialMap_over V t r c hc j a ha (𝟙 (Scheme.Hom.image (m)))
local notation "Y" => XL c (p)
local notation "x₁" => pullback.fst (p) (fromGeneric c)
local notation "x₂" => pullback.snd (p) (fromGeneric c)
local notation "sZ" => (x₂) ≫ fromGeneric c ≫ c
local notation "sL" => fromGeneric c ≫ c
local notation "line" => CycleQ2ProjectiveLineStructure.structureMap genericField

include hv hφ fm in
/-- The spatial edge in the generic pencil calculation generates the first
cohomology of the time family with coefficients in relative two-forms. -/
theorem exists_generic_generator
    (π : (Y) ⟶ pullback (sL) (line))
    (hπ : π ≫ pullback.fst (sL) (line) = (x₂))
    (ht : AlgebraicIndependent ℚ t) (reg : ∀ i, ChartRegular t i)
    (hV : seedBasePoint ∈ V) (b : B →+* DualNumber ℂ)
    (hb : Spec.map (CommRingCat.ofHom b) ≫ u = tangent V hV)
    (hd : Module.finrank (ResidueField B) (ResidueField B ⊗[B] (coherentRow t V u).H 1) ≤ 1) :
    ∃ (W : FinAffineCover (Y)) (σ : Fin W.m → Fin gradientCover.m)
      (hσ : ∀ i, W.open_ i ≤ ((x₁) ≫ (q)) ⁻¹ᵁ gradientCover.open_ (σ i)),
      ∀ z : (timeComplex (sZ) (π ≫ pullback.fst (sL) (line)) W.open_ 2).H 1,
        ∃ d : GenericField c,
          d • (forgetTime (sZ) (π ≫ pullback.fst (sL) (line)) W.open_ 2).symm
            (edgeClass (spatial_over c (p) (q) (hq) (fromGeneric c)) W gradientCover σ hσ column) = z := by
  obtain ⟨f, cart, he, hf, hA, _⟩ := exists_generic_family V t r c hc j a ha u v hv
    (algebraMap B (GenericField c)) hφ π hπ
  have hx := marked_generator t ht reg V hV u b hb
  dsimp only [coherentRow, overCoefficients, grad, firstColumn] at fm hd hx
  exact generator_of_projection (sZ) (π ≫ pullback.fst (sL) (line)) (overTime t V u)
    (projection t V u) f cart hf hA _ (spatial_over c (p) (q) (hq) (fromGeneric c)) he fm hd hx

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.exists_generic_generator

end

section

/-!
## A logarithmic comparison on the generic fiber

Any field component of the pencil computes a linear functional on the
same time cohomology group. Move its residue calculation to a fixed
refinement of the spatial charts. If the first column generates, one
logarithmic test determines its trace up to the field degree.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceBoundaryTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open HodgeComputer.CechDeRham.IntegralTrace.LaurentRational
open CycleQ2IncidenceTraceExtension CycleQ2CurveGenericSections
open CycleQ2IncidenceBoundaryColumn CycleQ2DoublePoleCech
open CycleQ2IncidenceBoundaryProjection CycleQ2IncidenceBoundaryGenericFiber
open CycleQ2ProjectiveLineStructure (structureMap)
open CycleQ2LaurentProjectiveLine (openZero openInfinity)
open scoped LaurentPolynomial KaehlerDifferential

variable {k : Type} [Field k] [CharZero k] {C N Y : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of k)) (p : N ⟶ C) [IsSeparated p]
  {t : Y ⟶ Spec (CommRingCat.of k)} (q : N ⟶ Y) (hq : q ≫ t = p ≫ c)
  (V : FinAffineCover Y) (R : ResidueSections t V)

local notation "L" => GenericField c
local notation "sL" => fromGeneric c ≫ c
local notation "sZ" => pullback.snd p (fromGeneric c) ≫ fromGeneric c ≫ c
local notation "P" => structureMap k

variable (f : pullback p (fromGeneric c) ⟶ pullback (fromGeneric c ≫ c) (structureMap k))
  [IsFinite f] (hf : f ≫ pullback.fst (fromGeneric c ≫ c) (structureMap k) =
    pullback.snd p (fromGeneric c))

local notation "Z₀" => U₀ (sL) f
local notation "Zinf" => Uinf (sL) f
local notation "F" => Sec (sZ) (Z₀ ⊓ Zinf)

open CycleQ2MarkedTimeCohomology (timeComplex forgetTime)
open CycleQ2IncidenceTimeTrace

local notation "pr" => f ≫ pullback.fst (sL) (P)
local notation "X" => pullback p (fromGeneric c)
local notation "hsp" => spatial_over c p q hq (fromGeneric c)
local notation "hf'" => generic_over c p f hf

variable (W : FinAffineCover (pullback p (fromGeneric c))) (σ : Fin W.m → Fin V.m)
    (hσ : ∀ i, W.open_ i ≤ (pullback.fst p (fromGeneric c) ≫ q) ⁻¹ᵁ V.open_ (σ i))

local notation "edge" => AddEquiv.symm (forgetTime (sZ) (pr) W.open_ 2) (edgeClass (hsp) W V σ hσ R)

omit [CharZero k] in
private theorem residue_ext {U : Scheme.{0}} {A B : U.Opens}
    {s : U ⟶ Spec (CommRingCat.of k)} {E : Type} [AddCommGroup E] [Module k E]
    (T T' : TwoOpenResidue s A B 2 E) (h : ∀ θ, T.residue θ = T'.residue θ) : T = T' := by
  have he : T.residue = T'.residue := LinearMap.ext h
  cases T
  cases T'
  congr 1

/-- Moving a component calculation to a given spatial cover retains
the actual class of the edge and gives the value of a time-linear map. -/
theorem component_evaluation {ξ : deRhamModule k L 1}
    (hξ : ξ ∈ componentValues c p q hq V R f hf) :
    letI := genericSeparated c p
    letI := overlapAlgebra (sL) (fromGeneric_base c) f (hf')
    letI := overlap_tower (sL) (fromGeneric_base c) f (hf')
    letI := overlap_integral (sL) (fromGeneric_base c) f (hf')
    ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra (RatFunc L) M)
      (_ : IsScalarTower k (RatFunc L) M) (_ : FiniteDimensional (RatFunc L) M)
      (_ : Algebra F M) (_ : IsScalarTower k F M)
      (hM : ∀ z : L[T;T⁻¹], algebraMap F M (algebraMap L[T;T⁻¹] F z) =
        algebraMap (RatFunc L) M (laurentMap L L z))
      (e : Module.Basis (Fin 1) L Ω[L⁄k]),
      ξ = pencilTimeTrace (sL) (fromGeneric_base c) f (hf') L M e hM W (edge) := by
  let : (X).IsSeparated := genericSeparated c p
  let := overlapAlgebra (sL) (fromGeneric_base c) f (hf')
  let := overlap_tower (sL) (fromGeneric_base c) f (hf')
  let := overlap_integral (sL) (fromGeneric_base c) f (hf')
  obtain ⟨M, _, _, _, _, _, _, _, hM, e, T, hT, A, ρ, hρ, rfl⟩ := hξ
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hM, e, ?_⟩
  let T' := pencilResidue (sL) (fromGeneric_base c) f (hf') L M e hM
  have ht : T = T' := residue_ext T T' hT
  have he := edgeTrace_independent (hsp) A V ρ hρ R (affine_zero (sL) f) (affine_infty (sL) f)
    T W σ hσ
  refine he.trans ?_
  rw [ht]
  simp only [pencilTimeTrace, timeTrace, LinearMap.coe_mk, AddHom.coe_mk,
    AddEquiv.apply_symm_apply, T']

omit [CharZero k] in
theorem basis_one_ne_zero (e : Module.Basis (Fin 1) L Ω[L⁄k]) :
      (⟨ExteriorAlgebra.ι L (e 0), by simp⟩ : deRhamModule k L 1) ≠ 0 := by
  let E := (exteriorPower.oneEquiv L Ω[L⁄k]).symm
  have eq : (⟨ExteriorAlgebra.ι L (e 0), by simp⟩ : deRhamModule k L 1) = E (e 0) := by
    apply Subtype.ext
    change ExteriorAlgebra.ι L (e 0) = ExteriorAlgebra.ιMulti L 1 (fun _ => e 0)
    simp [ExteriorAlgebra.ιMulti_apply]
  rw [eq]
  exact (map_ne_zero_iff E E.injective).mpr (e.ne_zero 0)

/-- The field degree gives the exact normalization on each component.
The two equations use the same scalar in the function field. -/
theorem component_log
    (hgen : ∀ z : (timeComplex (sZ) (pr) W.open_ 2).H 1, ∃ d : L, d • (edge) = z)
    {ξ : deRhamModule k L 1} (hξ : ξ ∈ componentValues c p q hq V R f hf) :
    letI := genericSeparated c p
    ξ ≠ 0 ∧ ∃ (e : Module.Basis (Fin 1) L Ω[L⁄k]) (n : ℕ) (d : L), n ≠ 0 ∧ d ≠ 0 ∧
      d • (edge) = logClass (sL) (fromGeneric_base c) f (hf') e W ∧
      d • ξ = n • (⟨ExteriorAlgebra.ι L (e 0), by simp⟩ : deRhamModule k L 1) := by
  let : (X).IsSeparated := genericSeparated c p
  let := overlapAlgebra (sL) (fromGeneric_base c) f (hf')
  let := overlap_tower (sL) (fromGeneric_base c) f (hf')
  let := overlap_integral (sL) (fromGeneric_base c) f (hf')
  obtain ⟨M, _, _, _, _, _, _, _, hM, e, hE⟩ :=
    component_evaluation c p q hq V R f hf W σ hσ hξ
  obtain ⟨d, hd⟩ := hgen (logClass (sL) (fromGeneric_base c) f (hf') e W)
  let n := Module.finrank (RatFunc L) M
  let η : deRhamModule k L 1 := ⟨ExteriorAlgebra.ι L (e 0), by simp⟩
  have he : d • ξ = n • η := by
    rw [hE, ← map_smul, hd]
    exact pencil_logClass (sL) (fromGeneric_base c) f (hf') L M e hM W
  have hn : n ≠ 0 := Module.finrank_pos.ne'
  have hη : η ≠ 0 := basis_one_ne_zero c e
  have hne : d • ξ ≠ 0 := by
    rw [he, ← Nat.cast_smul_eq_nsmul L]
    exact smul_ne_zero (Nat.cast_ne_zero.mpr hn : (n : L) ≠ 0) hη
  exact ⟨right_ne_zero_of_smul hne, e, n, d, hn, left_ne_zero_of_smul hne, hd, he⟩

omit [CharZero k] in
theorem compare_multiples {A Z : Type} [Field A] [AddCommGroup Z]
    [Module A Z] [Module k Z] [SMulCommClass A k Z]
    {s : A} {a b : k} {x y v : Z} (hs : s ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : s • x = a • v) (hy : s • y = b • v) :
    ∃ r : k, r ≠ 0 ∧ y = r • x := by
  refine ⟨b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), ?_⟩
  have e : s • y = s • ((b * a⁻¹) • x) := by
    rw [hy, smul_comm s, hx, mul_smul, inv_smul_smul₀ ha]
  exact (inv_smul_smul₀ hs y).symm.trans
    ((congrArg (fun z => s⁻¹ • z) e).trans (inv_smul_smul₀ hs _))

/-- For a prescribed basis one may use the same field component and
perform the Laurent calculation in this basis. This is useful when the
chosen basis vector comes from a regular differential on the test open. -/
theorem log_in_basis
    (hgen : ∀ z : (timeComplex (sZ) (pr) W.open_ 2).H 1, ∃ d : L, d • (edge) = z)
    (hne : (componentValues c p q hq V R f hf).Nonempty)
    (e : Module.Basis (Fin 1) L Ω[L⁄k]) :
    letI := genericSeparated c p
    ∃ ξ ∈ componentValues c p q hq V R f hf, ∃ (n : ℕ) (d : L), n ≠ 0 ∧ d ≠ 0 ∧
      d • (edge) = logClass (sL) (fromGeneric_base c) f (hf') e W ∧
      d • ξ = (n : k) • (⟨ExteriorAlgebra.ι L (e 0), by simp⟩ : deRhamModule k L 1) := by
  let : (X).IsSeparated := genericSeparated c p
  let := overlapAlgebra (sL) (fromGeneric_base c) f (hf')
  let := overlap_tower (sL) (fromGeneric_base c) f (hf')
  let := overlap_integral (sL) (fromGeneric_base c) f (hf')
  obtain ⟨_, M, _, _, _, _, _, _, _, hM, _⟩ := hne
  let T := pencilResidue (sL) (fromGeneric_base c) f (hf') L M e hM
  let A := pencilTimeTrace (sL) (fromGeneric_base c) f (hf') L M e hM W
  let ξ := A (edge)
  have hξ : ξ ∈ componentValues c p q hq V R f hf := by
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hM, e, T, fun _ => rfl, W, σ, hσ, ?_⟩
    simp only [ξ, A, pencilTimeTrace, timeTrace, LinearMap.coe_mk, AddHom.coe_mk,
      AddEquiv.apply_symm_apply, T]
  obtain ⟨d, hd⟩ := hgen (logClass (sL) (fromGeneric_base c) f (hf') e W)
  let n := Module.finrank (RatFunc L) M
  have hx : d • ξ = (n : k) •
      (⟨ExteriorAlgebra.ι L (e 0), by simp⟩ : deRhamModule k L 1) := by
    rw [Nat.cast_smul_eq_nsmul, show ξ = A (edge) from rfl, ← map_smul, hd]
    exact pencil_logClass (sL) (fromGeneric_base c) f (hf') L M e hM W
  have hn : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  refine ⟨ξ, hξ, n, d, Module.finrank_pos.ne', ?_, hd, hx⟩
  apply left_ne_zero_of_smul (b := ξ)
  rw [hx]
  exact smul_ne_zero hn (basis_one_ne_zero c e)

theorem comparison_in_basis
    (hgen : ∀ z : (timeComplex (sZ) (pr) W.open_ 2).H 1, ∃ d : L, d • (edge) = z)
    (hne : (componentValues c p q hq V R f hf).Nonempty)
    (e : Module.Basis (Fin 1) L Ω[L⁄k]) (η : deRhamModule k L 1)
    (h : letI := genericSeparated c p
         ∀ d : L, d • (edge) = logClass (sL) (fromGeneric_base c) f (hf') e W →
          ∃ b : k, b ≠ 0 ∧ d • η = b •
            (⟨ExteriorAlgebra.ι L (e 0), by simp⟩ : deRhamModule k L 1)) :
    ∃ ξ ∈ componentValues c p q hq V R f hf, ∃ a : k, a ≠ 0 ∧ η = a • ξ := by
  let : (X).IsSeparated := genericSeparated c p
  obtain ⟨ξ, hξ, n, d, hn, hd, hg, hx⟩ := log_in_basis c p q hq V R f hf W σ hσ hgen hne e
  obtain ⟨b, hb, hy⟩ := h d hg
  exact ⟨ξ, hξ, compare_multiples (Z := deRhamModule k L 1) (x := ξ) (y := η)
    hd (Nat.cast_ne_zero.mpr hn) hb hx hy⟩

/-- A single logarithmic evaluation suffices for comparison. Importantly,
the factor in the conclusion belongs to the ground field. -/
theorem component_compare
    (hgen : ∀ z : (timeComplex (sZ) (pr) W.open_ 2).H 1, ∃ d : L, d • (edge) = z)
    {ξ : deRhamModule k L 1} (hξ : ξ ∈ componentValues c p q hq V R f hf)
    (η : deRhamModule k L 1)
    (h : letI := genericSeparated c p
         ∀ (e : Module.Basis (Fin 1) L Ω[L⁄k]) (d : L), d ≠ 0 →
          d • (edge) = logClass (sL) (fromGeneric_base c) f (hf') e W →
          ∃ b : k, b ≠ 0 ∧ d • η = b •
            (⟨ExteriorAlgebra.ι L (e 0), by simp⟩ : deRhamModule k L 1)) :
    η ≠ 0 ∧ ∃ a : k, a ≠ 0 ∧ η = a • ξ := by
  let : (X).IsSeparated := genericSeparated c p
  obtain ⟨hξ', e, n, d, hn, hd, hg, he⟩ := component_log c p q hq V R f hf W σ hσ hgen hξ
  obtain ⟨b, hb, hy⟩ := h e d hd hg
  rw [← Nat.cast_smul_eq_nsmul k] at he
  obtain ⟨a, ha, heq⟩ :=
    compare_multiples (Z := deRhamModule k L 1) (x := ξ) (y := η) hd
      (Nat.cast_ne_zero.mpr hn) hb he hy
  exact ⟨heq.symm ▸ smul_ne_zero ha hξ', a, ha, heq⟩

end CycleQ2IncidenceBoundaryTrace
end

#print axioms CycleQ2IncidenceBoundaryTrace.component_log
#print axioms CycleQ2IncidenceBoundaryTrace.component_compare
#print axioms CycleQ2IncidenceBoundaryTrace.comparison_in_basis

end
