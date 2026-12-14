import Proposal.IncidenceTraceExtensionMarked
import Proposal.IncidenceLocalCurve
import Proposal.GeometricMarkedTimeCohomology
import Mathlib.AlgebraicGeometry.QuasiAffine
import Proposal.IncidenceCupGlobal
import Proposal.IncidenceCurveIntegration
import Proposal.IncidenceFinitePencil
import Mathlib.LinearAlgebra.Basis.SMul

section

/-!
# The marked time stalk and the function field of the completed curve

The map of the generic point on the common test open induces the same
section map as the marked chart fraction field. Localizing this chart
at the marked point gives the fraction map of the actual time stalk.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceMarkedFraction

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2CurveGenericSections CycleQ2CurveOpenGermComparison
open CycleQ2IncidenceTraceExtension (markedAlgebra marked_fractionRing)
open CycleQ2IncidenceBoundaryGenericFiber (fromGeneric)

attribute [local instance] topNonempty

private theorem spec_stalk_app {X : Scheme.{0}} (x : X) (U : X.Opens)
    (hx : x ∈ U) (h : ⊤ ≤ X.fromSpecStalk x ⁻¹ᵁ U) :
    (X.fromSpecStalk x).appLE U ⊤ h =
      X.presheaf.germ U x hx ≫ (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv := by
  rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hx, Category.assoc, Category.assoc,
    ← Functor.map_comp]
  have he : (homOfLE (le_top : X.fromSpecStalk x ⁻¹ᵁ U ≤ ⊤)).op ≫ (homOfLE h).op =
      𝟙 _ := Subsingleton.elim _ _
  rw [he, CategoryTheory.Functor.map_id, Category.comp_id]

section Generic

variable {k : Type} [Field k] {C D : Scheme.{0}} [IsIntegral C] [Nonempty D]
  (c : C ⟶ Spec (CommRingCat.of k)) (j : D ⟶ C) [IsOpenImmersion j]
  (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)

local notation "F" => GenericField c
private def genericTopMap : Γ(D, ⊤) ⟶ CommRingCat.of F :=
  CommRingCat.ofHom (toTargetField c j ⊤).toRingHom

include hv in
private theorem generic_sections :
    (j.appIso ⊤).hom ≫ v.appTop =
      C.germToFunctionField (j ''ᵁ (⊤ : D.Opens)) ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).inv := by
  have h (f : Spec (CommRingCat.of F) ⟶ C) (hf : f = fromGeneric c)
      (hW : ⊤ ≤ f ⁻¹ᵁ (j ''ᵁ (⊤ : D.Opens))) :
      f.appLE (j ''ᵁ (⊤ : D.Opens)) ⊤ hW =
        C.germToFunctionField (j ''ᵁ (⊤ : D.Opens)) ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).inv := by
    subst f
    exact spec_stalk_app (genericPoint C) _ (generic_mem _) hW
  erw [Scheme.Hom.appIso_hom', Scheme.Hom.appTop, v.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact h _ hv _

include hv in
private theorem generic_spec :
    Spec.map (genericTopMap c j) = v ≫ D.toSpecΓ := by
  have he : genericTopMap c j =
      v.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom := by
    apply (cancel_epi (j.appIso ⊤).hom).mp
    rw [← Category.assoc, generic_sections c j v hv]
    ext a
    let b := C.germToFunctionField (j ''ᵁ (⊤ : D.Opens)) a
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso (CommRingCat.of F)).inv_hom_id b).symm
    have ea : (imageSections c j ⊤).symm ((j.appIso ⊤).hom a) = a := by
      exact (congrArg (imageSections c j ⊤).symm (imageSections_apply c j ⊤ a).symm).trans
        ((imageSections c j ⊤).symm_apply_apply a)
    exact congrArg (toField c (j ''ᵁ (⊤ : D.Opens))) ea
  rw [he, Spec.map_comp, SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality]

include hv in
theorem generic_affine (A : CommRingCat.{0}) (m : D ⟶ Spec A) :
    Spec.map (CommRingCat.ofHom ((toTargetField c j ⊤).toRingHom.comp
      ((Scheme.ΓSpecIso A).inv ≫ m.appTop).hom)) = v ≫ m := by
  change Spec.map (((Scheme.ΓSpecIso A).inv ≫ m.appTop) ≫
    genericTopMap c j) = _
  rw [Spec.map_comp, generic_spec c j v hv, Spec.map_comp, Category.assoc,
    ← Category.assoc D.toSpecΓ, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

end Generic

/-- Localizing an integral affine chart at a point keeps its fraction field
and realizes the same morphism into the ambient scheme. -/
private theorem stalk_fraction {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) [IsIntegral U.toScheme] (x : X) (hx : x ∈ U)
    (L : Type) [Field L] [Algebra Γ(X, U) L] [IsFractionRing Γ(X, U) L] :
    IsDomain (X.presheaf.stalk x) ∧
    ∃ φ : X.presheaf.stalk x →+* L, (letI := φ.toAlgebra; IsFractionRing (X.presheaf.stalk x) L) ∧
      Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) L)) ≫ hU.fromSpec := by
  let P := hU.primeIdealOf ⟨x, hx⟩
  let M := P.asIdeal.primeCompl
  let B := X.presheaf.stalk x
  let : Algebra Γ(X, U) B := (X.presheaf.germ U x hx).hom.toAlgebra
  let : IsLocalization M B := hU.isLocalization_stalk ⟨x, hx⟩
  let : IsDomain Γ(X, U) := (affine_isIntegral_iff _).mp (IsIntegral.of_isIso hU.isoSpec.hom)
  have hM : M ≤ nonZeroDivisors Γ(X, U) := by
    intro a ha
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun h ↦ ha (h.symm ▸ P.asIdeal.zero_mem)
  have hunits (y : M) : IsUnit (algebraMap Γ(X, U) L y) :=
    IsLocalization.map_units L (⟨y, hM y.prop⟩ : nonZeroDivisors Γ(X, U))
  let φ : B →+* L := IsLocalization.lift hunits
  let : Algebra B L := φ.toAlgebra
  let : IsScalarTower Γ(X, U) B L :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (IsLocalization.lift_eq hunits a).symm
  refine ⟨IsLocalization.isDomain_of_le_nonZeroDivisors B hM, φ,
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M B L, ?_⟩
  have he : X.presheaf.germ U x hx ≫ CommRingCat.ofHom φ =
      CommRingCat.ofHom (algebraMap Γ(X, U) L) := by
    ext a
    exact IsLocalization.lift_eq hunits a
  erw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk,
    ← Spec.map_comp_assoc, he]

open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing toRaw)
open CycleQ2LiteralIncidenceRelativeSpread (Time)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion)
open CycleQ2LiteralIncidenceGenericModel (inclusion projection)
open CycleQ2LiteralIncidenceGenericSmoothCurve (testMap)
open CycleQ2MarkedParameterSpread (marked)
open CycleQ2MarkedGenericSurvives (SeedCompatible)

local notation "K" => FractionRing MonicRing

/-- The generic point of the common test scheme induces a fraction-ring
map on the stalk of the actual time scheme at the marked point. -/
theorem exists_of_seed (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
    {C D : Scheme.{0}} [IsIntegral C] (c : C ⟶ Spec (CommRingCat.of K))
    (r : C ⟶ Completion V) (j : D ⟶ C) [IsOpenImmersion j] (a : D ⟶ Time toRaw V)
    (seed : SeedCompatible t V hV c r j a)
    (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c) :
    IsDomain ((Time toRaw V).presheaf.stalk (marked V hV)) ∧
      ∃ φ : (Time toRaw V).presheaf.stalk (marked V hV) →+* GenericField c,
        (letI := φ.toAlgebra
         IsFractionRing ((Time toRaw V).presheaf.stalk (marked V hV)) (GenericField c)) ∧
        Spec.map (CommRingCat.ofHom φ) ≫ (Time toRaw V).fromSpecStalk (marked V hV) = v ≫ a := by
  obtain ⟨_, U, hU, hx, hI, hI', _, rK, w, hw, _, hwa, hwr, hrc, _⟩ := seed
  let : Nonempty D := ⟨v default⟩
  have hbase : w ≫ ((testMap V) ⁻¹ᵁ U).ι ≫ inclusion V ≫ projection V = j ≫ c := by
    rw [← Category.assoc _ (inclusion V), ← Category.assoc, hwr, Category.assoc, hrc]
  let : Algebra Γ(Time toRaw V, U) (GenericField c) := markedAlgebra V hU c j w
  let : IsFractionRing Γ(Time toRaw V, U) (GenericField c) :=
    (marked_fractionRing V hU c j w hbase).1
  obtain ⟨hd, φ, hφ, he⟩ := stalk_fraction hU (marked V hV) hx (GenericField c)
  refine ⟨hd, φ, hφ, he.trans ?_⟩
  let m := w ≫ ((testMap V) ∣_ U) ≫ hU.isoSpec.hom
  have hm : Spec.map (CommRingCat.ofHom (algebraMap Γ(Time toRaw V, U) (GenericField c))) =
      v ≫ m := generic_affine c j v hv Γ(Time toRaw V, U) m
  rw [hm, Category.assoc]
  dsimp only [m]
  rw [Category.assoc, Category.assoc, hU.isoSpec_hom_fromSpec, morphismRestrict_ι, hwa]

open CycleQ2FirstOrderNeighborhood (dualNumber_prime_ideal firstOrderPoint_eq_closedPoint)
open CycleQ2IncidenceFirstOrder (firstOrderClosedPoint)
open CycleQ2LiteralIncidenceNormalizedSlice (seedPoint seedPoint_toRaw)
open CycleQ2LiteralIncidenceRelativeCylinder (relativeTangent tangent_seed)
open CycleQ2MarkedParameterSpread (tangent)

/-- The actual marked tangent factors through the same local ring used
for the generic time comparison. -/
theorem exists_dual (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) :
    ∃ φ : (Time toRaw V).presheaf.stalk (marked V hV) →+* DualNumber ℂ,
      Spec.map (CommRingCat.ofHom φ) ≫ (Time toRaw V).fromSpecStalk (marked V hV) =
        tangent V hV := by
  let : IsLocalRing (DualNumber ℂ) := by
    apply IsLocalRing.of_unique_max_ideal
    obtain ⟨I, hI⟩ := Ideal.exists_maximal (α := DualNumber ℂ)
    refine ⟨I, hI, fun J hJ ↦ ?_⟩
    exact (dualNumber_prime_ideal ⟨J, hJ.isPrime⟩).trans
      (dualNumber_prime_ideal ⟨I, hI.isPrime⟩).symm
  have hx : tangent V hV (IsLocalRing.closedPoint (DualNumber ℂ)) = marked V hV := by
    refine (congrArg (tangent V hV) (firstOrderPoint_eq_closedPoint _)).trans ?_
    change (firstOrderClosedPoint ≫ relativeTangent toRaw V seedPoint seedPoint_toRaw hV)
      (default : Spec (CommRingCat.of ℂ)) = _
    rw [tangent_seed]
  rw [← hx]
  exact ⟨(Scheme.stalkClosedPointTo (tangent V hV)).hom,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk (tangent V hV)⟩

end CycleQ2IncidenceMarkedFraction
end

#print axioms CycleQ2IncidenceMarkedFraction.exists_of_seed
#print axioms CycleQ2IncidenceMarkedFraction.exists_dual

end

section

/-!
## Affine coordinates on the actual test curve

The common test is an open subscheme of the affine generic time chart.
Its global functions therefore embed it as an open of their spectrum.
The generic map is the fraction map of this ring, including on every
nonempty test open used by the coherent Čech row.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTestAffine

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections CycleQ2CurveOpenGermComparison
open CycleQ2IncidenceTraceExtension CycleQ2AffineResidueEvaluation
open CycleQ2IncidenceBoundaryGenericFiber (fromGeneric)
open CycleQ2MarkedTimeCohomology (timeScalar)

attribute [local instance] CycleQ2CurveGenericSections.topNonempty

section Common

variable {k : Type} [Field k] {C D : Scheme.{0}} [IsIntegral C]
    (c : C ⟶ Spec (CommRingCat.of k)) (j : D ⟶ C) [IsOpenImmersion j]
    {B : Type} [CommRing B] (m : D ⟶ Spec (CommRingCat.of B))

/-- The canonical affine hull respects the given coefficient structure. -/
theorem hull_over {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) :
    X.toSpecΓ ≫ specBase k (Sec p ⊤) = p := by
  have he : p.appLE ⊤ ⊤ (le_preimage_top p ⊤) = p.appTop := p.appLE_eq_app
  change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    p.appLE ⊤ ⊤ (le_preimage_top p ⊤)) = p
  rw [he, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

variable [Nonempty D]

private theorem value_restrict (W : D.Opens) [Nonempty W] (x : Sec (j ≫ c) ⊤) :
    toTargetField c j W (secRes (j ≫ c) (le_top : W ≤ ⊤) x) = toTargetField c j ⊤ x := by
  let h := (Scheme.Hom.preimage_image_eq j (⊤ : D.Opens)).ge
  obtain ⟨a, rfl⟩ := (imageSections c j ⊤).surjective x
  have he : secRes (j ≫ c) (le_top : W ≤ ⊤) (imageSections c j ⊤ a) =
      secPullback (f := j) (sY := c) rfl ((le_top : W ≤ ⊤).trans h) a :=
    ConcreteCategory.congr_hom (Scheme.Hom.appLE_map j h (homOfLE (le_top : W ≤ ⊤)).op) a
  rw [he]
  exact (DFunLike.congr_fun (toTargetField_pullback c j ((le_top : W ≤ ⊤).trans h)) a).trans
    (DFunLike.congr_fun (toTargetField_pullback c j h) a).symm

variable [Algebra k B] [IsDomain B] [IsOpenImmersion m]
    (hm : m ≫ specBase k B = j ≫ c)

theorem timeScalar_generic (W : D.Opens) [Nonempty W] (b : B) :
    toTargetField c j W (timeScalar (j ≫ c) m W b) = throughOpen c j m hm b := by
  have hr : secRes (j ≫ c) (le_top : W ≤ ⊤) (timeScalar (j ≫ c) m ⊤ b) =
      timeScalar (j ≫ c) m W b := (secRes m (le_top : W ≤ ⊤)).commutes b
  rw [← hr, value_restrict, throughOpen_apply]
  exact congrArg (toTargetField c j ⊤)
    (ConcreteCategory.congr_hom m.appLE_eq_app ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b))

theorem generic_map (v : Spec (CommRingCat.of (GenericField c)) ⟶ D)
    (hv : v ≫ j = fromGeneric c) :
    v ≫ m = Spec.map (CommRingCat.ofHom (throughOpen c j m hm).toRingHom) := by
  refine (CycleQ2IncidenceMarkedFraction.generic_affine c j v hv (CommRingCat.of B) m).symm.trans ?_
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun b => (throughOpen_apply c j m hm b).symm

end Common

/-- Pullback along the test open adds no further restriction at the generic point. -/
theorem generic_square {D X Y : Scheme.{0}} (m : D ⟶ X) [Mono m] {v : Y ⟶ D}
    {g : Y ⟶ X} (h : v ≫ m = g) : IsPullback v (𝟙 Y) m g :=
  IsPullback.of_vert_isIso_mono ⟨h.trans (Category.id_comp _).symm⟩

open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeSpread (Time)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion)
open CycleQ2LiteralIncidenceGenericSmoothCurve (testMap)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField)
open CycleQ2MarkedGenericSurvives (SeedCompatible)

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  {C D : Scheme.{0}} (c : C ⟶ Spec (CommRingCat.of genericField)) [IsProper c]
  (r : C ⟶ Completion V) (j : D ⟶ C) [IsOpenImmersion j] (a : D ⟶ Time toRaw V)
  (seed : SeedCompatible t V hV c r j a)

include seed

/-- The entire test is quasi-affine, with no need to shrink the marked data. -/
theorem test_quasiAffine : D.IsQuasiAffine := by
  obtain ⟨_, U, hU, _, _, _, _, _, w, hw, _⟩ := seed
  have : NoetherianSpace C := CycleQ2LiteralIncidenceGenericModel.noetherian_of_proper c
  have : NoetherianSpace D := j.isOpenEmbedding.isInducing.noetherianSpace
  have : IsAffine ((testMap V) ⁻¹ᵁ U).toScheme :=
    CycleQ2IncidenceBoundaryPoint.test_affine V hU
  exact Scheme.IsQuasiAffine.of_isImmersion w

theorem test_basis : Opens.IsBasis
    { D.basicOpen f | (f : Γ(D, ⊤)) (_ : IsAffineOpen (D.basicOpen f)) } := by
  let := test_quasiAffine t V hV c r j a seed
  exact Scheme.IsQuasiAffine.isBasis_basicOpen D

variable [IsIntegral C]

/-- The coefficient ring of the full test embeds into the actual completed curve field,
with the correct action on every nonempty affine in the test cover. -/
theorem exists_model (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra genericField B)
      (m : D ⟶ Spec (CommRingCat.of B)) (_ : IsOpenImmersion m),
      m ≫ specBase genericField B = j ≫ c ∧
      ∃ _ : Algebra B (GenericField c), IsScalarTower genericField B (GenericField c) ∧
        IsFractionRing B (GenericField c) ∧
        v ≫ m = Spec.map (CommRingCat.ofHom (algebraMap B (GenericField c))) ∧
        ∀ (W : D.Opens) [Nonempty W], ∀ b : B,
          toTargetField c j W (timeScalar (j ≫ c) m W b) = algebraMap B (GenericField c) b := by
  let : Nonempty D := ⟨v default⟩
  let : IsIntegral D := isIntegral_of_isOpenImmersion j
  let := test_quasiAffine t V hV c r j a seed
  let B := Sec (j ≫ c) ⊤
  have : IsDomain B := inferInstanceAs (IsDomain Γ(D, ⊤))
  let m : D ⟶ Spec (CommRingCat.of B) := D.toSpecΓ
  have : IsOpenImmersion m := inferInstanceAs (IsOpenImmersion D.toSpecΓ)
  have hm : m ≫ specBase genericField B = j ≫ c := hull_over (j ≫ c)
  let b := throughOpen c j m hm
  let : Algebra B (GenericField c) := b.toRingHom.toAlgebra
  exact ⟨B, inferInstance, inferInstance, inferInstance, m, inferInstance, hm, inferInstance,
    IsScalarTower.of_algebraMap_eq (fun z => (b.commutes z).symm), throughOpen_fractionRing c j m hm,
    generic_map c j m hm v hv, fun W _ => timeScalar_generic c j m hm W⟩

end CycleQ2IncidenceTestAffine
end

#print axioms CycleQ2IncidenceTestAffine.test_basis
#print axioms CycleQ2IncidenceTestAffine.exists_model

end

section

/-!
## Pulling the test embedding back to the pencil

The affine model of the time test is an open immersion. At the generic
point it yields the same Cartesian square as the original test open.
Both projections agree with the maps used on the generic graph.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTimeTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField genericPoint)
open CycleQ2GenericSmoothCurveGraph
open CycleQ2IncidenceBoundaryGenericFiber (XL fromGeneric)
open CycleQ2IncidenceBoundaryProjection (spatialMap)
open CycleQ2IncidenceBoundaryDimension (test_image_square)
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2IncidenceAtlasClass (testStructure testEmbedding testEmbedding_fst
  productInclusion_snd_assoc testEmbedding_inclusion_assoc)
open CycleQ2IncidenceCupGlobal (spatial)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2IncidenceTestAffine (generic_square)

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ inclusion V)

local notation "M" => fromTest V t r j a ha
local notation "p" => 𝟙 (Scheme.Hom.image (M)) ≫ Scheme.Hom.imageι (M) ≫ toCurve V t r
local notation "q" => spatialMap V t r c hc j a ha (𝟙 (Scheme.Hom.image (M)))
local notation "E" => testEmbedding V t r c hc j a ha
local notation "d" => pullback.fst (j ≫ c) ambientToField

private theorem testEmbedding_spatial :
    (E) ≫ spatial (j ≫ c) = (M).toImage ≫ (q) := by
  unfold spatial
  rw [← productInclusion_snd_assoc c j, testEmbedding_inclusion_assoc]
  simp only [spatialMap, Category.id_comp, Category.assoc, Scheme.Hom.toImage_imageι_assoc]
  erw [embeddingGeneric_toAmbient_assoc]

variable [IsIntegral C] (v : Spec (CommRingCat.of (GenericField c)) ⟶ D)
  (hv : v ≫ j = fromGeneric c)
  {B : Type} [CommRing B] [Algebra B (GenericField c)]
  (m : D ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion m]
  (hm : v ≫ m = Spec.map (CommRingCat.ofHom (algebraMap B (GenericField c))))

local notation "Y" => XL c (p)
local notation "x₁" => pullback.fst (p) (fromGeneric c)
local notation "x₂" => pullback.snd (p) (fromGeneric c)
local notation "sZ" => (x₂) ≫ fromGeneric c ≫ c
local notation "sL" => fromGeneric c ≫ c
local notation "line" => CycleQ2ProjectiveLineStructure.structureMap genericField

include hv hm in
/-- The generic pencil computes the restriction to the generic field of
the original test surface, compatibly with both projections. -/
theorem exists_generic_test
    (π : (Y) ⟶ pullback (sL) (line))
    (hπ : π ≫ pullback.fst (sL) (line) = (x₂)) :
    ∃ f : (Y) ⟶ TestSurface V t a,
      IsPullback f (π ≫ pullback.fst (sL) (line)) (((E) ≫ (d)) ≫ m)
        (Spec.map (CommRingCat.ofHom (algebraMap B (GenericField c)))) ∧
      f ≫ (E) ≫ spatial (j ≫ c) = (x₁) ≫ (q) ∧
      f ≫ testStructure V t c j a = (sZ) ∧
      f ≫ (E) ≫ (d) = (π ≫ pullback.fst (sL) (line)) ≫ v := by
  have hs : IsPullback (x₂) (x₁) (v ≫ j) (p) := by
    rw [hv]
    exact (IsPullback.of_hasPullback _ _).flip
  have hi : IsPullback (pullback.fst a (curveMap toRaw V t)) (M).toImage j (p) := by
    rw [Category.id_comp]
    exact test_image_square _ _ _ _ (test_square V t r j a ha)
  obtain ⟨f, hf, he⟩ : ∃ f : (Y) ⟶ TestSurface V t a,
      IsPullback (x₂) f v (pullback.fst a (curveMap toRaw V t)) ∧ f ≫ (M).toImage = (x₁) :=
    ⟨_, hs.of_bot' hi, hi.lift_snd _ _ _⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rw [hπ, testEmbedding_fst]
    have h := hf.flip.paste_vert (generic_square m hm)
    rw [Category.comp_id] at h
    exact h
  · rw [testEmbedding_spatial, ← Category.assoc f, he]
  · rw [testStructure, ← Category.assoc f, ← hf.w, Category.assoc (x₂),
      ← Category.assoc v, hv]
  · rw [hπ, testEmbedding_fst, hf.w]

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.exists_generic_test

end

section

/-!
## An ordinary time differential on the test open

Since the generic field of the curve is the fraction field of the global
test functions, their differentials span the generic cotangent line. Choose
a global function whose differential is a basis and compare its two generic
evaluations, on the fiber and on every nonempty test chart.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTestDifferential

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CurveGenericSections CycleQ2CurveOpenGermComparison
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2IncidenceBoundaryProjection (baseEquiv)
open CycleQ2IncidenceBoundaryGenericFiber (fromGeneric)
open CycleQ2MarkedTimeCohomology (timeScalar)
open scoped KaehlerDifferential

section Algebra

variable {k : Type} [Field k]

private theorem basis_of_fraction (B : Type) [CommRing B] {L : Type} [Field L]
    [Algebra k L] [Algebra B L] [IsFractionRing B L]
    (hr : Module.finrank L Ω[L⁄k] = 1) :
    ∃ (b : B) (e : Module.Basis (Fin 1) L Ω[L⁄k]),
      e 0 = KaehlerDifferential.D k L (algebraMap B L b) := by
  let e := Module.basisUnique (Fin 1) hr
  have hex : ∃ b : B, KaehlerDifferential.D k L (algebraMap B L b) ≠ 0 := by
    by_contra! hz
    have hd (x : L) : KaehlerDifferential.D k L x = 0 := by
      obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors B) x
      have hh := congrArg (KaehlerDifferential.D k L) h
      simp only [Derivation.leibniz, hz, smul_zero, zero_add] at hh
      exact (smul_eq_zero.mp hh).resolve_left (IsLocalization.map_units L b).ne_zero
    have h : Submodule.span L (Set.range (KaehlerDifferential.D k L)) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact hd x
    rw [KaehlerDifferential.span_range_derivation] at h
    exact e.ne_zero 0 (h Submodule.mem_top)
  obtain ⟨b, hb⟩ := hex
  let z := KaehlerDifferential.D k L (algebraMap B L b)
  let a := e.repr z 0
  have ha : a • e 0 = z := by simpa [a] using e.sum_repr z
  have hn : a ≠ 0 := by
    intro h
    rw [h, zero_smul] at ha
    exact hb ha.symm
  refine ⟨b, e.unitsSMul (fun _ => Units.mk0 a hn), ?_⟩
  rw [Module.Basis.unitsSMul_apply]
  exact ha

private def differential (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A] (a : A) :
    deRhamModule k A 1 :=
  ⟨ExteriorAlgebra.ι A (KaehlerDifferential.D k A a), by simp⟩

private theorem map_differential {A R : Type} [CommRing A] [CommRing R] [Algebra k A]
    [Algebra k R] (f : A →ₐ[k] R) (a : A) :
    deRhamMap f 1 (differential k a) = differential k (f a) := by
  apply Subtype.ext
  simp [differential, deRhamAlgMap_ι, kaehlerMap_D]

end Algebra

section Test

variable {k : Type} [Field k] {C D : Scheme.{0}} [IsIntegral C]
    (c : C ⟶ Spec (CommRingCat.of k)) (j : D ⟶ C)
    {B : Type} [CommRing B] (m : D ⟶ Spec (CommRingCat.of B))
    [Algebra B (GenericField c)] (v : Spec (CommRingCat.of (GenericField c)) ⟶ D)
    (hmv : v ≫ m = Spec.map (CommRingCat.ofHom (algebraMap B (GenericField c))))

include hmv in
private theorem pull_scalar (sL : Spec (CommRingCat.of (GenericField c)) ⟶ Spec (CommRingCat.of k))
    (hL : sL = specBase k (GenericField c)) (hv' : v ≫ j ≫ c = sL) (b : B) :
    secPullback hv' (le_preimage_top v ⊤) (timeScalar (j ≫ c) m ⊤ b) =
      baseEquiv sL hL (algebraMap B (GenericField c) b) := by
  subst sL
  refine ((secPullback hmv (le_preimage_top v ⊤)).commutes b).trans ?_
  change ((Spec.map (CommRingCat.ofHom (algebraMap B (GenericField c)))).appLE ⊤ ⊤ le_top).hom
    ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom b) =
      (Scheme.ΓSpecIso (CommRingCat.of (GenericField c))).inv.hom (algebraMap B (GenericField c) b)
  erw [Scheme.Hom.appLE_eq_app]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap B (GenericField c)))).symm b

variable [IsOpenImmersion j] [CharZero k] [SmoothOfRelativeDimension 1 c]
    [IsFractionRing B (GenericField c)]

include hmv in
/-- One differential and one basis for both ways of evaluating the time coordinate. -/
theorem exists_time_coordinate
    (hscalar : ∀ (W : D.Opens) [Nonempty W], ∀ b : B,
      toTargetField c j W (timeScalar (j ≫ c) m W b) = algebraMap B (GenericField c) b)
    (sL : Spec (CommRingCat.of (GenericField c)) ⟶ Spec (CommRingCat.of k))
    (hL : sL = specBase k (GenericField c)) (hv' : v ≫ j ≫ c = sL) :
    ∃ (ω : deRhamSec (j ≫ c) ⊤ 1) (e : Module.Basis (Fin 1) (GenericField c) Ω[GenericField c⁄k]),
      (∃ τ : GenericField c, e 0 = KaehlerDifferential.D k (GenericField c) τ) ∧
      deRhamMap (secPullback hv' (le_preimage_top v ⊤)) 1 ω =
        deRhamMap (baseEquiv sL hL).toAlgHom 1
          (⟨ExteriorAlgebra.ι (GenericField c) (e 0), by simp⟩ : deRhamModule k (GenericField c) 1) ∧
      ∀ (W : D.Opens) [Nonempty W],
        deRhamMap (toTargetField c j W) 1 (deRhamSecRes (j ≫ c) le_top 1 ω) =
          (⟨ExteriorAlgebra.ι (GenericField c) (e 0), by simp⟩ : deRhamModule k (GenericField c) 1) := by
  obtain ⟨b, e, he⟩ := basis_of_fraction B (CycleQ2CurveNormalGeometry.generic_rank_of_smooth c 1)
  have he' : (⟨ExteriorAlgebra.ι (GenericField c) (e 0), by simp⟩ :
      deRhamModule k (GenericField c) 1) = differential k (algebraMap B (GenericField c) b) :=
    Subtype.ext (congrArg (ExteriorAlgebra.ι (GenericField c)) he)
  refine ⟨differential k (timeScalar (j ≫ c) m ⊤ b), e, ⟨_, he⟩, ?_, ?_⟩
  · rw [he', map_differential, map_differential, pull_scalar c j m v hmv sL hL hv']
    rfl
  · intro W _
    have hr : secRes (j ≫ c) (le_top : W ≤ ⊤) (timeScalar (j ≫ c) m ⊤ b) =
        timeScalar (j ≫ c) m W b := (secRes m (le_top : W ≤ ⊤)).commutes b
    rw [he', deRhamSecRes, map_differential, map_differential, hr, hscalar]

include hmv in
/-- Forget the particular choice of primitive for the basis vector. -/
theorem exists_time
    (hscalar : ∀ (W : D.Opens) [Nonempty W], ∀ b : B,
      toTargetField c j W (timeScalar (j ≫ c) m W b) = algebraMap B (GenericField c) b)
    (sL : Spec (CommRingCat.of (GenericField c)) ⟶ Spec (CommRingCat.of k))
    (hL : sL = specBase k (GenericField c)) (hv' : v ≫ j ≫ c = sL) :
    ∃ (ω : deRhamSec (j ≫ c) ⊤ 1) (e : Module.Basis (Fin 1) (GenericField c) Ω[GenericField c⁄k]),
      deRhamMap (secPullback hv' (le_preimage_top v ⊤)) 1 ω =
        deRhamMap (baseEquiv sL hL).toAlgHom 1
          (⟨ExteriorAlgebra.ι (GenericField c) (e 0), by simp⟩ : deRhamModule k (GenericField c) 1) ∧
      ∀ (W : D.Opens) [Nonempty W],
        deRhamMap (toTargetField c j W) 1 (deRhamSecRes (j ≫ c) le_top 1 ω) =
          (⟨ExteriorAlgebra.ι (GenericField c) (e 0), by simp⟩ : deRhamModule k (GenericField c) 1) := by
  obtain ⟨ω, e, _, hω, he⟩ := exists_time_coordinate c j m v hmv hscalar sL hL hv'
  exact ⟨ω, e, hω, he⟩

end Test

open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeSpread (Time)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField)
open CycleQ2MarkedGenericSurvives (SeedCompatible)

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  {C D : Scheme.{0}} [IsIntegral C] (c : C ⟶ Spec (CommRingCat.of genericField))
  [IsProper c] [SmoothOfRelativeDimension 1 c]
  (r : C ⟶ Completion V) (j : D ⟶ C) [IsOpenImmersion j] (a : D ⟶ Time toRaw V)
  (seed : SeedCompatible t V hV c r j a)

include seed in
/-- The differential is regular on the whole marked test. -/
theorem exists_of_seed (v : Spec (CommRingCat.of (GenericField c)) ⟶ D)
    (hv : v ≫ j = fromGeneric c)
    (sL : Spec (CommRingCat.of (GenericField c)) ⟶ Spec (CommRingCat.of genericField))
    (hL : sL = specBase genericField (GenericField c)) (hv' : v ≫ j ≫ c = sL) :
    ∃ (ω : deRhamSec (j ≫ c) ⊤ 1)
      (e : Module.Basis (Fin 1) (GenericField c) Ω[GenericField c⁄genericField]),
      deRhamMap (secPullback hv' (le_preimage_top v ⊤)) 1 ω =
        deRhamMap (baseEquiv sL hL).toAlgHom 1
          (⟨ExteriorAlgebra.ι (GenericField c) (e 0), by simp⟩ :
            deRhamModule genericField (GenericField c) 1) ∧
      ∀ (W : D.Opens) [Nonempty W],
        deRhamMap (toTargetField c j W) 1 (deRhamSecRes (j ≫ c) le_top 1 ω) =
          (⟨ExteriorAlgebra.ι (GenericField c) (e 0), by simp⟩ :
            deRhamModule genericField (GenericField c) 1) := by
  obtain ⟨B, _, _, _, m, _, _, _, _, _, hmv, hscalar⟩ :=
    CycleQ2IncidenceTestAffine.exists_model t V hV c r j a seed v hv
  exact exists_time c j m v hmv hscalar sL hL hv'

end CycleQ2IncidenceTestDifferential
end

#print axioms CycleQ2IncidenceTestDifferential.exists_time_coordinate
#print axioms CycleQ2IncidenceTestDifferential.exists_time
#print axioms CycleQ2IncidenceTestDifferential.exists_of_seed

end
