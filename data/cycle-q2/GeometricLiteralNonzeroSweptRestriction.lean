import Proposal.GeometricLiteralAbelJacobiTimeFamily
import Proposal.GeometricSmoothImageDimension
import Proposal.GeometricLiteralAbelJacobiTimeProjection
import Proposal.GeometricLiteralAmbientCylinder
import Proposal.GeometricLiteralTimeCurveAffineEmbedding
import Mathlib.AlgebraicGeometry.Noetherian
import Proposal.GeometricLiteralTimeFamilyEmbedding
import Proposal.GeometricLiteralTimeCorrespondenceCompletion
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Proposal.GeometricExteriorPullComposition
import Proposal.GeometricLiteralAbelJacobiQPullbackDerived
import Proposal.GeometricLiteralThreefoldTestClass
import Proposal.GeometricLiteralThreefoldCurvePairing
import Proposal.GeometricLiteralThreefoldOrbitCylinderTest

/-!
# Nonvanishing of the test class on the swept surface

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The proper swept support of the actual moving curve family

The domain of the original second projection is a smooth relative surface
over the complex point. Its proper map to the Noetherian time open makes
the source Noetherian. The image dimension bound makes its closed image
strictly smaller than the fixed smooth threefold.
-/

noncomputable section
namespace CycleQ2LiteralSweptSupport

open Set TopologicalSpace AlgebraicGeometry CategoryTheory Limits
  CycleQ2SweptSupport CycleQ2LiteralIncidenceTimeCurve CycleQ2LiteralAbelJacobiTimeFamily
  CycleQ2IncidenceEtaleParameter CycleQ2LiteralIncidenceCylinderMap
  CycleQ2LiteralAbelJacobiTimeProjection CycleQ2IncidenceSeedFiberCover

private theorem timeCurve_noetherian : IsNoetherian Curve := by
  have := smooth_parameter_curve
  have : Smooth toComplex := SmoothOfRelativeDimension.smooth 1 _
  exact { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian toComplex }

private theorem source_noetherian (V : parameterScheme.Opens) (t : Fin 3 → ℂ)
    (hs : SmoothOfRelativeDimension 2 (projection V t ≫ (timeOpen V).ι ≫ toComplex))
    (hp : IsProper (projection V t)) : IsNoetherian (family V t) := by
  have := timeCurve_noetherian
  have : Smooth (projection V t ≫ (timeOpen V).ι ≫ toComplex) := SmoothOfRelativeDimension.smooth 2 _
  have : CompactSpace (timeOpen V).toScheme := isCompact_iff_compactSpace.mp
    (NoetherianSpace.isCompact ((timeOpen V : Curve.Opens) : Set Curve))
  have := QuasiCompact.compactSpace_of_compactSpace (projection V t)
  have hn := LocallyOfFiniteType.isLocallyNoetherian (projection V t ≫ (timeOpen V).ι ≫ toComplex)
  exact { toIsLocallyNoetherian := hn }

/-- The scheme-theoretic image of the chosen smooth section family is a proper
closed support inside the original threefold, proper over the complex point. -/
theorem swept_image (V : parameterScheme.Opens) (t : Fin 3 → ℂ) (hV : seedBasePoint ∈ V)
    (hs : SmoothOfRelativeDimension 2 (projection V t ≫ (timeOpen V).ι ≫ toComplex))
    (hp : IsProper (projection V t)) (surj : Function.Surjective (projection V t)) :
    range (q V t).imageι = closure (range (q V t)) ∧
      range (q V t).imageι ≠ univ ∧
      IsProper ((q V t).imageι ≫ pullback.fst seedSextic universalAmbientToBase) := by
  have : IsNoetherian (family V t) := source_noetherian V t hs hp
  have := CycleQ2LiteralAmbientCylinder.fixed_smooth
  have := CycleQ2LiteralAmbientCylinder.fixed_proper
  obtain ⟨x, _⟩ := surj (seedLift V hV (default : Spec (CommRingCat.of ℂ)))
  have hr : range (q V t).imageι = closure (range (q V t)) := by
    change range (q V t).ker.subschemeι = _
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
  refine ⟨hr, hr.trans_ne ?_, inferInstance⟩
  exact closure_range_ne_univ 2 3 (by decide)
    (projection V t ≫ (timeOpen V).ι ≫ toComplex)
    (pullback.fst seedSextic universalAmbientToBase) (q V t x) (q V t) (q_overComplex V t)

theorem swept_support_of_independent (t : Fin 3 → ℂ) (hi : AlgebraicIndependent ℚ t) :
    ∃ (V : parameterScheme.Opens) (_ : seedBasePoint ∈ V),
      SmoothOfRelativeDimension 2 (projection V t ≫ (timeOpen V).ι ≫ toComplex) ∧
      IsProper (projection V t) ∧
      range (q V t).imageι = closure (range (q V t)) ∧
      range (q V t).imageι ≠ univ ∧
      IsProper ((q V t).imageι ≫ pullback.fst seedSextic universalAmbientToBase) := by
  obtain ⟨V, hV, _, _, hs, hp, surj, _⟩ := time_family_of_independent t hi
  exact ⟨V, hV, hs, hp, swept_image V t hV hs hp surj⟩

theorem exists_swept_support :
    ∃ (t : Fin 3 → ℂ) (_ : AlgebraicIndependent ℚ t)
      (V : parameterScheme.Opens) (_ : seedBasePoint ∈ V),
      range (q V t).imageι = closure (range (q V t)) ∧
      range (q V t).imageι ≠ univ := by
  obtain ⟨t, hi, _⟩ := CycleQ2LiteralAbelJacobiIndependentRegular.exists_independent_regular
  obtain ⟨V, hV, _, _, hr, hn, _⟩ := swept_support_of_independent t hi
  exact ⟨t, hi, V, hV, hr, hn⟩

end CycleQ2LiteralSweptSupport
end

/-!
## Recovery of the smooth family from the proper correspondence

Over the original parameter open, the joint map is a closed immersion. Hence
restricting the proper correspondence along the original time open recovers
the original family as a scheme with both its projections.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralTimeFamilyRecovery

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  CycleQ2LiteralIncidenceTimeCurve CycleQ2LiteralIncidenceCylinderMap
  CycleQ2LiteralAbelJacobiTimeFamily CycleQ2LiteralAbelJacobiTimeProjection
  CycleQ2LiteralTimeCurveCompletion CycleQ2LiteralTimeCorrespondenceCompletion
open CycleQ2IncidenceEtaleParameter (parameterScheme)

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ)

instance openJoint_mono : Mono (openJoint V t) where
  right_cancellation {Z} g h he := by
    apply (cancel_mono (familyToFull V t)).mp
    let := CycleQ2LiteralTimeFamilyEmbedding.joint_mono t
    apply (cancel_mono (CycleQ2LiteralTimeFamilyEmbedding.joint t)).mp
    apply pullback.hom_ext
    · have hp := congrArg (fun z => z ≫ pullback.fst (inclusion (timeOpen V)) (prBase V)) he
      simp only [Category.assoc, openJoint, pullback.lift_fst] at hp
      simpa only [Category.assoc, CycleQ2LiteralTimeFamilyEmbedding.joint_toCurve,
        familyToFull_toCurve] using congrArg (fun z => z ≫ (timeOpen V).ι) hp
    · have hq := congrArg (fun z => z ≫ openProductInclusion V ≫ prFixed V) he
      simp only [Category.assoc, openJoint, openProductInclusion, pullback.lift_snd_assoc,
        CycleQ2LiteralTimeCorrespondenceCompletion.joint, prFixed, pullback.lift_snd] at hq
      simpa only [Category.assoc, CycleQ2LiteralTimeFamilyEmbedding.joint_toFixedThreefold,
        q] using hq

instance openJoint_isClosedImmersion : IsClosedImmersion (openJoint V t) :=
  (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨openJoint_proper V t, inferInstance⟩

theorem openProduct_pullback :
    IsPullback (openJoint V t) (fromFamily V t) (openProductInclusion V) (embedding V t) := by
  have h : IsPullback (openJoint V t) (openJoint V t).toImage (𝟙 _) (openJoint V t).imageι :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  simpa only [Category.id_comp, fromFamily] using h.paste_vert (recovers_open_image V t)

/-- The original smooth family is the restriction of the proper correspondence
to the original dense parameter open. -/
theorem timeOpen_pullback :
    IsPullback (projection V t) (fromFamily V t) (inclusion (timeOpen V)) (baseProjection V t) := by
  have h := (openProduct_pullback V t).paste_horiz
    (IsPullback.of_hasPullback (inclusion (timeOpen V)) (prBase V))
  simpa only [openJoint, pullback.lift_fst, baseProjection] using h

theorem fromFamily_open : IsOpenImmersion (fromFamily V t) :=
  MorphismProperty.of_isPullback (timeOpen_pullback V t) inferInstance

end CycleQ2LiteralTimeFamilyRecovery

end

end

/-!
## The scheme-theoretic swept image of the completed correspondence

The proper correspondence and its original open family have the same
scheme-theoretic image in the fixed threefold. The second projection of the
correspondence is proper and surjective onto that closed subscheme.
-/

noncomputable section

namespace CycleQ2LiteralProperSweptSupport

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Set
  CycleQ2LiteralIncidenceTimeCurve CycleQ2LiteralIncidenceCylinderMap
  CycleQ2LiteralAbelJacobiTimeFamily CycleQ2LiteralAbelJacobiTimeProjection
  CycleQ2LiteralTimeCorrespondenceCompletion CycleQ2LiteralSweptSupport
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)

private theorem toImage_ker {X Y : Scheme} (f : X ⟶ Y) :
    f.toImage.ker = ⊥ := by
  have h : (f.toImage.ker.subschemeι ≫ f.imageι).ker = f.imageι.ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.map_ker, Scheme.Hom.toImage_imageι]
    exact f.ker.ker_subschemeι.symm
  have : IsIso f.toImage.ker.subschemeι :=
    IsClosedImmersion.isIso_of_ker_eq _ _ _ rfl h
  exact f.toImage.ker.ker_subschemeι.symm.trans f.toImage.ker.subschemeι.ker_eq_bot_of_isIso

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ)

/-- The original family is schematically dense inside the completed correspondence. -/
theorem fromFamily_ker : (fromFamily V t).ker = ⊥ := by
  rw [fromFamily, Scheme.Hom.ker_comp, toImage_ker, Scheme.IdealSheafData.map_bot,
    fromOpenImage, toImage_ker]

/-- The two projections into the fixed threefold define exactly the same ideal sheaf. -/
theorem fixedProjection_ker : (fixedProjection V t).ker = (q V t).ker := by
  rw [← fromFamily_toFixed V t, Scheme.Hom.ker_comp (fromFamily V t), fromFamily_ker,
    Scheme.IdealSheafData.map_bot]

/-- The proper correspondence maps to the original scheme-theoretic swept support. -/
def toSweptImage : Correspondence V t ⟶ (q V t).image :=
  (fixedProjection V t).toImage ≫ Scheme.IdealSheafData.inclusion (fixedProjection_ker V t).ge

@[reassoc (attr := simp)]
theorem toSweptImage_imageι : toSweptImage V t ≫ (q V t).imageι = fixedProjection V t := by
  simp [toSweptImage, Scheme.Hom.imageι]

/-- The factorization restricts to the original map to the swept support. -/
@[reassoc (attr := simp)]
theorem fromFamily_toSweptImage : fromFamily V t ≫ toSweptImage V t = (q V t).toImage := by
  apply (cancel_mono (q V t).imageι).mp
  simp

private theorem inclusion_isIso_of_eq {Y : Scheme} {I J : Y.IdealSheafData} (h : I = J) :
    IsIso (Scheme.IdealSheafData.inclusion h.le) := by
  subst J
  rw [Scheme.IdealSheafData.inclusion_id]
  infer_instance

instance : IsProper (toSweptImage V t) := by
  have : IsProper (toSweptImage V t ≫ (q V t).imageι) := by
    rw [toSweptImage_imageι]
    infer_instance
  exact IsProper.of_comp _ (q V t).imageι

instance : IsDominant (toSweptImage V t) := by
  have := inclusion_isIso_of_eq (fixedProjection_ker V t).symm
  unfold toSweptImage
  infer_instance

theorem toSweptImage_surjective : Function.Surjective (toSweptImage V t) :=
  (toSweptImage V t).surjective

/-- The image on points of the completed correspondence equals the whole original swept support. -/
theorem fixedProjection_range : range (fixedProjection V t) = range (q V t).imageι := by
  rw [← toSweptImage_imageι, Scheme.Hom.comp_base, TopCat.coe_comp, range_comp,
    (toSweptImage_surjective V t).range_eq, image_univ]

/-- For every independent parameter triple there is a proper correspondence over the completed
time base whose image in the fixed threefold is precisely the strict closed swept support. -/
theorem proper_correspondence_of_independent (t : Fin 3 → ℂ) (hi : AlgebraicIndependent ℚ t) :
    ∃ (V : parameterScheme.Opens) (_ : seedBasePoint ∈ V),
      IsProper (baseProjection V t) ∧ Function.Surjective (baseProjection V t) ∧
      IsOpenImmersion (fromFamily V t) ∧ (fromFamily V t).ker = ⊥ ∧
      IsProper (toSweptImage V t) ∧ Function.Surjective (toSweptImage V t) ∧
      toSweptImage V t ≫ (q V t).imageι = fixedProjection V t ∧
      range (fixedProjection V t) = closure (range (q V t)) ∧
      range (fixedProjection V t) ≠ univ := by
  obtain ⟨V, hV, _, _, hs, hp, hsurj, _⟩ := time_family_of_independent t hi
  obtain ⟨hr, hn, _⟩ := swept_image V t hV hs hp hsurj
  exact ⟨V, hV, inferInstance, baseProjection_surjective V t hsurj,
    CycleQ2LiteralTimeFamilyRecovery.fromFamily_open V t, fromFamily_ker V t,
    inferInstance, toSweptImage_surjective V t, toSweptImage_imageι V t,
    (fixedProjection_range V t).trans hr, (fixedProjection_range V t).trans_ne hn⟩

/-- There exists a proper complex correspondence, surjecting onto the completed parameter and
onto a strict closed subscheme of the fixed threefold with the original swept ideal. -/
theorem exists_strict_proper_correspondence :
    ∃ (t : Fin 3 → ℂ) (_ : AlgebraicIndependent ℚ t)
      (V : parameterScheme.Opens) (_ : seedBasePoint ∈ V),
      IsProper (fixedProjection V t ≫ fixedStructure) ∧
      Function.Surjective (baseProjection V t) ∧
      IsProper (toSweptImage V t) ∧ Function.Surjective (toSweptImage V t) ∧
      (fixedProjection V t).ker = (q V t).ker ∧
      range (fixedProjection V t) = closure (range (q V t)) ∧
      range (fixedProjection V t) ≠ univ := by
  obtain ⟨t, hi, _⟩ := CycleQ2LiteralAbelJacobiIndependentRegular.exists_independent_regular
  obtain ⟨V, hV, _, surjBase, _, _, hp, surjImage, _, hr, hn⟩ :=
    proper_correspondence_of_independent t hi
  have : IsProper fixedStructure := CycleQ2LiteralAmbientCylinder.fixed_proper
  exact ⟨t, hi, V, hV, inferInstance, surjBase, hp, surjImage, fixedProjection_ker V t, hr, hn⟩

end CycleQ2LiteralProperSweptSupport

end

/-!
## Pullback of the Hodge class to the completed correspondence and swept image

The map into the smooth fixed threefold factors through both the closure of the
family and its scheme-theoretic image. For a native two-form cocycle each of
these schemes therefore carries a degree-one class that pulls back to the
original class on the family.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralCompletedHodgePullback

open CategoryTheory AlgebraicGeometry
open CycleQ2GeometricAffineChartSections (schemeCoefficient)
open CycleQ2LiteralThreefoldHodgeCech
open CycleQ2ExteriorPullComposition
open CycleQ2LiteralAbelJacobiQPullbackDerived (pullH qHodge)
open CycleQ2LiteralAbelJacobiQPullback (toThreefold familyCoefficient familyHodgeSheaf toThreefold_overComplex)
open CycleQ2LiteralAbelJacobiTimeFamily (family projection timeOpen)
open CycleQ2LiteralAbelJacobiTimeProjection (q)
open CycleQ2LiteralTimeCorrespondenceCompletion (Correspondence fromFamily fixedProjection fromFamily_toFixed)
open CycleQ2LiteralAmbientCylinder (fixedIso)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceTimeCurve (toComplex)
open CycleQ2LiteralAmbientCharts (fixedOpen fixedOpen_cover)
open CycleQ2InjectiveCech (AbSheaf)

local instance (X : Scheme.{0}) : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

variable {S : Scheme.{0}} (j : S ⟶ Threefold)

abbrev coefficient := schemeCoefficient (j ≫ structureMap)

abbrev twoFormSheaf := additiveForms S (coefficient j) 2

/-- Pullback of a class on the threefold using the actual map of Kähler sheaves. -/
def pullToModel : Hodge21 →+ (twoFormSheaf j).H' 1 ⊤ :=
  pullH j.base (additivePull j (coefficient j) coefficients (compatible_over j _ _ rfl) 2) 1

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ)
variable (f : family V t ⟶ S) (h : f ≫ j = toThreefold V t)

include h in
private theorem overBase :
    f ≫ (j ≫ structureMap) = projection V t ≫ (timeOpen V).ι ≫ toComplex := by
  rw [← Category.assoc, h, toThreefold_overComplex]

/-- Restrict a class on the intermediate scheme to the original family. -/
def pullToFamily : (twoFormSheaf j).H' 1 ⊤ →+ (familyHodgeSheaf V t).H' 1 ⊤ :=
  pullH f.base (additivePull f (familyCoefficient V t) (coefficient j)
    (compatible_over f _ _ (overBase j V t f h)) 2) 1

private theorem pull_congr {X : Scheme.{0}} (c : ℂ →+* Γ(X, ⊤))
    (u v : X ⟶ Threefold) (hu : compatible u c coefficients) (hv : compatible v c coefficients)
    (e : u = v) :
    pullH u.base (additivePull u c coefficients hu 2) 1 =
      pullH v.base (additivePull v c coefficients hv 2) 1 := by
  subst v
  rfl

variable (ω : NativeEdges)
  (faces : ∀ (i j k : Fin 4) (hij : i < j) (hjk : j < k), Face ω i j k hij hjk)

private theorem pull_through :
    pullToFamily j V t f h (pullToModel j (hodgeClass ω faces)) =
      qHodge V t (hodgeClass ω faces) := by
  let a := hodgeCocycle ω faces
  have ha : CycleQ2FiniteInjectiveCech.IsOneCocycle _ fixedOpen a.val :=
    fun i j k W hi hj hk => (a.condition i j k W hi hj hk).symm
  let hf := compatible_over f _ _ (overBase j V t f h)
  let hg := compatible_over j (j ≫ structureMap) structureMap rfl
  let hu := CycleQ2GeometricSchemeCotangentMaps.compositionCoefficient j _ _ hg f _ hf
  let hv := compatible_over (toThreefold V t) _ _ (toThreefold_overComplex V t)
  exact (pullH_comp_cech f j (familyCoefficient V t) (coefficient j) coefficients hf hg 2
    fixedOpen a.val fixedOpen_cover ha).symm.trans
    (DFunLike.congr_fun (pull_congr (familyCoefficient V t) _ _ hu hv h) (hodgeClass ω faces))

abbrev completionMap := fixedProjection V t ≫ fixedIso.hom

abbrev sweptMap := (q V t).imageι ≫ fixedIso.hom

theorem fromFamily_completionMap : fromFamily V t ≫ completionMap V t = toThreefold V t := by
  rw [completionMap, ← Category.assoc, fromFamily_toFixed]
  rfl

theorem toImage_sweptMap : (q V t).toImage ≫ sweptMap V t = toThreefold V t := by
  rw [sweptMap, ← Category.assoc, Scheme.Hom.toImage_imageι]
  rfl

/-- The class on the completed correspondence restricts to the same derived class
on the time family as the original projection to the threefold. -/
theorem restrict_completion :
    pullToFamily (completionMap V t) V t (fromFamily V t) (fromFamily_completionMap V t)
        (pullToModel (completionMap V t) (hodgeClass ω faces)) =
      qHodge V t (hodgeClass ω faces) :=
  pull_through _ _ _ _ _ ω faces

/-- The coherent two-form class also pulls back through the actual swept subscheme. -/
theorem restrict_sweptImage :
    pullToFamily (sweptMap V t) V t (q V t).toImage (toImage_sweptMap V t)
        (pullToModel (sweptMap V t) (hodgeClass ω faces)) =
      qHodge V t (hodgeClass ω faces) :=
  pull_through _ _ _ _ _ ω faces

/-- Both factorizations recover the pullback of the actual ambient test. -/
theorem ambientTest_factorizations :
    let η := CycleQ2LiteralThreefoldTestClass.ambientTestClass
    let x := qHodge V t η
    pullToFamily (completionMap V t) V t (fromFamily V t) (fromFamily_completionMap V t)
      (pullToModel (completionMap V t) η) = x ∧
    pullToFamily (sweptMap V t) V t (q V t).toImage (toImage_sweptMap V t)
      (pullToModel (sweptMap V t) η) = x :=
  ⟨restrict_completion V t _ CycleQ2LiteralThreefoldTestClass.face,
    restrict_sweptImage V t _ CycleQ2LiteralThreefoldTestClass.face⟩

end CycleQ2LiteralCompletedHodgePullback

end

end

/-!
## Nonzero two-form cohomology on the original swept surface

On a marked curve the evaluation of the pulled ambient test is the negative
of the intrinsic curve class. Its trace detects the ambient class on the
threefold, its proper correspondence and the scheme-theoretic swept image.
The same test detects the normalized sum of the three translated projections.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace CycleQ2LiteralNonzeroSweptRestriction

open CategoryTheory AlgebraicGeometry Set
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2LiteralThreefoldTestClass (ambientTestClass)
open CycleQ2LiteralAbelJacobiEvaluationDerived (timeHodge)
open CycleQ2LiteralAbelJacobiQPullbackDerived (qHodge)
open CycleQ2LiteralMovingCurveDifferentialNonzero (curveClass_ne_zero)
open CycleQ2LiteralCompletedHodgePullback
open CycleQ2LiteralThreefoldOrbitCylinderTest (averagedCylinderPull primitiveAverage_test)
open CycleQ2LinkageComponentAlgebra (complexRoot complexRoot_cube)
open CycleQ2LiteralProperSweptSupport
open CycleQ2LiteralTimeCorrespondenceCompletion (fixedProjection)
open CycleQ2LiteralAbelJacobiTimeFamily (exists_smooth_time_family)

local instance (X : Scheme.{0}) : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf (show TopCat from X)) :=
  HasExt.standard _

variable (t : Fin 3 → ℂ) (hi : AlgebraicIndependent ℚ t) (ht : ∀ i, ChartRegular t i)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

include hi ht hV in
/-- The original projection detects the ambient test on every marked parameter open. -/
theorem pull_nonzero : qHodge V t ambientTestClass ≠ 0 := by
  intro hz
  have h := CycleQ2LiteralThreefoldCurvePairing.signed_class t hi V hV
  rw [hz, map_zero] at h
  exact (neg_ne_zero.mpr (curveClass_ne_zero t ht)) h.symm

include hi ht hV in
/-- Both proper geometric models detect the same test as the original time family. -/
theorem proper_restrictions_nonzero :
    pullToModel (completionMap V t) ambientTestClass ≠ 0 ∧
    pullToModel (sweptMap V t) ambientTestClass ≠ 0 := by
  obtain ⟨hc, hs⟩ := ambientTest_factorizations V t
  have hn := pull_nonzero t hi ht V hV
  constructor
  · intro h
    apply hn
    simpa only [h, map_zero] using hc.symm
  · intro h
    apply hn
    simpa only [h, map_zero] using hs.symm

include hi ht hV in
/-- The normalized orbit detects the test on the family through the original point. -/
theorem average_nonzero :
    averagedCylinderPull complexRoot complexRoot_cube V t ambientTestClass ≠ 0 := by
  rw [primitiveAverage_test, ← CycleQ2LiteralAbelJacobiQTest.qHodge_ambientTestClass]
  exact pull_nonzero t hi ht V hV

/-- The marked ambient class is nonzero in ordinary two-form cohomology of the fixed threefold. -/
theorem ambient_nonzero : ambientTestClass ≠ 0 := by
  obtain ⟨t, hi, ht, V, hV, _⟩ := exists_smooth_time_family
  intro h
  apply pull_nonzero t hi ht V hV
  rw [h, map_zero]

/-- One proper correspondence whose strict swept image detects the fixed ambient class. -/
theorem exists_strict_swept_restriction :
    ∃ (t : Fin 3 → ℂ) (V : parameterScheme.Opens),
      range (fixedProjection V t) ≠ univ ∧
      IsProper (toSweptImage V t) ∧ Function.Surjective (toSweptImage V t) ∧
      pullToModel (completionMap V t) ambientTestClass ≠ 0 ∧
      pullToModel (sweptMap V t) ambientTestClass ≠ 0 ∧
      averagedCylinderPull complexRoot complexRoot_cube V t ambientTestClass ≠ 0 := by
  obtain ⟨t, hi, ht, _⟩ := exists_smooth_time_family
  obtain ⟨V, hV, _, _, _, _, hproper, hsurj, _, _, hstrict⟩ :=
    proper_correspondence_of_independent t hi
  obtain ⟨hc, hs⟩ := proper_restrictions_nonzero t hi ht V hV
  exact ⟨t, V, hstrict, hproper, hsurj, hc, hs, average_nonzero t hi ht V hV⟩

end CycleQ2LiteralNonzeroSweptRestriction
end

end
