import Proposal.IncidenceMarkedFiber
import Proposal.GeometricMarkedProjectionSurvives
import Proposal.IncidenceLaurentSpecialization
import Proposal.GeometricAffineResidueEvaluation

section

/-!
# The affine gradient charts of the incidence family

Over an affine time chart the joint map to time and the ambient
threefold is still a closed immersion. Forgetting the time coordinate
is then affine, so the preimages of the gradient charts are affine.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace CycleQ2IncidenceTimeTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap timeMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw monicBase MonicRing)
open CycleQ2IncidenceTimeCurve (sexticBase SexticRing)
open CycleQ2LiteralIncidenceCylinderMap (universalAmbientToBase universalPoint)
open CycleQ2LiteralIncidenceRelativeCylinder (relativeQ relativeQ_fst)
open CycleQ2LiteralIncidenceRelativeEmbedding (joint joint_mono curveMap_proper)
open CycleQ2LiteralRelativeAmbientProper (ambient_proper)
open CycleQ2GeometricHodgeThreefoldIncidence (nativeIso)
open CycleQ2RelativeColumn (coefficients)
open CycleQ2WeightedChartTransition (gradientOpen_affine)

private theorem baseChange_affine {S T Y Z A : Scheme.{0}} [IsAffine A] [IsAffine S]
    (c : T ⟶ S) (d : Y ⟶ S) [IsProper d]
    (p : Z ⟶ T) [IsProper p] (q : Z ⟶ Y) (e : p ≫ c = q ≫ d)
    (hm : Mono (pullback.lift p q e)) (a : A ⟶ T) :
    IsAffineHom (pullback.snd a p ≫ q) := by
  let u := pullback.fst a p
  let v := pullback.snd a p
  have hu : u ≫ a = v ≫ p := pullback.condition
  let r := pullback.lift u (v ≫ q) (show u ≫ a ≫ c = (v ≫ q) ≫ d by
    rw [← Category.assoc, hu, Category.assoc, e, Category.assoc])
  have hr : r ≫ pullback.fst _ _ = u := pullback.lift_fst _ _ _
  have hq : r ≫ pullback.snd _ _ = v ≫ q := pullback.lift_snd _ _ _
  have hmono : Mono r := by
    constructor
    intro W g h he
    have h₁ : g ≫ u = h ≫ u := by
      rw [← hr, ← Category.assoc, he, Category.assoc]
    have h₂ : g ≫ v ≫ q = h ≫ v ≫ q := by
      rw [← hq, ← Category.assoc, he, Category.assoc]
    apply pullback.hom_ext h₁
    apply (cancel_mono (pullback.lift p q e)).mp
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      change g ≫ v ≫ p = h ≫ v ≫ p
      rw [← hu, ← Category.assoc, h₁, Category.assoc]
    · simpa only [Category.assoc, pullback.lift_snd] using h₂
  have : IsProper (r ≫ pullback.fst _ _) := by
    rw [hr]
    exact IsProper.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback a p).flip inferInstance
  have : IsProper (pullback.fst (a ≫ c) d) :=
    IsProper.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (a ≫ c) d).flip inferInstance
  have : IsClosedImmersion r :=
    (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨IsProper.of_comp r (pullback.fst _ _), hmono⟩
  have : IsAffineHom (pullback.snd (a ≫ c) d) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (a ≫ c) d) (isAffineHom_of_isAffine _)
  change IsAffineHom (v ≫ q)
  rw [← hq]
  infer_instance

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) {B : Type} [CommRing B]
  (a : Spec (CommRingCat.of B) ⟶ Time toRaw V)

theorem overTime_proper : IsProper (overTime t V a) :=
  IsProper.isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback a (curveMap toRaw V t)).flip (curveMap_proper toRaw V t)

theorem family_separated : (family t V a).IsSeparated := by
  have := overTime_proper t V a
  exact ⟨by rw [← terminal.comp_from (overTime t V a)]; infer_instance⟩

theorem projection_affine : IsAffineHom (projection t V a) := by
  let d := pullback.fst toRaw universalAmbientToBase
  have : IsAffine monicBase := inferInstanceAs (IsAffine (Spec (CommRingCat.of MonicRing)))
  have : IsAffine sexticBase := inferInstanceAs (IsAffine (Spec (CommRingCat.of SexticRing)))
  have : IsProper d := ambient_proper toRaw
  have := curveMap_proper toRaw V t
  have h := baseChange_affine (timeMap toRaw V) d (curveMap toRaw V t)
    (relativeQ toRaw V t) (relativeQ_fst toRaw V t).symm (joint_mono toRaw V t) a
  have : IsAffineHom (pullback.snd toRaw universalAmbientToBase) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback toRaw universalAmbientToBase)
      (isAffineHom_of_isAffine _)
  rw [projection, project, ← Category.assoc]
  infer_instance

theorem grad_affine (i : Fin 16) : IsAffineOpen (grad t V a i) := by
  have := projection_affine t V a
  exact (gradientOpen_affine coefficients _ _).preimage (projection t V a)

end CycleQ2IncidenceTimeTrace

#print axioms CycleQ2IncidenceTimeTrace.family_separated
#print axioms CycleQ2IncidenceTimeTrace.grad_affine

end

section

/-!
## The marked fiber of the family on the time chart

The original germ is the base change to the tangent, and its closed fiber
is the specialized projective curve. Pasting these squares identifies the
base change along the residue of any chart-valued lift of that tangent.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTimeTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw seedPoint seedPoint_toRaw)
open CycleQ2LiteralIncidenceRelativeCylinder (fixed_curve_square)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2FirstOrderCurve (firstOrderCurveToBase)
open CycleQ2FirstOrderCurveSeedFiber
open CycleQ2IncidenceFirstOrder (firstOrderClosedPoint)
open CycleQ2LiteralAbelJacobiEvaluationFiber (germToTime)
open CycleQ2LiteralAbelJacobiTimeFamily (firstOrderIso firstOrderIso_toBase tangentLift)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame (Curve)
open CycleQ2SpecializedProjectiveCurve (specializedCurveToBase)

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

/-- Pullback of the monic incidence family along the marked tangent. -/
theorem germ_isPullback :
    IsPullback (germ t V hV) (firstOrderCurveToBase t) (curveMap toRaw V t) (tangent V hV) := by
  have h : IsPullback (firstOrderCurveToBase t) (germToTime t V hV) (tangentLift V hV)
      (CycleQ2LiteralAbelJacobiTimeFamily.projection V t) := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (firstOrderIso V t hV)
      (firstOrderIso_toBase V t hV) rfl
    rw [germToTime, Category.assoc, ← pullback.condition, ← Category.assoc,
      firstOrderIso_toBase]
  exact (h.paste_vert (fixed_curve_square toRaw V t seedPoint seedPoint_toRaw)).flip

variable {B : Type} [CommRing B] (a : Spec (CommRingCat.of B) ⟶ Time toRaw V)
  (v : B →+* DualNumber ℂ) (hv : Spec.map (CommRingCat.ofHom v) ≫ a = tangent V hV)

/-- The germ remains a pullback when the tangent is factored through the time chart. -/
theorem germLift_isPullback :
    IsPullback (germLift t V hV a (Spec.map (CommRingCat.ofHom v)) hv)
      (firstOrderCurveToBase t) (overTime t V a) (Spec.map (CommRingCat.ofHom v)) := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback a (curveMap toRaw V t)).flip
  rw [germLift, pullback.lift_snd, hv]
  exact germ_isPullback t V hV

/-- The marked curve embedded in the family on the time chart. -/
def seedLift : Curve t ⟶ family t V a :=
  seedCurveToFirstOrderCurve t ≫ germLift t V hV a (Spec.map (CommRingCat.ofHom v)) hv

/-- The scheme-theoretic reduction of the time chart family is the actual seed curve. -/
theorem seedLift_isPullback :
    IsPullback (seedLift t V hV a v hv)
      (specializedCurveToBase (CycleQ2IncidencePolynomialJacobianBinding.seedPoint 57 Complex.I) t)
      (overTime t V a) (Spec.map (CommRingCat.ofHom (residue v))) := by
  have h : IsPullback
      (specializedCurveToBase (CycleQ2IncidencePolynomialJacobianBinding.seedPoint 57 Complex.I) t)
      (seedCurveToFirstOrderCurve t) firstOrderClosedPoint (firstOrderCurveToBase t) :=
    IsPullback.of_iso_pullback ⟨(seedCurveToFirstOrderCurve_overBase t).symm⟩
      (firstOrderCurveSeedFiberIso t) (firstOrderCurveSeedFiberIso_hom_fst t)
      (firstOrderCurveSeedFiberIso_hom_snd t)
  have p := h.flip.paste_horiz (germLift_isPullback t V hV a v hv)
  rw [firstOrderClosedPoint, ← Spec.map_comp] at p
  exact p

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.seedLift_isPullback

namespace CycleQ2IncidenceTimeTrace

open IsLocalRing Module
open scoped TensorProduct

/-- Cyclicity computed over a concrete quotient field of the local chart
gives the same dimension bound over the intrinsic residue field. -/
theorem residue_finrank_le_one {B M k : Type} [CommRing B] [IsLocalRing B] [Field k]
    [Algebra B k] [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hs : Function.Surjective (algebraMap B k))
    (h : ∃ x : k ⊗[B] M, ∀ y, ∃ z : k, z • x = y) :
    finrank (ResidueField B) (ResidueField B ⊗[B] M) ≤ 1 := by
  let κ := ResidueField B
  have hi : RingHom.ker (algebraMap B k) ≤ RingHom.ker (algebraMap B κ) := by
    rw [ker_eq_maximalIdeal _ hs, ker_eq_maximalIdeal _ Ideal.Quotient.mk_surjective]
  let φ : k →ₐ[B] κ :=
    AlgHom.liftOfSurjective (Algebra.ofId B k) hs (Algebra.ofId B κ) hi
  let F : k ⊗[B] M →ₗ[B] κ ⊗[B] M := TensorProduct.map φ.toLinearMap LinearMap.id
  obtain ⟨x, hx⟩ := h
  refine finrank_le_one_iff.mpr ⟨F x, fun y => ?_⟩
  obtain ⟨m, rfl⟩ := TensorProduct.mk_surjective B M κ Ideal.Quotient.mk_surjective y
  obtain ⟨z, hz⟩ := hx ((1 : k) ⊗ₜ[B] m)
  obtain ⟨b, rfl⟩ := hs z
  refine ⟨algebraMap B κ b, ?_⟩
  rw [IsScalarTower.algebraMap_smul k] at hz
  rw [IsScalarTower.algebraMap_smul κ, ← map_smul, hz]
  simp [F]

end CycleQ2IncidenceTimeTrace

#print axioms CycleQ2IncidenceTimeTrace.residue_finrank_le_one

end

section

/-!
## The time differential at the marked point

A standard smooth chart supplies one exact differential generating the
cotangent module at each time stalk. Passing from the monic coefficients
to the raw sextic coefficients preserves this generator because the ring
map on coefficients is surjective.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceTimeTrace

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open CycleQ2SmoothRelativeFrames (exists_exact_basis)
open CycleQ2RelativeAffineOverlap (restrict_etale baseChangeFrame baseChangeFrame_apply)
open scoped KaehlerDifferential

section Local

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]

private theorem generator_of_unramified [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Algebra.FormallyUnramified R A]
    (b : B) (e : Basis (Fin 1) B Ω[B⁄A]) (h : e 0 = KaehlerDifferential.D A B b) :
    ∀ ω : Ω[B⁄R], ∃ z : B, z • KaehlerDifferential.D R B b = ω := by
  have hi : Function.Injective (KaehlerDifferential.map R A B B) := by
    apply LinearMap.ker_eq_bot.mp
    rw [← KaehlerDifferential.range_mapBaseChange]
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  intro ω
  let η := KaehlerDifferential.map R A B B ω
  refine ⟨e.repr η 0, hi ?_⟩
  rw [map_smul, KaehlerDifferential.map_D]
  change e.repr η 0 • KaehlerDifferential.D A B b = η
  rw [← h]
  simpa only [Fin.sum_univ_one] using e.sum_repr η

private theorem generator_of_chart (r : R →+* A) (f : A →+* C) (g : C →+* B)
    (hr : letI := r.toAlgebra; Algebra.FormallyUnramified R A)
    (hf : RingHom.IsStandardSmoothOfRelativeDimension 1 f)
    (hg : letI := g.toAlgebra; Algebra.FormallyEtale C B) :
    letI := (g.comp (f.comp r)).toAlgebra
    ∃ b : B, ∀ ω : Ω[B⁄R], ∃ z : B, z • KaehlerDifferential.D R B b = ω := by
  let := r.toAlgebra
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  let := (g.comp (f.comp r)).toAlgebra
  let : IsScalarTower A C B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra.FormallyUnramified R A := hr
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 A C := hf.toAlgebra
  let : Algebra.FormallyEtale C B := hg
  obtain ⟨u, e, he⟩ := exists_exact_basis (K := A) (A := C) 1
  exact ⟨g (u 0), generator_of_unramified _ (baseChangeFrame (B := B) e)
    (baseChangeFrame_apply e u he 0)⟩

variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) (x : X)

private theorem preimage_stalk {U : (Spec (CommRingCat.of A)).Opens}
    {V : X.Opens} (hx : x ∈ V) (h : V ≤ p ⁻¹ᵁ U) :
    Spec.preimage (X.fromSpecStalk x ≫ p) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec (CommRingCat.of A)).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫
          p.appLE U V h ≫ X.presheaf.germ V x hx := by
  apply Spec.map_injective
  rw [Spec.map_preimage, Scheme.Hom.map_appLE_assoc]
  have ht : p.appTop ≫ X.presheaf.germ ⊤ x trivial =
      p.appLE ⊤ V (show V ≤ p ⁻¹ᵁ ⊤ from le_top) ≫ X.presheaf.germ V x hx := by
    rw [← X.presheaf.germ_res (homOfLE (show V ≤ ⊤ from le_top)) x hx, ← Category.assoc]
    rfl
  rw [← ht, ← Category.assoc, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ,
    Category.assoc, Spec.map_comp, ← Category.assoc X.toSpecΓ, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private theorem unramified_restrict (u : R →+* A) (hu : Function.Surjective u)
    (U : (Spec (CommRingCat.of A)).Opens) (hU : IsAffineOpen U) :
    letI := ((((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (Spec (CommRingCat.of A)).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom).comp u).toAlgebra
    Algebra.FormallyUnramified R Γ(Spec (CommRingCat.of A), U) := by
  let f := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    (Spec (CommRingCat.of A)).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
  have hf : f.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv))
    (restrict_etale le_top (isAffineOpen_top _) hU)
  let := u.toAlgebra
  let := f.toAlgebra
  let := (f.comp u).toAlgebra
  let : Algebra.FormallyUnramified R A := Algebra.FormallyUnramified.of_surjective (Algebra.ofId R A) hu
  let : Algebra.Etale A Γ(Spec (CommRingCat.of A), U) := hf.toAlgebra
  let : IsScalarTower R A Γ(Spec (CommRingCat.of A), U) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.FormallyUnramified.comp R A _

private theorem stalk_generator [SmoothOfRelativeDimension 1 p]
    (u : R →+* A) (hu : Function.Surjective u) :
    letI := ((Spec.preimage (X.fromSpecStalk x ≫ p)).hom.comp u).toAlgebra
    ∃ b : X.presheaf.stalk x, ∀ ω : Ω[X.presheaf.stalk x⁄R], ∃ z : X.presheaf.stalk x,
      z • KaehlerDifferential.D R (X.presheaf.stalk x) b = ω := by
  obtain ⟨U, hU, V, hV, hx, h, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := p) x
  let r := (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    (Spec (CommRingCat.of A)).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom).comp u
  let f := (p.appLE U V h).hom
  let g := (X.presheaf.germ V x hx).hom
  have he : (Spec.preimage (X.fromSpecStalk x ≫ p)).hom.comp u = g.comp (f.comp r) := by
    rw [preimage_stalk p x hx h]
    rfl
  rw [he]
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  let : q.IsPrime := (hV.primeIdealOf ⟨x, hx⟩).isPrime
  let : Algebra Γ(X,V) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  let : IsLocalization.AtPrime (X.presheaf.stalk x) q := hV.isLocalization_stalk ⟨x, hx⟩
  have hg : Algebra.FormallyEtale Γ(X,V) (X.presheaf.stalk x) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := X.presheaf.stalk x) q.primeCompl
  exact generator_of_chart r f g (unramified_restrict u hu U hU) hf hg

end Local

open CycleQ2IncidenceTimeCurve (SexticRing)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceRelativeSpread (Time timeMap timeMap_smooth curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing toRaw rawToMonic rawToMonic_surjective)
open CycleQ2LiteralIncidenceRelativeCylinder (relativeQ relativeQ_fst)
open CycleQ2LiteralIncidenceCylinderMap (universalAmbientToBase universalPoint)
open CycleQ2GeometricHodgeThreefoldIncidence (nativeIso nativeIso_overBase)
open CycleQ2GeometricHodgeThreefold (toBase)
open CycleQ2RelativeColumn (coefficients)

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens)
  {B : Type} [CommRing B] (a : Spec (CommRingCat.of B) ⟶ Time toRaw V)

/-- Structure map from the full ring of sextic coefficients to a time chart. -/
def rawTime : SexticRing →+* B :=
  (Spec.preimage (a ≫ timeMap toRaw V)).hom.comp rawToMonic

theorem rawTime_spec :
    Spec.map (CommRingCat.ofHom (rawTime V a)) = (a ≫ timeMap toRaw V) ≫ toRaw := by
  change Spec.map (CommRingCat.ofHom rawToMonic ≫ Spec.preimage (a ≫ timeMap toRaw V)) = _
  rw [Spec.map_comp, Spec.map_preimage]
  rfl

theorem project_over : project t V ≫ toBase coefficients =
    curveMap toRaw V t ≫ timeMap toRaw V ≫ toRaw := by
  have hi : (nativeIso universalPoint).inv ≫ toBase coefficients = universalAmbientToBase := by
    rw [← nativeIso_overBase, Iso.inv_hom_id_assoc]
    rfl
  rw [project, Category.assoc, Category.assoc, hi]
  exact (congrArg (fun g => relativeQ toRaw V t ≫ g)
    (pullback.condition (f := toRaw) (g := universalAmbientToBase)).symm).trans
    (by rw [← Category.assoc, relativeQ_fst, Category.assoc])

theorem rawTime_over :
    overTime t V a ≫ Spec.map (CommRingCat.ofHom (rawTime V a)) = overCoefficients t V a := by
  rw [rawTime_spec, overCoefficients, projection, Category.assoc (pullback.snd _ _) (project t V),
    project_over, Category.assoc a, overTime]
  exact pullback.condition_assoc (f := a) (g := curveMap toRaw V t) (timeMap toRaw V ≫ toRaw)

variable (x : Time toRaw V)

/-- Kähler differentials on the time stalk over the full coefficient ring
are generated by a single exact differential. -/
theorem rawTime_generator :
    letI : Algebra SexticRing ((Time toRaw V).presheaf.stalk x) :=
      (rawTime (B := (Time toRaw V).presheaf.stalk x) V ((Time toRaw V).fromSpecStalk x)).toAlgebra
    ∃ b : (Time toRaw V).presheaf.stalk x, ∀ ω : Ω[(Time toRaw V).presheaf.stalk x⁄SexticRing],
      ∃ z : (Time toRaw V).presheaf.stalk x,
        z • KaehlerDifferential.D SexticRing ((Time toRaw V).presheaf.stalk x) b = ω := by
  let p : Time toRaw V ⟶ Spec (CommRingCat.of MonicRing) := timeMap toRaw V
  let : SmoothOfRelativeDimension 1 p := timeMap_smooth toRaw V
  exact stalk_generator (A := MonicRing) (R := SexticRing) p x rawToMonic rawToMonic_surjective

theorem rawTime_finite :
    letI : Algebra SexticRing ((Time toRaw V).presheaf.stalk x) :=
      (rawTime (B := (Time toRaw V).presheaf.stalk x) V ((Time toRaw V).fromSpecStalk x)).toAlgebra
    Module.Finite ((Time toRaw V).presheaf.stalk x) Ω[(Time toRaw V).presheaf.stalk x⁄SexticRing] := by
  let : Algebra SexticRing ((Time toRaw V).presheaf.stalk x) :=
    (rawTime (B := (Time toRaw V).presheaf.stalk x) V ((Time toRaw V).fromSpecStalk x)).toAlgebra
  obtain ⟨b, hb⟩ := rawTime_generator V x
  exact Module.Finite.of_surjective (LinearMap.toSpanSingleton ((Time toRaw V).presheaf.stalk x) _
    (KaehlerDifferential.D SexticRing ((Time toRaw V).presheaf.stalk x) b)) hb

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.rawTime_over
#print axioms CycleQ2IncidenceTimeTrace.rawTime_generator
#print axioms CycleQ2IncidenceTimeTrace.rawTime_finite

end

section

/-!
## Finite pencils on projective curves over a local base

A pair of homogeneous elements of positive degrees gives reciprocal sections
on the intersection of their standard opens. We allow arbitrary coefficient
rings, so the pencil applies before specialization to a field.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2LocalTimePencil

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open CycleQ2ReciprocalSectionPencil (toLine toLine_over zero_preimage infinity_preimage)
open CycleQ2LaurentProjectiveLine (openZero openInfinity cover chartZero chartInfinity)
open CycleQ2ProjectiveLineStructure (structureMap)

section Graded

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedRing 𝒜] {d e : ℕ} {f g : A}
  (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e)

local notation "U" => Proj.basicOpen 𝒜 f
local notation "V" => Proj.basicOpen 𝒜 g

/-- On the standard affine chart of f the regular function g^d / f^e. -/
def ratio : Γ(Proj 𝒜,U) :=
  Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg)

theorem ratio_basicOpen (hd : 0 < d) (he : 0 < e) :
    (Proj 𝒜).basicOpen (ratio 𝒜 hf hg) = U ⊓ V := by
  let i := Proj.basicOpenIsoSpec 𝒜 f hf hd
  have hchart : i.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (Away.isLocalizationElem hf hg) =
      (U).ι ⁻¹ᵁ (Proj 𝒜).basicOpen (ratio 𝒜 hf hg) := by
    exact (U).toSpecΓ_preimage_basicOpen (ratio 𝒜 hf hg)
  have hι : i.hom ≫ Proj.awayι 𝒜 f hf hd = (U).ι := by
    change i.hom ≫ i.inv ≫ (U).ι = (U).ι
    exact i.hom_inv_id_assoc _
  rw [← Proj.awayι_preimage_basicOpen (𝒜 := 𝒜) hf hd hg he, ← Scheme.Hom.comp_preimage,
    hι] at hchart
  have him := congrArg (fun O => (U).ι ''ᵁ O) hchart
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at him
  exact (inf_eq_right.mpr ((Proj 𝒜).basicOpen_le _)).symm.trans him.symm

theorem reciprocal :
    (Proj 𝒜).presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op (ratio 𝒜 hf hg) *
    (Proj 𝒜).presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op (ratio 𝒜 hg hf) = 1 := by
  apply Subtype.ext
  funext q
  apply HomogeneousLocalization.val_injective
  let a : q.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨f, q.property.1⟩
  let b : q.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨g, q.property.2⟩
  change ((ratio 𝒜 hf hg).val ⟨q.val, q.property.1⟩ *
      (ratio 𝒜 hg hf).val ⟨q.val, q.property.2⟩).val =
    (1 : HomogeneousLocalization 𝒜 q.val.asHomogeneousIdeal.toIdeal.primeCompl).val
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
  change Localization.mk (g ^ d) (a ^ e) * Localization.mk (f ^ e) (b ^ d) = 1
  rw [Localization.mk_mul, mul_comm (g ^ d) (f ^ e)]
  exact Localization.mk_self (a ^ e * b ^ d)

end Graded

section Projection

variable {k : Type} [Field k] {Z C : Scheme.{0}} [IsAffine C]
  (c : C ⟶ Spec (CommRingCat.of k)) (p : Z ⟶ C) [IsProper p]

/-- An affine pencil and a proper time projection combine to a finite map. -/
theorem finite_of_charts (m : Z ⟶ CycleQ2LaurentProjectiveLine.line k)
    (hm : p ≫ c = m ≫ structureMap k)
    (hz : IsAffineOpen (m ⁻¹ᵁ openZero k)) (hi : IsAffineOpen (m ⁻¹ᵁ openInfinity k)) :
    IsFinite (pullback.lift p m hm) := by
  let π := pullback.lift p m hm
  have : IsSeparated (structureMap k) := CycleQ2ProjectiveLineSeparated.separated k
  have : IsProper (π ≫ pullback.fst _ _) := by rw [pullback.lift_fst]; infer_instance
  have : IsAffineHom c := isAffineHom_of_isAffine _
  have : IsAffineHom (pullback.snd c (structureMap k)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback c (structureMap k)) ‹IsAffineHom c›
  refine IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨IsProper.of_comp π (pullback.fst _ _), ?_⟩
  rw [← IsAffineHom.comp_iff (g := pullback.snd c (structureMap k)), pullback.lift_snd]
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro y
  have hy : y ∈ openZero k ⊔ openInfinity k := by rw [cover]; trivial
  exact hy.elim (fun h => ⟨_, h, isAffineOpen_opensRange (chartZero k), hz⟩)
    (fun h => ⟨_, h, isAffineOpen_opensRange (chartInfinity k), hi⟩)

/-- Positive degree generators of a covering pair of standard opens define a
finite projection even if the ambient homogeneous ring varies over time. -/
theorem exists_finite_of_cover {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedRing 𝒜] (s : Proj 𝒜 ⟶ Spec (CommRingCat.of k))
    (q : Z ⟶ Proj 𝒜) [IsAffineHom q] (h : p ≫ c = q ≫ s)
    {d e : ℕ} {f g : A} (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e)
    (hd : 0 < d) (he : 0 < e)
    (hcov : ∀ z : Z, q z ∈ Proj.basicOpen 𝒜 f ⊔ Proj.basicOpen 𝒜 g) :
    ∃ π : Z ⟶ pullback c (structureMap k), IsFinite π ∧ π ≫ pullback.fst _ _ = p := by
  let U := Proj.basicOpen 𝒜 f
  let V := Proj.basicOpen 𝒜 g
  let l := toLine k s U V (ratio 𝒜 hf hg) (ratio 𝒜 hg hf) (reciprocal 𝒜 hf hg)
  let b := (U ⊔ V : (Proj 𝒜).Opens).ι
  have hr : Set.range q ⊆ Set.range b := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨q z, hcov z⟩, rfl⟩
  let j := IsOpenImmersion.lift b q hr
  have hj : j ≫ b = q := IsOpenImmersion.lift_fac _ _ _
  have hm : p ≫ c = (j ≫ l) ≫ structureMap k := by
    rw [Category.assoc, show l ≫ structureMap k = b ≫ s from toLine_over k s _ _ _ _ _,
      ← Category.assoc, hj, h]
  refine ⟨_, finite_of_charts c p (j ≫ l) hm ?_ ?_, pullback.lift_fst _ _ _⟩
  · have hz : l ⁻¹ᵁ openZero k = b ⁻¹ᵁ U :=
      zero_preimage k s U V _ _ (reciprocal 𝒜 hf hg)
        ((ratio_basicOpen 𝒜 hg hf he hd).trans (inf_comm _ _))
    rw [Scheme.Hom.comp_preimage, hz, ← Scheme.Hom.comp_preimage, hj]
    exact (Proj.isAffineOpen_basicOpen 𝒜 f hf hd).preimage _
  · have hi : l ⁻¹ᵁ openInfinity k = b ⁻¹ᵁ V :=
      infinity_preimage k s U V _ _ (reciprocal 𝒜 hf hg) (ratio_basicOpen 𝒜 hf hg hd he)
    rw [Scheme.Hom.comp_preimage, hi, ← Scheme.Hom.comp_preimage, hj]
    exact (Proj.isAffineOpen_basicOpen 𝒜 g hg he).preimage _

end Projection

end CycleQ2LocalTimePencil
end

#print axioms CycleQ2LocalTimePencil.exists_finite_of_cover

end

section

/-!
## Noetherianity over a local time stalk

The smooth time map is locally of finite type over the monic base.
The incidence family over the stalk is proper over this noetherian ring.
-/

set_option autoImplicit false

namespace CycleQ2IncidenceTimeTrace

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceRelativeSpread (Time timeMap timeMap_smooth)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw monicBase MonicRing)

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (x : Time toRaw V)

theorem time_stalk_noetherian : IsNoetherianRing ((Time toRaw V).presheaf.stalk x) := by
  have : IsLocallyNoetherian monicBase :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of MonicRing)))
  have := timeMap_smooth toRaw V
  have := SmoothOfRelativeDimension.smooth 1 (timeMap toRaw V)
  have := LocallyOfFiniteType.isLocallyNoetherian (timeMap toRaw V)
  infer_instance

theorem family_noetherian {B : Type} [CommRing B] [IsNoetherianRing B]
    (a : Spec (CommRingCat.of B) ⟶ Time toRaw V) : NoetherianSpace (family t V a) := by
  have := overTime_proper t V a
  have : CompactSpace (family t V a) :=
    QuasiCompact.compactSpace_of_compactSpace (overTime t V a)
  have : IsNoetherian (family t V a) :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (overTime t V a) }
  infer_instance

theorem family_stalk_noetherian :
    NoetherianSpace (family t V ((Time toRaw V).fromSpecStalk x)) :=
  @family_noetherian t V ((Time toRaw V).presheaf.stalk x) _ (time_stalk_noetherian V x)
    ((Time toRaw V).fromSpecStalk x)

end CycleQ2IncidenceTimeTrace

#print axioms CycleQ2IncidenceTimeTrace.family_stalk_noetherian

end

section

/-!
## The gradient cover over the local time ring

On the marked fiber the gradient opens contain the known affine cover.
Properness makes the image of their common complement closed. Since it
misses the closed point of the local base it is empty.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTimeTrace

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceRelativeSpread (Time)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2CartierGermProjective (gradCover grad_eq)
open CycleQ2FiniteCechOrbitPullback (cover_top)
open CycleQ2RelativeColumn (markedIndex)
open IsLocalRing (closedPoint specializes_closedPoint)

private theorem eq_top_of_closed_fiber {B k : Type} [CommRing B] [IsLocalRing B] [Field k]
    {X Y : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of B)} [IsProper p] {l : Y ⟶ X}
    {q : Y ⟶ Spec (CommRingCat.of k)} (r : B →+* k) (hr : Function.Surjective r)
    (h : IsPullback l q p (Spec.map (CommRingCat.ofHom r)))
    (U : X.Opens) (hU : l ⁻¹ᵁ U = ⊤) : U = ⊤ := by
  have : IsLocalHom (CommRingCat.ofHom r).hom := IsLocalHom.of_surjective _ hr
  apply top_unique
  intro x _
  by_contra hx
  have hclosed := p.isClosedMap _ U.isOpen.isClosed_compl
  obtain ⟨z, hz, he⟩ := (specializes_closedPoint (p x)).mem_closed hclosed ⟨x, hx, rfl⟩
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback h z (closedPoint k)
    (he.trans (Spec_closedPoint (f := CommRingCat.ofHom r)).symm)
  have hyU : y ∈ l ⁻¹ᵁ U := by rw [hU]; trivial
  exact hz (show z ∈ U from hy ▸ (show l.base y ∈ U from hyU))

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
    {B : Type} [CommRing B] [IsLocalRing B] (a : Spec (CommRingCat.of B) ⟶ Time toRaw V)
    (v : B →+* DualNumber ℂ) (hv : Spec.map (CommRingCat.ofHom v) ≫ a = tangent V hV)

include hv in
/-- The gradient opens cover the entire family over a local time base carrying
the marked tangent. -/
theorem grad_cover : (⨆ i, grad t V a i) = ⊤ := by
  have := overTime_proper t V a
  refine eq_top_of_closed_fiber (residue v) (residue_surjective V hV a v hv)
    (seedLift_isPullback t V hV a v hv) _ ?_
  have hc : (⨆ i, gradCover t V hV i) = ⊤ :=
    cover_top _ _ (cover_top _ _ CycleQ2MarkedGradientCover.cover)
  let u := Spec.map (CommRingCat.ofHom v)
  have hg (i) : germLift t V hV a u hv ⁻¹ᵁ grad t V a (markedIndex i) = gradCover t V hV i := by
    unfold grad
    rw [← Scheme.Hom.comp_preimage, germLift_project]
    exact grad_eq t V hV i
  have ht : germLift t V hV a u hv ⁻¹ᵁ (⨆ i, grad t V a i) = ⊤ := by
    rw [Scheme.Hom.preimage_iSup]
    apply top_unique
    rw [← hc]
    exact iSup_le fun i ↦ (hg i).ge.trans (le_iSup (fun j ↦
      germLift t V hV a u hv ⁻¹ᵁ grad t V a j) (markedIndex i))
  rw [seedLift, Scheme.Hom.comp_preimage, ht, Scheme.Hom.preimage_top]

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.grad_cover

end

section

/-!
## Choosing a pencil on the closed time fiber

Over a local base, a generating linear system on a proper smooth curve
contains a pair of sections with no common zero. We choose the pair on
the closed fiber and use properness to extend the cover to the family.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2LocalTimePencil

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open CycleQ2OneDimensionalClosedSubsets (finite_closed_avoiding_generics)
open CycleQ2PencilTimeNeighborhood (timeOpen preimage_le)
open CycleQ2ProjectiveLineStructure (structureMap)

section Avoidance

variable {k R A E : Type} [Field k] [Infinite k] [CommRing R] [Algebra k R]
  [CommRing A] [Algebra R A] [AddCommGroup E] [Module R E] [Module k E] [IsScalarTower k R E]
  (𝒜 : ℕ → Submodule R A) [GradedRing 𝒜] (L : E →ₗ[R] A)
  {X : Scheme.{0}} (q : X ⟶ Proj 𝒜)
  (hq : ∀ x : X, ∃ a, q x ∈ Proj.basicOpen 𝒜 (L a))

include k hq in
private theorem avoid (S : Set X) (hS : S.Finite) :
    ∃ a, ∀ x ∈ S, q x ∈ Proj.basicOpen 𝒜 (L a) := by
  classical
  let : Finite S := hS.to_subtype
  let bad : S → Subspace k E := fun x =>
    (((q x.val).asHomogeneousIdeal.toIdeal.restrictScalars R).comap L).restrictScalars k
  by_contra! hn
  have hc : (⋃ x : S, (bad x : Set E)) = Set.univ := by
    refine Set.eq_univ_of_forall fun a => ?_
    obtain ⟨x, hx, h⟩ := hn a
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, not_not.mp h⟩
  obtain ⟨x, hx⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
  obtain ⟨a, ha⟩ := hq x.val
  exact ha (show a ∈ bad x from hx.symm ▸ Submodule.mem_top)

include k hq in
theorem cover_curve [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1) :
    ∃ a b, ∀ x : X, q x ∈ Proj.basicOpen 𝒜 (L a) ⊔ Proj.basicOpen 𝒜 (L b) := by
  obtain ⟨a, ha⟩ := avoid (k := k) 𝒜 L q hq (genericPoints X)
    (genericPoints.finite NoetherianSpace.finite_irreducibleComponents)
  let U := q ⁻¹ᵁ Proj.basicOpen 𝒜 (L a)
  have hf : (U : Set X)ᶜ.Finite :=
    finite_closed_avoiding_generics hdim U.isOpen.isClosed_compl
      (fun x hx h => h (ha x hx))
  obtain ⟨b, hb⟩ := avoid (k := k) 𝒜 L q hq (U : Set X)ᶜ hf
  exact ⟨a, b, fun x => or_iff_not_imp_left.mpr (hb x)⟩

end Avoidance

section Family

variable {B : Type} [CommRing B] [IsLocalRing B] {Z : Scheme.{0}}
  (p : Z ⟶ Spec (CommRingCat.of B)) [IsProper p] [SmoothOfRelativeDimension 1 p]

omit [SmoothOfRelativeDimension 1 p] [IsLocalRing B] in
private theorem noetherian_fiber (x : Spec (CommRingCat.of B)) : IsNoetherian (p.fiber x) := by
  have : LocallyOfFiniteType (p.fiberToSpecResidueField x) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p _)
      (inferInstance : LocallyOfFiniteType p)
  let K := (Spec (CommRingCat.of B)).residueField x
  have : IsLocallyNoetherian (Spec K) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of K)))
  have : IsLocallyNoetherian (p.fiber x) :=
    LocallyOfFiniteType.isLocallyNoetherian (p.fiberToSpecResidueField x)
  exact ⟨⟩

omit [IsLocalRing B] in
theorem closed_fiber_dimension (x : Spec (CommRingCat.of B)) :
    topologicalKrullDim (p.fiber x) ≤ 1 := by
  let r := p.fiberToSpecResidueField x
  have : SmoothOfRelativeDimension 1 r :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p _)
      (inferInstance : SmoothOfRelativeDimension 1 p)
  have : LocallyOfFiniteType r :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p _)
      (inferInstance : LocallyOfFiniteType p)
  have := noetherian_fiber p x
  have : SmoothOfRelativeDimension 1 (𝟙 (p.fiber x) ≫ r) := by rw [Category.id_comp]; infer_instance
  exact CycleQ2CurveTopologicalDimension.dim_le_one _ fun U =>
    CycleQ2CurveChartDimension.chart_dimension (K := (Spec (CommRingCat.of B)).residueField x)
      (𝟙 _) r U.2

/-- A basepoint-free linear system on the local family admits a single
finite pencil over the time ring. -/
theorem exists_finite_pencil {k R A E : Type} [Field k] [Infinite k] [CommRing R] [Algebra k R]
    [CommRing A] [Algebra R A] [AddCommGroup E] [Module R E] [Module k E] [IsScalarTower k R E]
    (𝒜 : ℕ → Submodule R A) [GradedRing 𝒜] (L : E →ₗ[R] A)
    {d : ℕ} (hd : 0 < d) (hL : ∀ a, L a ∈ 𝒜 d)
    (s : Proj 𝒜 ⟶ Spec (CommRingCat.of k)) (q : Z ⟶ Proj 𝒜) [IsAffineHom q]
    (hq : ∀ z : Z, ∃ a, q z ∈ Proj.basicOpen 𝒜 (L a))
    (c : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of k)) (h : p ≫ c = q ≫ s) :
    ∃ π : Z ⟶ pullback c (structureMap k), IsFinite π ∧ π ≫ pullback.fst _ _ = p := by
  let x : Spec (CommRingCat.of B) := IsLocalRing.closedPoint B
  have := noetherian_fiber p x
  obtain ⟨a, b, hab⟩ := cover_curve (k := k) 𝒜 L (p.fiberι x ≫ q)
    (fun y => hq (p.fiberι x y)) (closed_fiber_dimension p x)
  let O := Proj.basicOpen 𝒜 (L a) ⊔ Proj.basicOpen 𝒜 (L b)
  have hx : x ∈ timeOpen p q O := by
    rintro ⟨z, hn, hz⟩
    have hz' : z ∈ Set.range (p.fiberι x) := by rw [p.range_fiberι]; exact hz
    obtain ⟨y, rfl⟩ := hz'
    exact hn (hab y)
  refine exists_finite_of_cover c p 𝒜 s q h (hL a) (hL b) hd hd fun z => ?_
  exact preimage_le p q O (show p z ∈ timeOpen p q O from
    (IsLocalRing.specializes_closedPoint (p z)).mem_open (timeOpen p q O).isOpen hx)

open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericSexticGradient (CoeffRing)

/-- On the weighted threefold the four coordinates of degree one generate
on the entire curve as soon as its image misses the vertex. -/
theorem exists_weight_one_pencil {k R : Type} [Field k] [Infinite k] [CommRing R] [Algebra k R]
    (φ : CoeffRing →+* R) (s : threefold φ ⟶ Spec (CommRingCat.of k))
    (q : Z ⟶ threefold φ) [IsAffineHom q]
    (hq : ∀ z : Z, φ vertexCoefficient ∉ (toBase φ (q z)).asIdeal)
    (c : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of k)) (h : p ≫ c = q ≫ s) :
    ∃ π : Z ⟶ pullback c (structureMap k), IsFinite π ∧ π ≫ pullback.fst _ _ = p := by
  let L : (Fin 4 → R) →ₗ[R] cone φ :=
    { toFun := fun a => ∑ i : Fin 4, a i • coord φ i.castSucc
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul] }
  have hL (a : Fin 4 → R) : L a ∈ grade φ 1 :=
    show ∑ i : Fin 4, a i • coord φ i.castSucc ∈ grade φ 1 from
      (grade φ 1).sum_mem fun i _ => (grade φ 1).smul_mem (a i) (weightOne_mem_grade φ i)
  let q' : Z ⟶ Proj (grade φ) := q
  have : IsAffineHom q' := ‹IsAffineHom q›
  refine exists_finite_pencil p (grade φ) L (d := 1) (by decide) hL s q' ?_ c h
  intro z
  obtain ⟨i, hi⟩ := CycleQ2NativeGenericSmooth.weightOne_at_point φ (q z) (hq z)
  refine ⟨Pi.single i 1, ?_⟩
  have he : L (Pi.single i 1) = coord φ i.castSucc := by simp [L, Pi.single_apply]
  rw [he]
  exact hi

end Family

end CycleQ2LocalTimePencil
end

#print axioms CycleQ2LocalTimePencil.exists_weight_one_pencil

end

section

/-!
## A common finite pencil on the local incidence family

The monic slice excludes the weight-two vertex on every time fiber.
The resulting pencil has affine inverse images of both standard charts,
and its projection to the local base is the given time map.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2IncidenceTimeCurve (SexticRing)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceRelativeSpread (Time timeMap curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice
  (toRaw MonicRing rawToMonic toRaw_over)
open CycleQ2GeometricHodgeThreefold (toBase vertexCoefficient)
open CycleQ2RelativeColumn (coefficients)
open CycleQ2ProjectiveLineStructure (structureMap)
open CycleQ2AffineResidueEvaluation (specBase)

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens)
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  {B : Type} [CommRing B] (a : Spec (CommRingCat.of B) ⟶ Time toRaw V)

private theorem rawTime_vertex : rawTime V a (coefficients vertexCoefficient) = 1 := by
  have he : rawToMonic (coefficients vertexCoefficient) = 1 := by
    apply IsFractionRing.injective MonicRing (FractionRing MonicRing)
    rw [map_one]
    exact CycleQ2MonicGenericAmbientChart.genericCoeff_vertex
  rw [rawTime, RingHom.comp_apply, he, map_one]

private theorem avoids_of_eq_one {X Y : Scheme.{0}} {R : Type} [CommRing R]
    (p : X ⟶ Spec (CommRingCat.of B)) (q : X ⟶ Y) (s : Y ⟶ Spec (CommRingCat.of R))
    (u : R →+* B) (h : p ≫ Spec.map (CommRingCat.ofHom u) = q ≫ s)
    (r : R) (hr : u r = 1) (z : X) : r ∉ (s (q z)).asIdeal := by
  have hp : s (q z) = Spec.map (CommRingCat.ofHom u) (p z) :=
    congrArg (fun f : X ⟶ Spec (CommRingCat.of R) => f z) h.symm
  rw [hp]
  change u r ∉ (p z).asIdeal
  rw [hr]
  exact fun hm => (p z).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hm)

theorem projection_avoids_vertex (z : family t V a) :
    coefficients vertexCoefficient ∉ (toBase coefficients (projection t V a z)).asIdeal :=
  avoids_of_eq_one (overTime t V a) (projection t V a) (toBase coefficients)
    (rawTime V a) (rawTime_over t V a) (coefficients vertexCoefficient) (rawTime_vertex V a) z

variable [Algebra ℂ B]
  (hB : specBase ℂ B = a ≫ timeMap toRaw V ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ MonicRing)))

include hB in
private theorem time_over_complex :
    overTime t V a ≫ specBase ℂ B =
      projection t V a ≫ toBase coefficients ≫ specBase ℂ SexticRing := by
  have he : Spec.map (CommRingCat.ofHom (rawTime V a)) ≫ specBase ℂ SexticRing =
      specBase ℂ B := by
    rw [rawTime_spec, hB]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => (a ≫ timeMap toRaw V) ≫ f) toRaw_over).trans (Category.assoc _ _ _))
  rw [← he, ← Category.assoc, rawTime_over]
  exact Category.assoc _ _ _

include hs hB in
/-- One finite map works on the entire local family and commutes with the
time projection, including after passage to either the closed or generic fiber. -/
theorem exists_time_pencil [IsLocalRing B] :
    ∃ π : family t V a ⟶ pullback (specBase ℂ B) (structureMap ℂ),
      IsFinite π ∧ π ≫ pullback.fst _ _ = overTime t V a := by
  have := overTime_proper t V a
  have : SmoothOfRelativeDimension 1 (overTime t V a) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback a (curveMap toRaw V t)).flip hs
  have := projection_affine t V a
  exact CycleQ2LocalTimePencil.exists_weight_one_pencil (overTime t V a)
    coefficients (toBase coefficients ≫ specBase ℂ SexticRing) (projection t V a)
    (projection_avoids_vertex t V a) (specBase ℂ B) (time_over_complex t V a hB)

end CycleQ2IncidenceTimeTrace
end

#print axioms CycleQ2IncidenceTimeTrace.exists_time_pencil

end
