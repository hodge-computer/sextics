import Proposal.IncidenceTraceExtensionField
import Proposal.MarkedCoefficientTime

/-!
# The marked differential in the function field of the proper curve

Use the common open in the generic fiber of the marked time chart and the
normalized parameter curve. Every relative differential on this chart gives
a rational differential regular at all points of the common open. The specified
marked value detects nonvanishing in the very same function field used for
extension over the boundary.

Prepared for fqlx with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceTraceExtension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections
open CycleQ2CurveOpenGermComparison
open CycleQ2MarkedTimeDifferential (chartAlgebra)
open CycleQ2MarkedCoefficient
open scoped KaehlerDifferential

attribute [local instance] topNonempty

section Lift

variable {R A B K F : Type} [CommRing R] [CommRing A] [CommRing B] [Field K] [Field F]
  [Algebra R A] [Algebra R K] [Algebra R F] [Algebra K B] [Algebra K F] [Algebra A F]
  [IsScalarTower R A F] [IsScalarTower R K F]

private theorem differential_lift (f : B →ₐ[K] F) (b : B) :
    deRhamMap f 1 ((exteriorPower.oneEquiv B Ω[B⁄K]).symm (KaehlerDifferential.D K B b)) =
      (exteriorPower.oneEquiv F Ω[F⁄K]).symm (KaehlerDifferential.D K F (f b)) := by
  apply Subtype.ext
  simp [exteriorPower.oneEquiv_symm_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_apply, deRhamAlgMap_ι, kaehlerMap_D]

/-- The individual coefficients and generators are already on the common open.
This does not require affineness of the common open. -/
private theorem form_lift (f : B →ₐ[K] F)
    (hf : ∀ a : A, ∃ b : B, f b = algebraMap A F a) (ω : Ω[A⁄R]) :
    ∃ η : deRhamModule K B 1, deRhamMap f 1 η =
      (exteriorPower.oneEquiv F Ω[F⁄K]).symm (KaehlerDifferential.map R K A F ω) := by
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := hf a
    rw [KaehlerDifferential.map_D, ← hb]
    exact ⟨_, differential_lift f b⟩
  · exact ⟨0, by rw [map_zero, map_zero, map_zero]⟩
  · rintro _ _ _ _ ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by rw [map_add, hu, hv, map_add, map_add]⟩
  · rintro a x _ ⟨u, hu⟩
    obtain ⟨b, hb⟩ := hf a
    exact ⟨b • u, by rw [deRhamMap_smul, hu, hb, map_smul, ← algebraMap_smul F a, map_smul]⟩

end Lift

open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing toRaw)
open CycleQ2LiteralIncidenceRelativeSpread (Time timeMap)
open CycleQ2LiteralIncidenceGenericModel (inclusion projection genericMorphism)
open CycleQ2LiteralIncidenceGenericSmoothCurve (testMap)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2SeedSectionAffineInjective (ChartRegular)

local notation "K" => FractionRing MonicRing

variable (V : parameterScheme.Opens) {U : (Time toRaw V).Opens} (hU : IsAffineOpen U)
  [IsIntegral U.toScheme] [IsIntegral ((testMap V) ⁻¹ᵁ U).toScheme]
  {C D : Scheme.{0}} [IsIntegral C] [Nonempty D]
  (c : C ⟶ Spec (CommRingCat.of K)) (j : D ⟶ C) [IsOpenImmersion j]
  (v : D ⟶ ((testMap V) ⁻¹ᵁ U).toScheme) [IsOpenImmersion v]

local notation "p" => timeMap toRaw V

/-- Section ring of the integral time chart through the marked point. -/
abbrev markedRing (V : parameterScheme.Opens) (U : (Time toRaw V).Opens) : CommRingCat :=
  Γ(Time toRaw V, U)

local notation "A" => markedRing V U
local notation "F" => GenericField c

private theorem marked_square (U : (Time toRaw V).Opens) :
    IsPullback (((testMap V) ⁻¹ᵁ U).ι ≫ inclusion V ≫ projection V)
      ((testMap V) ∣_ U) genericMorphism (U.ι ≫ p) := by
  let b := CycleQ2LiteralIncidenceRelativeNormalization.openInclusion V
  let q := CycleQ2LiteralIncidenceRelativeNormalization.normalizedMap V
  have ht := (IsPullback.of_hasPullback (pullback.snd genericMorphism q) b).flip.paste_vert
    (IsPullback.of_hasPullback genericMorphism q).flip
  have hw := (isPullback_morphismRestrict (testMap V) U).paste_vert ht
  simpa only [b, q, CycleQ2LiteralIncidenceRelativeNormalization.open_over] using hw.flip

local instance coefficientAlgebra : Algebra MonicRing F :=
  ((algebraMap K F).comp (algebraMap MonicRing K)).toAlgebra

local instance coefficientTower : IsScalarTower MonicRing K F :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The ordinary germ of the pullback of a function on the marked time chart. -/
@[instance_reducible] def markedAlgebra : Algebra A F :=
  ((toTargetField c j ⊤).toRingHom.comp
    ((Scheme.ΓSpecIso A).inv ≫ (v ≫ ((testMap V) ∣_ U) ≫ hU.isoSpec.hom).appTop).hom).toAlgebra

include hU in
theorem marked_fractionRing
    (hv : v ≫ ((testMap V) ⁻¹ᵁ U).ι ≫ inclusion V ≫ projection V = j ≫ c) :
    letI := chartAlgebra p U
    letI := markedAlgebra V hU c j v
    IsFractionRing A F ∧ IsScalarTower MonicRing A F := by
  let := chartAlgebra p U
  obtain ⟨α, hα, ht, ha⟩ :=
    chart_fractionRing p hU (((testMap V) ⁻¹ᵁ U).ι ≫ inclusion V ≫ projection V)
      ((testMap V) ∣_ U) (marked_square V U) c j v hv
  have he : α = markedAlgebra V hU c j v := by
    apply Algebra.algebra_ext
    intro a
    exact ha a
  subst α
  exact ⟨hα, ht⟩

/-- Map a regular relative form on the integral time chart to the actual
function field of the normalized curve. -/
def markedForm (hv : v ≫ ((testMap V) ⁻¹ᵁ U).ι ≫ inclusion V ≫ projection V = j ≫ c) :
    letI := chartAlgebra p U
    Ω[A⁄MonicRing] → deRhamModule K F 1 := by
  let := chartAlgebra p U
  let := markedAlgebra V hU c j v
  let : IsScalarTower MonicRing A F := (marked_fractionRing V hU c j v hv).2
  exact genericOneForm V (U := U) F

variable (hv : v ≫ ((testMap V) ⁻¹ᵁ U).ι ≫ inclusion V ≫ projection V = j ≫ c)

/-- The rational form is regular on the entire test open. -/
theorem markedForm_regularOn :
    letI := chartAlgebra p U
    ∀ (ω : Ω[A⁄MonicRing]) (x : C), x ∈ j.opensRange →
      RegularAt c x (markedForm V hU c j v hv ω) := by
  let := chartAlgebra p U
  let := markedAlgebra V hU c j v
  let : IsScalarTower MonicRing A F := (marked_fractionRing V hU c j v hv).2
  intro ω x hx
  have hf (a : A) : ∃ b, toTargetField c j ⊤ b = algebraMap A F a :=
    ⟨(v ≫ ((testMap V) ∣_ U) ≫ hU.isoSpec.hom).appTop ((Scheme.ΓSpecIso A).inv a), rfl⟩
  obtain ⟨η, hη⟩ := form_lift (toTargetField c j ⊤) hf ω
  have he : genericForm c j η = markedForm V hU c j v hv ω := hη
  rw [← he]
  exact regularAt_of_mem c j η hx

variable (hV : seedBasePoint ∈ V)
  (e : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ U.toScheme) (he : e ≫ U.ι = tangent V hV)
  (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (reg : ∀ i, ChartRegular t i)

theorem markedForm_ne_zero :
    letI := chartAlgebra p U
    ∀ ω : Ω[A⁄MonicRing], tangentValue V hV hU e he ω = markedCoefficient t ht V hV reg →
      markedForm V hU c j v hv ω ≠ 0 := by
  let := chartAlgebra p U
  let := markedAlgebra V hU c j v
  let : IsFractionRing A F := (marked_fractionRing V hU c j v hv).1
  let : IsScalarTower MonicRing A F := (marked_fractionRing V hU c j v hv).2
  exact genericOneForm_ne_zero_of_marked V hV hU e he t ht reg F

end CycleQ2IncidenceTraceExtension

#print axioms CycleQ2IncidenceTraceExtension.marked_fractionRing
#print axioms CycleQ2IncidenceTraceExtension.markedForm_ne_zero
#print axioms CycleQ2IncidenceTraceExtension.markedForm_regularOn
