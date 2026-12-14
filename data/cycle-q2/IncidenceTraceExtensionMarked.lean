import Proposal.IncidenceTraceExtension
import Proposal.GeometricAffineResidueEvaluation
import Proposal.GeometricMarkedTimeDifferential
import Proposal.MarkedCoefficientTime

/-!
# The marked differential on the completed parameter curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The function field of the complete parameter curve on the marked chart

The two open immersions of the common test scheme identify the function fields
over the coefficient field. Localizing the marked chart at nonzero coefficients
before taking its fraction field does not change that field.
-/

noncomputable section
namespace CycleQ2IncidenceTraceExtension

open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections
open CycleQ2AffineResidueEvaluation CycleQ2CurveOpenGermComparison

attribute [local instance] topNonempty

section Generic

variable {k : Type} [Field k] {D Y : Scheme.{0}} [IsIntegral D] [IsIntegral Y]
  (f : D ⟶ Y) [IsOpenImmersion f]
  {s : D ⟶ Spec (CommRingCat.of k)} {p : Y ⟶ Spec (CommRingCat.of k)}

private def genericPull : Y.functionField ≃+* D.functionField :=
  ((eqToIso (congrArg Y.presheaf.stalk (genericPoint_eq_of_isOpenImmersion f).symm)) ≪≫
    asIso (f.stalkMap (genericPoint D))).commRingCatIsoToRingEquiv

omit [IsIntegral Y] in
private theorem transport_germ {x y : Y} (e : x = y) (a : Γ(Y, ⊤)) :
    eqToHom (congrArg Y.presheaf.stalk e) (Y.presheaf.germ ⊤ x trivial a) =
      Y.presheaf.germ ⊤ y trivial a := by
  subst y
  rfl

private theorem genericPull_germ (a : Γ(Y, ⊤)) :
    genericPull f (Y.germToFunctionField ⊤ a) = D.germToFunctionField ⊤ (f.appTop a) := by
  change f.stalkMap (genericPoint D)
    (eqToHom (congrArg Y.presheaf.stalk (genericPoint_eq_of_isOpenImmersion f).symm)
      (Y.presheaf.germ ⊤ (genericPoint Y) trivial a)) = _
  rw [transport_germ (genericPoint_eq_of_isOpenImmersion f).symm]
  exact f.germ_stalkMap_apply ⊤ (genericPoint D) trivial a

private theorem genericPull_top (hf : f ≫ p = s) (a : Sec p ⊤) :
    genericPull f (toField p ⊤ a) = toField s ⊤ (secPullback hf (le_preimage_top f ⊤) a) := by
  refine (genericPull_germ f a).trans ?_
  exact congrArg (D.germToFunctionField ⊤) (ConcreteCategory.congr_hom f.app_eq_appLE a)

/-- Generic pullback by an open immersion over the original field. -/
def fieldPull (hf : f ≫ p = s) : GenericField p ≃ₐ[k] GenericField s where
  toRingEquiv := genericPull f
  commutes' a := by
    refine (genericPull_top f hf (algebraMap k (Sec p ⊤) a)).trans ?_
    rw [AlgHom.commutes, AlgHom.commutes]

theorem fieldPull_apply (hf : f ≫ p = s) (a : Sec p ⊤) :
    fieldPull f hf (toField p ⊤ a) =
      toField s ⊤ (secPullback hf (le_preimage_top f ⊤) a) := by
  exact genericPull_top f hf a

theorem fieldPull_target (p : Y ⟶ Spec (CommRingCat.of k))
    (a : Sec (f ≫ p) ⊤) :
    fieldPull f (s := f ≫ p) rfl (toTargetField p f ⊤ a) = toField (f ≫ p) ⊤ a := by
  let e := imageSections p f ⊤
  obtain ⟨b, rfl⟩ := e.surjective a
  have h : toTargetField p f ⊤ (e b) = toField p (f ''ᵁ ⊤) b := by
    change toField p (f ''ᵁ ⊤) (e.symm (e b)) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [h]
  have hh : f (genericPoint D) ∈ f ''ᵁ (⊤ : D.Opens) := ⟨genericPoint D, trivial, rfl⟩
  change f.stalkMap (genericPoint D)
    (eqToHom (congrArg Y.presheaf.stalk (genericPoint_eq_of_isOpenImmersion f).symm)
      (Y.presheaf.germ _ (genericPoint Y) _ b)) = _
  have he {x y : Y} (e' : x = y) (h₁ : x ∈ f ''ᵁ (⊤ : D.Opens)) (h₂ : y ∈ f ''ᵁ (⊤ : D.Opens)) :
      eqToHom (congrArg Y.presheaf.stalk e') (Y.presheaf.germ _ x h₁ b) =
        Y.presheaf.germ _ y h₂ b := by subst y; rfl
  refine (congrArg (f.stalkMap (genericPoint D))
    (he (genericPoint_eq_of_isOpenImmersion f).symm _ hh)).trans ?_
  refine (f.germ_stalkMap_apply _ _ hh b).trans ?_
  exact (TopCat.Presheaf.germ_res_apply D.presheaf
    (homOfLE (Scheme.Hom.preimage_image_eq f (⊤ : D.Opens)).ge) (genericPoint D)
    trivial (f.app _ b)).symm

end Generic

section Common

variable {k B : Type} [Field k] [CommRing B] [IsDomain B] [Algebra k B]
  {D C : Scheme.{0}} [Nonempty D] [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of k)) (j : D ⟶ C) [IsOpenImmersion j]
  (m : D ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion m]

/-- Pull a function on the affine model through the common open into the
function field of the complete curve. -/
def throughOpen (hm : m ≫ specBase k B = j ≫ c) : B →ₐ[k] GenericField c :=
  letI := isIntegral_of_isOpenImmersion j
  (fieldPull j (s := j ≫ c) rfl).symm.toAlgHom.comp
    ((fieldPull m hm).toAlgHom.comp ((toField (specBase k B) ⊤).comp
      (sectionEquiv k B).toAlgHom))

/-- The induced map exhibits the curve's actual function field as the fraction
field of the affine model. -/
theorem throughOpen_fractionRing (hm : m ≫ specBase k B = j ≫ c) :
    letI : Algebra B (GenericField c) := (throughOpen c j m hm).toRingHom.toAlgebra
    IsFractionRing B (GenericField c) := by
  let : IsIntegral D := isIntegral_of_isOpenImmersion j
  let p := specBase k B
  let E := (fieldPull m hm).trans (fieldPull j (s := j ≫ c) rfl).symm
  let : Algebra B (GenericField p) :=
    ((toField p ⊤).comp (sectionEquiv k B).toAlgHom).toRingHom.toAlgebra
  let : Algebra (Sec p ⊤) (GenericField p) := (toField p ⊤).toRingHom.toAlgebra
  let : IsFractionRing (Sec p ⊤) (GenericField p) :=
    functionField_isFractionRing_of_isAffineOpen _ _ (isAffineOpen_top _)
  let : IsFractionRing B (GenericField p) :=
    IsFractionRing.of_ringEquiv_left (sectionEquiv k B).toRingEquiv fun _ => rfl
  let : Algebra B (GenericField c) := (throughOpen c j m hm).toRingHom.toAlgebra
  let e : GenericField p ≃ₐ[B] GenericField c :=
    { toRingEquiv := E.toRingEquiv, commutes' := fun _ => rfl }
  exact IsFractionRing.of_algEquiv e

theorem throughOpen_apply (hm : m ≫ specBase k B = j ≫ c) (b : B) :
    throughOpen c j m hm b =
      toTargetField c j ⊤ (m.appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b)) := by
  let : IsIntegral D := isIntegral_of_isOpenImmersion j
  apply (fieldPull j (s := j ≫ c) rfl).injective
  refine Eq.trans ?_ (fieldPull_target j c
    (m.appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b))).symm
  refine ((fieldPull j (s := j ≫ c) rfl).apply_symm_apply
    (fieldPull m hm (toField (specBase k B) ⊤ (sectionEquiv k B b)))).trans ?_
  refine (fieldPull_apply m hm (sectionEquiv k B b)).trans ?_
  exact congrArg (D.germToFunctionField ⊤)
    (ConcreteCategory.congr_hom m.appLE_eq_app ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b))

end Common

private theorem fraction_of_localization {A B F : Type} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Field F] [Algebra A B] [Algebra A F] [Algebra B F]
    [IsScalarTower A B F] (S : Submonoid A) [IsLocalization S B] [IsFractionRing B F] :
    IsFractionRing A F := by
  have hS : S ≤ nonZeroDivisors A := by
    intro x hx
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro he
    have hu := (IsLocalization.map_units B ⟨x, hx⟩).ne_zero
    exact hu ((congrArg (algebraMap A B) he).trans (map_zero _))
  have h := IsLocalization.localization_localization_isLocalization_of_has_all_units
    S (nonZeroDivisors B) F (fun _ hu => mem_nonZeroDivisors_iff_ne_zero.mpr hu.ne_zero)
  have he : (nonZeroDivisors B).comap (algebraMap A B) = nonZeroDivisors A := by
    ext a
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero,
      mem_nonZeroDivisors_iff_ne_zero, map_ne_zero_iff _ (IsLocalization.injective B hS)]
  rw [he] at h
  exact h

section Tensor

open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A]
  {C D : Scheme.{0}} [IsIntegral C] [Nonempty D]
local notation "K" => FractionRing R
local notation "T" => A ⊗[R] K

/-- A chart map to the generic fiber determines a fraction field structure
before extending the coefficients. The last equation fixes its value on
each section of the original chart. -/
theorem tensor_fractionRing [IsDomain (T)]
    (c : C ⟶ Spec (CommRingCat.of (K))) (j : D ⟶ C) [IsOpenImmersion j]
    (m : D ⟶ Spec (CommRingCat.of (T))) [IsOpenImmersion m]
    (hm : m ≫ specBase (K) (T) = j ≫ c)
    [Algebra R (GenericField c)] [IsScalarTower R (K) (GenericField c)] :
    ∃ _ : Algebra A (GenericField c),
      IsFractionRing A (GenericField c) ∧ IsScalarTower R A (GenericField c) ∧
      ∀ a : A, algebraMap A (GenericField c) a = toTargetField c j ⊤
        ((m ≫ Spec.map (CommRingCat.ofHom (algebraMap A (T)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) := by
  let F := GenericField c
  let g := throughOpen c j m hm
  let : Algebra (T) F := g.toRingHom.toAlgebra
  let : IsFractionRing (T) F := throughOpen_fractionRing c j m hm
  let : IsScalarTower (K) (T) F := IsScalarTower.of_algebraMap_eq fun b => (g.commutes b).symm
  let : IsScalarTower R (T) F := IsScalarTower.to₁₃₄ R (K) (T) F
  let α : Algebra A F := (g.toRingHom.comp (algebraMap A (T))).toAlgebra
  let : IsScalarTower A (T) F := IsScalarTower.of_algebraMap_eq (R := A) (S := T) (A := F) fun _ => rfl
  let S := Algebra.algebraMapSubmonoid A (nonZeroDivisors R)
  let : IsLocalization S (T) := IsLocalization.tensor (K) (nonZeroDivisors R)
  refine ⟨α, fraction_of_localization (B := T) S, IsScalarTower.to₁₂₄ R A (T) F, ?_⟩
  intro a
  refine (throughOpen_apply c j m hm (algebraMap A (T) a)).trans ?_
  apply congrArg (toTargetField c j ⊤)
  have he := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A (T)))
  rw [Scheme.Hom.comp_appTop]
  exact ConcreteCategory.congr_hom (congrArg (fun u => u ≫ m.appTop) he) a

end Tensor

section Chart

open CycleQ2MarkedTimeDifferential
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R : Type} [CommRing R] [IsDomain R] {X Z C D : Scheme.{0}}
  [IsIntegral C] [IsIntegral Z] [Nonempty D] (p : X ⟶ Spec (CommRingCat.of R))
  {U : X.Opens} (hU : IsAffineOpen U) [IsIntegral U.toScheme]

local notation "K" => FractionRing R

/-- The same chart fraction field over the coefficient slice, with the map of
functions computed by the two given open immersions on their shared domain. -/
theorem chart_fractionRing
    (π : Z ⟶ Spec (CommRingCat.of (K))) (q : Z ⟶ U.toScheme)
    (hpb : IsPullback π q (Spec.map (CommRingCat.ofHom (algebraMap R (K)))) (U.ι ≫ p))
    (c : C ⟶ Spec (CommRingCat.of (K))) (j : D ⟶ C) [IsOpenImmersion j]
    (v : D ⟶ Z) [IsOpenImmersion v] (hv : v ≫ π = j ≫ c)
    [Algebra R (GenericField c)] [IsScalarTower R (K) (GenericField c)] :
    letI := chartAlgebra p U
    ∃ _ : Algebra Γ(X, U) (GenericField c),
      IsFractionRing Γ(X, U) (GenericField c) ∧ IsScalarTower R Γ(X, U) (GenericField c) ∧
      ∀ a : Γ(X, U), algebraMap Γ(X, U) (GenericField c) a = toTargetField c j ⊤
        ((v ≫ q ≫ hU.isoSpec.hom).appTop ((Scheme.ΓSpecIso Γ(X, U)).inv a)) := by
  let := chartAlgebra p U
  let T := Γ(X, U) ⊗[R] K
  let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) T))
  have hT : IsPullback (specBase (K) T) (f ≫ hU.isoSpec.inv)
      (Spec.map (CommRingCat.ofHom (algebraMap R (K)))) (U.ι ≫ p) :=
    (affine_time_fiber_square p U hU).flip
  let e := IsPullback.isoIsPullback _ _ hpb hT
  let : IsDomain Γ(X, U) := (affine_isIntegral_iff _).mp (IsIntegral.of_isIso hU.isoSpec.hom)
  let : IsDomain T := (affine_isIntegral_iff _).mp (IsIntegral.of_isIso e.hom)
  let m := v ≫ e.hom
  have hm : m ≫ specBase (K) T = j ≫ c := by
    rw [show m = v ≫ e.hom from rfl, Category.assoc,
      show e.hom ≫ specBase (K) T = π from IsPullback.isoIsPullback_hom_fst _ _ hpb hT, hv]
  have hq : m ≫ f = v ≫ q ≫ hU.isoSpec.hom := by
    have he : e.hom ≫ f ≫ hU.isoSpec.inv = q :=
      IsPullback.isoIsPullback_hom_snd _ _ hpb hT
    simp only [m, ← he, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨α, hF, ht, ha⟩ := tensor_fractionRing (R := R) (A := Γ(X, U)) c j m hm
  refine ⟨α, hF, ht, ?_⟩
  intro a
  rw [← hq]
  exact ha a

end Chart

end CycleQ2IncidenceTraceExtension

end

/-!
## The marked differential in the function field of the proper curve

Use the common open in the generic fiber of the marked time chart and the
normalized parameter curve. Every relative differential on this chart gives
a rational differential regular at all points of the common open. The specified
marked value detects nonvanishing in the very same function field used for
extension over the boundary.
-/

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

end
