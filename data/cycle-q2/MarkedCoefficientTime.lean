import Proposal.GeometricMarkedTimeDifferential
import Mathlib.RingTheory.Flat.TorsionFree
import Proposal.GeometricMarkedParameterSpread
import Proposal.MarkedCoefficient

/-!
# Evaluating a regular time form on the marked graph tangent

On an affine neighborhood through which the seed tangent factors, the
second dual-number component differentiates over the monic coefficients.
It sends the original time coordinate to one. A regular form with the
computed marked graph coefficient therefore survives generic base change.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2MarkedCoefficient

open CategoryTheory AlgebraicGeometry KaehlerDifferential
open CycleQ2MarkedTimeDifferential (chartAlgebra affine_time_injective)
open scoped TensorProduct

section Algebra

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (u : A →+* DualNumber ℂ)
    (hu : ∀ r : R, (u (algebraMap R A r)).snd = 0)

private def baseValue : A →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp u

include hu in
/-- The functional on relative differentials given by the infinitesimal
component of the ring map of a dual-number point. -/
def evaluateDual : Ω[A⁄R] →+ ℂ := by
  letI := (baseValue u).toAlgebra
  letI := ((baseValue u).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let d : Derivation R A ℂ :=
    { toFun := fun x => (u x).snd
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r x => by
        change (u (r • x)).snd = r • (u x).snd
        rw [Algebra.smul_def, map_mul, DualNumber.snd_mul, hu, zero_mul, add_zero]
        rfl
      map_one_eq_zero' := by change (u 1).snd = 0; rw [map_one]; rfl
      leibniz' := fun x y => by
        change (u (x * y)).snd = (u x).fst * (u y).snd + (u y).fst * (u x).snd
        rw [map_mul, DualNumber.snd_mul, mul_comm (u x).snd] }
  exact d.liftKaehlerDifferential.toAddMonoidHom

theorem evaluateDual_D (x : A) :
    evaluateDual u hu (D R A x) = (u x).snd := by
  unfold evaluateDual
  simp only [LinearMap.toAddMonoidHom_coe, Derivation.liftKaehlerDifferential_comp_D]
  rfl

end Algebra

open scoped nonZeroDivisors

/-- The function-field map on one-forms is injective for a smooth domain
after both the time algebra and coefficient ring pass to fractions. -/
theorem fraction_form_injective (R A K L : Type)
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
    [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [Algebra A L] [IsFractionRing A L] [IsScalarTower R A L] :
    Function.Injective (KaehlerDifferential.map R K A L) := by
  let : IsDomain A := Function.Injective.isDomain (algebraMap A L) (IsFractionRing.injective A L)
  let := Algebra.FormallyUnramified.of_isLocalization (Rₘ := K) R⁰
  have h₁ := (IsLocalizedModule.injective_iff_isRegular A⁰ (KaehlerDifferential.map R R A L)).mpr
    (fun r => Module.Flat.isSMulRegular_of_isRegular
      (isRegular_iff_ne_zero.mpr (nonZeroDivisors.ne_zero r.property)))
  let g := KaehlerDifferential.map R K L L
  have h₂ : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    rw [← KaehlerDifferential.range_mapBaseChange]
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  have hcomp : (g.restrictScalars A).comp (KaehlerDifferential.map R R A L) =
      KaehlerDifferential.map R K A L := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change g (KaehlerDifferential.map R R A L (D R A a)) =
      KaehlerDifferential.map R K A L (D R A a)
    simp only [g, KaehlerDifferential.map_D, Algebra.algebraMap_self_apply]
  rw [← hcomp]
  exact h₂.comp h₁

section Affine

variable {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ Spec (CommRingCat.of R))
  {U : X.Opens} (hU : IsAffineOpen U) (e : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ U.toScheme)

/-- The map of rings of a dual-number point of an affine open. -/
def dualPoint : Γ(X, U) →+* DualNumber ℂ :=
  (Spec.preimage (e ≫ hU.isoSpec.hom)).hom

private theorem dualPoint_over (b : R →+* ℂ)
    (he : e ≫ U.ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫
      Spec.map (CommRingCat.ofHom b)) :
    letI := chartAlgebra p U
    ∀ r : R, (dualPoint hU e (algebraMap R Γ(X,U) r)).snd = 0 := by
  let := chartAlgebra p U
  have hle : U ≤ p ⁻¹ᵁ ⊤ := by simp
  have hc : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X,U))) = hU.fromSpec ≫ p := by
    change Spec.map ((Scheme.ΓSpecIso _).inv ≫ p.appLE ⊤ U hle) = _
    rw [Spec.map_comp, ← IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _) hU hle,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have hd : Spec.map (CommRingCat.ofHom (dualPoint hU e)) = e ≫ hU.isoSpec.hom :=
    Spec.map_preimage _
  have hs : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X,U)) ≫ CommRingCat.ofHom (dualPoint hU e)) =
      Spec.map (CommRingCat.ofHom b ≫ CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) := by
    rw [Spec.map_comp, Spec.map_comp, hd, hc, ← he]
    simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc]
  intro r
  have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hs)) r
  exact congrArg TrivSqZeroExt.snd h

end Affine

open CycleQ2LiteralIncidenceRelativeSpread (Time timeMap timeMap_smooth)
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing toRaw seedPoint seedPoint_toRaw monicSeedEval)
open CycleQ2LiteralIncidenceRelativeCylinder (tangent_over_coefficients tangent_to_incidence)
open CycleQ2MarkedParameterSpread (tangent)
open CycleQ2IncidenceEtaleParameter (parameterScheme ParameterAlgebra)
open CycleQ2IncidenceTimeCurve (parameterToSextics)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2IncidenceFirstOrder (firstOrderParameterPoint firstOrderMap firstOrderMap_traceParameter)
open CycleQ2IncidenceTraceFamily (TraceRing traceParameter)
open CycleQ2SeedSectionAffineInjective (ChartRegular)

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] CycleQ2IncidenceTimeCurve.timeParameterCommRing

variable (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  {U : (Time toRaw V).Opens} (hU : IsAffineOpen U)
  (e : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ U.toScheme) (he : e ≫ U.ι = tangent V hV)

abbrev chartRing (W : (Time toRaw V).Opens) := Γ(Time toRaw V, W)

local notation "A" => chartRing V U
abbrev chartProjection : Time toRaw V ⟶ Spec (CommRingCat.of MonicRing) := timeMap toRaw V
local notation "p" => chartProjection V
local notation "K" => FractionRing MonicRing

/-- Evaluation on the given lift of the seed tangent to the time chart. -/
def tangentValue :
    letI := chartAlgebra p U
    Ω[A⁄MonicRing] →+ ℂ := by
  letI := chartAlgebra p U
  refine evaluateDual (dualPoint hU e) (dualPoint_over p hU e monicSeedEval ?_)
  erw [← Category.assoc, he]
  exact tangent_over_coefficients toRaw V seedPoint seedPoint_toRaw hV

/-- The original time parameter restricted to the chosen chart. -/
def timeCoordinate : A :=
  (Spec.preimage (hU.fromSpec ≫ CategoryTheory.Limits.pullback.snd toRaw
      (V.ι ≫ parameterToSextics) ≫ V.ι)).hom
    (algebraMap TraceRing ParameterAlgebra traceParameter)

include he in
theorem dualPoint_timeCoordinate :
    dualPoint hU e (timeCoordinate V hU) = DualNumber.eps := by
  let q := CategoryTheory.Limits.pullback.snd toRaw (V.ι ≫ parameterToSextics) ≫ V.ι
  have h : (e ≫ hU.isoSpec.hom) ≫ hU.fromSpec ≫ q = firstOrderParameterPoint := by
    simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, he]
    exact tangent_to_incidence toRaw V seedPoint seedPoint_toRaw hV
  have hs := congrArg Spec.preimage h
  erw [Spec.preimage_comp (e ≫ hU.isoSpec.hom), firstOrderParameterPoint, Spec.preimage_map] at hs
  exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom hs)
    (algebraMap TraceRing ParameterAlgebra traceParameter)).trans firstOrderMap_traceParameter

theorem tangentValue_timeCoordinate :
    letI := chartAlgebra p U
    tangentValue V hV hU e he (D MonicRing A (timeCoordinate V hU)) = 1 := by
  let := chartAlgebra p U
  unfold tangentValue
  rw [evaluateDual_D, dualPoint_timeCoordinate V hV hU e he]
  rfl

/-- The marked value on an actual regular form detects nonvanishing over
the generic monic coefficient field. -/
theorem generic_ne_zero_of_marked (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (reg : ∀ i, ChartRegular t i) :
    letI := chartAlgebra p U
    ∀ ω : Ω[A⁄MonicRing], tangentValue V hV hU e he ω = markedCoefficient t ht V hV reg →
      KaehlerDifferential.map MonicRing K A (A ⊗[MonicRing] K) ω ≠ 0 := by
  let := chartAlgebra p U
  let : Smooth p := (timeMap_smooth toRaw V).smooth
  intro ω hω hz
  have h := affine_time_injective p U hU
  have hw : ω = 0 := h (hz.trans (map_zero _).symm)
  exact markedCoefficient_ne_zero t ht V hV reg (hω.symm.trans (by rw [hw, map_zero]))

/-- The same detection result directly in the function field of the
proper time curve, via its identification with the chart fraction field. -/
theorem genericField_ne_zero_of_marked (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (reg : ∀ i, ChartRegular t i) (L : Type) [Field L] [Algebra MonicRing L]
    [Algebra K L] [IsScalarTower MonicRing K L] :
    letI := chartAlgebra p U
    ∀ [Algebra A L] [IsFractionRing A L] [IsScalarTower MonicRing A L],
      ∀ ω : Ω[A⁄MonicRing], tangentValue V hV hU e he ω = markedCoefficient t ht V hV reg →
        KaehlerDifferential.map MonicRing K A L ω ≠ 0 := by
  let := chartAlgebra p U
  let : Smooth p := (timeMap_smooth toRaw V).smooth
  let : Algebra.Smooth MonicRing A :=
    RingHom.Smooth.comp
      (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv))
      ((p).smooth_appLE (isAffineOpen_top _) hU (by simp))
  intro _ _ _ ω hω hz
  have hw : ω = 0 := fraction_form_injective MonicRing A K L (hz.trans (map_zero _).symm)
  exact markedCoefficient_ne_zero t ht V hV reg (hω.symm.trans (by rw [hw, map_zero]))

open HodgeComputer.CechDeRham

/-- Restrict a regular coefficient-relative differential to the function
field, expressed in degree one of the ordinary de Rham complex. -/
def genericOneForm (L : Type) [Field L] [Algebra MonicRing L] [Algebra K L]
    [IsScalarTower MonicRing K L] :
    letI := chartAlgebra p U
    ∀ [Algebra A L] [IsScalarTower MonicRing A L], Ω[A⁄MonicRing] → deRhamModule K L 1 := by
  letI := chartAlgebra p U
  intro _ _ ω
  exact (exteriorPower.oneEquiv L Ω[L⁄K]).symm (KaehlerDifferential.map MonicRing K A L ω)

theorem genericOneForm_ne_zero_of_marked (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (reg : ∀ i, ChartRegular t i) (L : Type) [Field L] [Algebra MonicRing L]
    [Algebra K L] [IsScalarTower MonicRing K L] :
    letI := chartAlgebra p U
    ∀ [Algebra A L] [IsFractionRing A L] [IsScalarTower MonicRing A L],
      ∀ ω : Ω[A⁄MonicRing], tangentValue V hV hU e he ω = markedCoefficient t ht V hV reg →
        genericOneForm V (U := U) L ω ≠ 0 := by
  let := chartAlgebra p U
  intro _ _ _ ω hω hz
  apply genericField_ne_zero_of_marked V hV hU e he t ht reg L ω hω
  exact (exteriorPower.oneEquiv L Ω[L⁄K]).symm.injective (hz.trans (map_zero _).symm)

end CycleQ2MarkedCoefficient
end

#print axioms CycleQ2MarkedCoefficient.tangentValue_timeCoordinate
#print axioms CycleQ2MarkedCoefficient.generic_ne_zero_of_marked
#print axioms CycleQ2MarkedCoefficient.genericField_ne_zero_of_marked
#print axioms CycleQ2MarkedCoefficient.genericOneForm_ne_zero_of_marked
