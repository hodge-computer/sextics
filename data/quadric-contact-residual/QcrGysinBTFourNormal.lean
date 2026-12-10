import Mathlib.RingTheory.LocalProperties.Reduced
import Proposal.QcrGysinBTNormalCup

/-!
# Four-normal charts and component differential-trace descent

This module retains the all-component curve trace, transports supported cups,
lifts the incidence equations before imposing the hypersurface equation, and
constructs the affine translation at a split component point.

The overlap reduction is conditional on `OverlapGeometry`. The compatible
four-normal logarithmic cocycle for the actual cup and the invertible transition
from the lifted incidence equations to the translated point coordinates are not
constructed here. The four-normal coefficient-descent theorem explicitly takes
the constant-term and split-sum identities as hypotheses.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrPfaffianFamily (PfaffianField)

namespace QcrGysinBTFourNormal

def finiteCurveTrace
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    deRhamModule GenericField (RatFunc PfaffianField) 3 :=
  ∑ P ∈ curveMaximalIdeals.attach,
    let D := curveTraceDataOfPrime P.1 ((mem_curveMaximalIdeals P.1).mp P.2)
    finiteDiffTrace GenericField (RatFunc PfaffianField) D.E 3
      (deRhamMap D.generic 3 theta)

theorem residueClass_finiteCurveTrace
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    ratFuncResidueClass (finiteCurveTrace theta) =
      embedP (concreteCurveResidue.residue theta) := by
  simp only [finiteCurveTrace, map_sum, concreteCurveResidue, twoOpenResidueSum,
    LinearMap.sum_apply, CurveTraceData.toResidue, TwoOpenResidue.ofFiniteDiffTrace,
    ratFuncResidueClass, LinearMap.comp_apply]
  rfl
abbrev CurveAlt := cechAltComplex curveToK genericCurveAffineCover
def curveClass (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0) :
    H_dR curveToK hCurve 4 :=
  H_dR_equiv curveToK hCurve genericCurveAffineCover 4
    ((cechAltIncl curveToK genericCurveAffineCover).mapH 4 (CurveAlt.mkH 4 z hz))

theorem exists_curve_representative (beta : H_dR curveToK hCurve 4) :
    ∃ (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0), curveClass z hz = beta := by
  let e := ((cechAltIncl_isQuasiIso curveToK genericCurveAffineCover).equiv 4).trans
    (H_dR_equiv curveToK hCurve genericCurveAffineCover 4)
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (CurveAlt.boundariesInCycles 4) (e.symm beta)
  exact ⟨z.1, z.2, (congrArg e hz).trans (e.apply_symm_apply beta)⟩
theorem curveTrace_curveClass
    (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0)
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
      3 (curveAltTopSlot z).val) :
    curveTrace_dR (curveClass z hz) = ratFuncResidueClass (finiteCurveTrace L.θ₀inf) := by
  rw [show curveTrace_dR (curveClass z hz) = curveAltTraceFour z from curveTrace_dR_mkH z hz]
  change curveTraceClass genericCurveAffineCover
    ((cechFormComplex curveToK genericCurveAffineCover 3).mkH 1
      (curveAltTopSlot z).val (twoOpenAltOne_closed 3 (curveAltTopSlot z))) = _
  rw [curveTraceClass_mkH genericCurveAffineCover _ _ L]
  exact (residueClass_finiteCurveTrace L.θ₀inf).symm

theorem restrictedCurveTrace_apply (alpha : H_dR sX hX 4) :
    restrictedCurveTrace alpha =
      curveTrace_dR (H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha) := by
  unfold restrictedCurveTrace
  rfl

/-- The changed standard trace of the actual supported cup after divisor Gysin. -/
def changedStdIncidenceTrace (alpha : H_dR sX hX 4) : H_dR sP hP 2 :=
  kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projChangedStdResidue
        (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
          rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
          (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
            (hProjectiveOpen projectiveCurveComplement) hAmbient hUC (incidenceSupportedCup alpha)))

attribute [local irreducible] changedStdIncidenceTrace

def OverlapGeometry : Prop :=
  ∃ u : GenericFieldˣ,
    ∀ (alpha : H_dR sX hX 4)
      (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0),
      curveClass z hz = H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha →
      ∀ L : TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
        3 (curveAltTopSlot z).val,
      changedStdIncidenceTrace alpha =
        (u : GenericField) • ratFuncResidueClass (finiteCurveTrace L.θ₀inf)

theorem component_differentialTrace_eq_of_split (D : CurveTraceData) :
    let N := IntermediateField.normalClosure (RatFunc PfaffianField) D.E
      (AlgebraicClosure (RatFunc PfaffianField))
    let : Algebra GenericField N :=
      ((algebraMap (RatFunc PfaffianField) N).comp
        (algebraMap GenericField (RatFunc PfaffianField))).toAlgebra
    let : IsScalarTower GenericField (RatFunc PfaffianField) N :=
      IsScalarTower.of_algebraMap_eq (R := GenericField) (S := RatFunc PfaffianField) (A := N) (fun _ ↦ rfl)
    ∀ (omega : deRhamModule GenericField D.E 3)
      (theta : deRhamModule GenericField (RatFunc PfaffianField) 3),
      deRhamMap (IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField) N) 3 theta =
        ∑ sigma : D.E →ₐ[RatFunc PfaffianField] N,
          deRhamMap (sigma.restrictScalars GenericField) 3 omega →
      theta = finiteDiffTrace GenericField (RatFunc PfaffianField) D.E 3 omega := by
  let N := IntermediateField.normalClosure (RatFunc PfaffianField) D.E
    (AlgebraicClosure (RatFunc PfaffianField))
  let : Algebra GenericField N :=
    ((algebraMap (RatFunc PfaffianField) N).comp
      (algebraMap GenericField (RatFunc PfaffianField))).toAlgebra
  let : IsScalarTower GenericField (RatFunc PfaffianField) N :=
    IsScalarTower.of_algebraMap_eq (R := GenericField) (S := RatFunc PfaffianField) (A := N) (fun _ ↦ rfl)
  dsimp only
  intro omega theta hsplit
  exact differentialTrace_eq_of_split_values (fun sigma ↦ sigma)
    (trace_eq_sum_normalClosure (RatFunc PfaffianField) D.E) 3 omega theta hsplit

theorem curveFiberAlgebra_isReduced : _root_.IsReduced curveFiberAlgebra := by
  change _root_.IsReduced (Localization curveFiberSubmonoid)
  infer_instance

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] curveClass finiteCurveTrace

private theorem factor_of_representatives
    {A B C T U : Type} (sm : U → T → T)
    (r : A → B) (tr : B → T) (cl : C → Prop)
    (rep : ∀ z, cl z → B) (Lift : ∀ z, cl z → Type)
    (ev : ∀ z hz, Lift z hz → T) (f out : A → T)
    (hout : ∀ a, tr (r a) = out a)
    (hr : ∀ b, ∃ z hz, rep z hz = b)
    (hl : ∀ z hz, Nonempty (Lift z hz))
    (he : ∀ z hz L, tr (rep z hz) = ev z hz L)
    (hg : ∃ u : U, ∀ a z hz, rep z hz = r a →
      ∀ L, f a = sm u (ev z hz L)) :
    ∃ u : U, ∀ a, f a = sm u (out a) := by
  obtain ⟨u, hu⟩ := hg
  refine ⟨u, fun a ↦ ?_⟩
  obtain ⟨z, hz, hrep⟩ := hr (r a)
  obtain ⟨L⟩ := hl z hz
  exact (hu a z hz hrep L).trans
    (congrArg (sm u)
      ((he z hz L).symm.trans ((congrArg tr hrep).trans (hout a))))

private theorem curveLift_exists (z : CurveAlt.obj 4) (_hz : CurveAlt.d 4 z = 0) :
    Nonempty (TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
      3 (curveAltTopSlot z).val) :=
  exists_twoOpen_overlap_form curveToK curveOpen0_isAffine curveOpen1_isAffine
    genericCurveAffineCover.open_ genericCurveAffineCover.isAffine
    genericCurveAffineCover.covers 3 (curveAltTopSlot z).val
    (twoOpenAltOne_closed 3 (curveAltTopSlot z))

/-- Extract one unit before choosing a representative or an overlap lift. -/
theorem exists_changedStdResidue_of_overlap (h : OverlapGeometry) :
    ∃ u : GenericFieldˣ, ∀ alpha : H_dR sX hX 4,
      changedStdIncidenceTrace alpha =
        (u : GenericField) • restrictedCurveTrace alpha := by
  exact factor_of_representatives
    (fun (u : GenericFieldˣ) (b : H_dR sP hP 2) ↦ (u : GenericField) • b)
    (fun alpha ↦ H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha)
    curveTrace_dR (fun z : CurveAlt.obj 4 ↦ CurveAlt.d 4 z = 0) curveClass
    (fun z _ ↦ TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
      3 (curveAltTopSlot z).val)
    (fun _ _ L ↦ ratFuncResidueClass (finiteCurveTrace L.θ₀inf))
    changedStdIncidenceTrace
    restrictedCurveTrace (fun alpha ↦ (restrictedCurveTrace_apply alpha).symm)
    exists_curve_representative curveLift_exists curveTrace_curveClass h

section SupportedCupNaturality

variable {K : Type} [CommRing K]
variable {X₁ U₁ X₂ U₂ : Scheme.{0}}
variable [X₁.IsSeparated] [U₁.IsSeparated] [X₂.IsSeparated] [U₂.IsSeparated]
variable {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
variable {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
variable {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂}
variable (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
variable (CX₁ : FinAffineCover X₁) (CU₁ : FinAffineCover U₁)
variable (CX₂ : FinAffineCover X₂) (CU₂ : FinAffineCover U₂)
variable (ρ₁ : Fin CU₁.m → Fin CX₁.m) (hρ₁ : ∀ i, CU₁.open_ i ≤ j₁ ⁻¹ᵁ CX₁.open_ (ρ₁ i))
variable (ρ₂ : Fin CU₂.m → Fin CX₂.m) (hρ₂ : ∀ i, CU₂.open_ i ≤ j₂ ⁻¹ᵁ CX₂.open_ (ρ₂ i))
variable (fX : KChainMap (cechDeRhamComplex sX₁ CX₁) (cechDeRhamComplex sX₂ CX₂))
variable (fU : KChainMap (cechDeRhamComplex sU₁ CU₁) (cechDeRhamComplex sU₂ CU₂))
variable (hsq : (pullbackChainMap hj₂ CU₂ CX₂ ρ₂ hρ₂).comp fX =
  fU.comp (pullbackChainMap hj₁ CU₁ CX₁ ρ₁ hρ₁))

omit [X₁.IsSeparated] [U₁.IsSeparated] [X₂.IsSeparated] [U₂.IsSeparated] in
/-- Cup naturality retains both entries of the support mapping fiber. -/
theorem supportCupPairing_natural
    (hX : ∀ a b x y, fX.f (a + b) (cechCupInt sX₁ CX₁ a b x y) =
      cechCupInt sX₂ CX₂ a b (fX.f a x) (fX.f b y))
    (hU : ∀ a b x y, fU.f (a + b) (cechCupInt sU₁ CU₁ a b x y) =
      cechCupInt sU₂ CU₂ a b (fU.f a x) (fU.f b y))
    (a b : ℤ) (x : (supportComplex hj₁ CX₁ CU₁ ρ₁ hρ₁).H a)
    (y : (cechDeRhamComplex sX₁ CX₁).H b) :
    (KComplex.fibMap fX fU hsq).mapH (a + b)
        ((supportCupPairing hj₁ CX₁ CU₁ ρ₁ hρ₁).mapH a b x y) =
      (supportCupPairing hj₂ CX₂ CU₂ ρ₂ hρ₂).mapH a b
        ((KComplex.fibMap fX fU hsq).mapH a x) (fX.mapH b y) := by
  apply KComplex.fibRightPairing_natural
    (pullbackChainMap hj₁ CU₁ CX₁ ρ₁ hρ₁) (pullbackChainMap hj₂ CU₂ CX₂ ρ₂ hρ₂)
    (cechGradedPairing sX₁ CX₁)
    ((cechGradedPairing sU₁ CU₁).precompRight (pullbackChainMap hj₁ CU₁ CX₁ ρ₁ hρ₁))
    (cechGradedPairing sX₂ CX₂)
    ((cechGradedPairing sU₂ CU₂).precompRight (pullbackChainMap hj₂ CU₂ CX₂ ρ₂ hρ₂))
    (cechCupInt_pullback hj₁ CX₁ CU₁ ρ₁ hρ₁)
    (cechCupInt_pullback hj₂ CX₂ CU₂ ρ₂ hρ₂) fX fU fX hsq hX
  intro i k z w
  change fU.f (i + k) (cechCupInt sU₁ CU₁ i k z
    ((pullbackChainMap hj₁ CU₁ CX₁ ρ₁ hρ₁).f k w)) = _
  rw [hU]
  exact congrArg (fun v ↦ cechCupInt sU₂ CU₂ i k (fU.f i z) v)
    (LinearMap.congr_fun (congrArg (fun f ↦ f.f k) hsq) w).symm

/-- Canonical support transports preserve the cover-level product, including its primitive. -/
theorem supportMapOfCovers_cup_right_of_covers
    (hX₁ : Nonempty (FinAffineCover X₁)) (hU₁ : Nonempty (FinAffineCover U₁))
    (hX₂ : Nonempty (FinAffineCover X₂)) (hU₂ : Nonempty (FinAffineCover U₂))
    (hX : ∀ a b x y, fX.f (a + b) (cechCupInt sX₁ CX₁ a b x y) =
      cechCupInt sX₂ CX₂ a b (fX.f a x) (fX.f b y))
    (hU : ∀ a b x y, fU.f (a + b) (cechCupInt sU₁ CU₁ a b x y) =
      cechCupInt sU₂ CU₂ a b (fU.f a x) (fU.f b y))
    (a b : ℕ) (x : H_dR_support hj₁ hX₁ hU₁ (Int.ofNat a))
    (y : H_dR sX₁ hX₁ (Int.ofNat b)) :
    supportMapOfCovers hj₁ hj₂ hX₁ hU₁ hX₂ hU₂ CX₁ CU₁ CX₂ CU₂ ρ₁ hρ₁ ρ₂ hρ₂
        fX fU hsq (Int.ofNat (a + b))
        (H_dR_support_cup_right_of_covers hj₁ CX₁ CU₁ ρ₁ hρ₁ hX₁ hU₁ a b x y) =
      H_dR_support_cup_right_of_covers hj₂ CX₂ CU₂ ρ₂ hρ₂ hX₂ hU₂ a b
        (supportMapOfCovers hj₁ hj₂ hX₁ hU₁ hX₂ hU₂ CX₁ CU₁ CX₂ CU₂ ρ₁ hρ₁ ρ₂ hρ₂
          fX fU hsq (Int.ofNat a) x)
        (H_dR_equiv sX₂ hX₂ CX₂ (Int.ofNat b)
          (fX.mapH (Int.ofNat b) ((H_dR_equiv sX₁ hX₁ CX₁ (Int.ofNat b)).symm y))) := by
  let x' := (H_dR_support_equiv hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ (Int.ofNat a)).symm x
  let y' := (H_dR_equiv sX₁ hX₁ CX₁ (Int.ofNat b)).symm y
  change H_dR_support_equiv hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ (Int.ofNat (a + b))
      ((KComplex.fibMap fX fU hsq).mapH (Int.ofNat (a + b))
        ((H_dR_support_equiv hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ (Int.ofNat (a + b))).symm
          (H_dR_support_equiv hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ (Int.ofNat (a + b))
            ((supportCupPairing hj₁ CX₁ CU₁ ρ₁ hρ₁).mapH (Int.ofNat a) (Int.ofNat b) x' y')))) =
    H_dR_support_equiv hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ (Int.ofNat (a + b))
      ((supportCupPairing hj₂ CX₂ CU₂ ρ₂ hρ₂).mapH (Int.ofNat a) (Int.ofNat b)
        ((H_dR_support_equiv hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ (Int.ofNat a)).symm
          (H_dR_support_equiv hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ (Int.ofNat a)
            ((KComplex.fibMap fX fU hsq).mapH (Int.ofNat a) x')))
        ((H_dR_equiv sX₂ hX₂ CX₂ (Int.ofNat b)).symm
          (H_dR_equiv sX₂ hX₂ CX₂ (Int.ofNat b) (fX.mapH (Int.ofNat b) y'))))
  erw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  exact congrArg (H_dR_support_equiv hj₂ hX₂ hU₂ CX₂ CU₂ ρ₂ hρ₂ (Int.ofNat (a + b)))
    (supportCupPairing_natural hj₁ hj₂ CX₁ CU₁ CX₂ CU₂ ρ₁ hρ₁ ρ₂ hρ₂ fX fU hsq
      hX hU (Int.ofNat a) (Int.ofNat b)
      ((H_dR_support_equiv hj₁ hX₁ hU₁ CX₁ CU₁ ρ₁ hρ₁ (Int.ofNat a)).symm x)
      ((H_dR_equiv sX₁ hX₁ CX₁ (Int.ofNat b)).symm y))

end SupportedCupNaturality

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap

private theorem quasiIso_equiv_apply {K : Type} [CommRing K]
    {A B : KComplex K} {f : KChainMap A B} (h : f.IsQuasiIso) (n : ℤ) (x : A.H n) :
    h.equiv n x = f.mapH n x := rfl

private theorem cup_common_refinement
    {K A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : Type} [CommRing K]
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup A₃] [Module K A₃] [AddCommGroup C₁] [Module K C₁]
    [AddCommGroup C₂] [Module K C₂] [AddCommGroup C₃] [Module K C₃]
    (eA₁ : A₁ ≃ₗ[K] A₃) (eA₂ : A₂ ≃ₗ[K] A₃) (eC₁ : C₁ ≃ₗ[K] C₃) (eC₂ : C₂ ≃ₗ[K] C₃)
    (f₁ : B₁ → B₃) (f₂ : B₂ → B₃)
    (P₁ : A₁ → B₁ → C₁) (P₂ : A₂ → B₂ → C₂) (P₃ : A₃ → B₃ → C₃)
    (h₁ : ∀ x y, eC₁ (P₁ x y) = P₃ (eA₁ x) (f₁ y))
    (h₂ : ∀ x y, eC₂ (P₂ x y) = P₃ (eA₂ x) (f₂ y))
    (x : A₁) (y : B₁) (y₂ : B₂) (hy : f₁ y = f₂ y₂) :
    eC₂.symm (eC₁ (P₁ x y)) = P₂ (eA₂.symm (eA₁ x)) y₂ := by
  apply eC₂.injective
  rw [LinearEquiv.apply_symm_apply, h₁, h₂, LinearEquiv.apply_symm_apply, hy]

/-- Changing both affine covers preserves the complete supported cup. -/
theorem supportCoverIso_cup {K : Type} [CommRing K]
    {X U : Scheme.{0}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CX₁ CX₂ : FinAffineCover X) (CU₁ CU₂ : FinAffineCover U)
    (ρ₁ : Fin CU₁.m → Fin CX₁.m) (hρ₁ : ∀ i, CU₁.open_ i ≤ j ⁻¹ᵁ CX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CU₂.m → Fin CX₂.m) (hρ₂ : ∀ i, CU₂.open_ i ≤ j ⁻¹ᵁ CX₂.open_ (ρ₂ i))
    (a b : ℤ) (x : (supportComplex hj CX₁ CU₁ ρ₁ hρ₁).H a)
    (y : (cechDeRhamComplex sX CX₁).H b) :
    supportCoverIso hj CX₁ CX₂ CU₁ CU₂ ρ₁ hρ₁ ρ₂ hρ₂ (a + b)
        ((supportCupPairing hj CX₁ CU₁ ρ₁ hρ₁).mapH a b x y) =
      (supportCupPairing hj CX₂ CU₂ ρ₂ hρ₂).mapH a b
        (supportCoverIso hj CX₁ CX₂ CU₁ CU₂ ρ₁ hρ₁ ρ₂ hρ₂ a x)
        (coverIso sX CX₁ CX₂ b y) := by
  let CX₃ := CX₁.interCover CX₂
  let CU₃ := CU₁.interCover CU₂
  let ρ₃ : Fin CU₃.m → Fin CX₃.m := fun k ↦
    finProdFinEquiv (ρ₁ (finProdFinEquiv.symm k).1, ρ₂ (finProdFinEquiv.symm k).2)
  have hρ₃ : ∀ k, CU₃.open_ k ≤ j ⁻¹ᵁ CX₃.open_ (ρ₃ k) := by
    intro k
    dsimp only [CX₃, CU₃, ρ₃, FinAffineCover.interCover]
    simp only [Equiv.symm_apply_apply]
    exact fun _ hx ↦ ⟨hρ₁ _ hx.1, hρ₂ _ hx.2⟩
  unfold supportCoverIso
  dsimp only [LinearEquiv.trans_apply]
  apply cup_common_refinement (K := K)
    (P₁ := fun x y ↦ (supportCupPairing hj CX₁ CU₁ ρ₁ hρ₁).mapH a b x y)
    (P₂ := fun x y ↦ (supportCupPairing hj CX₂ CU₂ ρ₂ hρ₂).mapH a b x y)
    (f₁ := (refinementMap sX CX₁ CX₃ (CX₁.interCoverLeft CX₂) (CX₁.interCoverLeft_le CX₂)).mapH b)
    (f₂ := (refinementMap sX CX₂ CX₃ (CX₁.interCoverRight CX₂) (CX₁.interCoverRight_le CX₂)).mapH b)
    (P₃ := fun x y ↦ (supportCupPairing hj CX₃ CU₃ ρ₃ hρ₃).mapH a b x y)
  · intro x y
    erw [quasiIso_equiv_apply (n := a + b), quasiIso_equiv_apply (n := a)]
    refine supportCupPairing_natural hj hj CX₁ CU₁ CX₃ CU₃ ρ₁ hρ₁ ρ₃ hρ₃ _ _ _ ?_ ?_ a b x y
    · exact cechCupInt_pullback (j := 𝟙 X) (Category.id_comp sX)
        CX₁ CX₃ (CX₁.interCoverLeft CX₂) (CX₁.interCoverLeft_le CX₂)
    · exact cechCupInt_pullback (j := 𝟙 U) (Category.id_comp sU)
        CU₁ CU₃ (CU₁.interCoverLeft CU₂) (CU₁.interCoverLeft_le CU₂)
  · intro x y
    erw [quasiIso_equiv_apply (n := a + b), quasiIso_equiv_apply (n := a)]
    refine supportCupPairing_natural hj hj CX₂ CU₂ CX₃ CU₃ ρ₂ hρ₂ ρ₃ hρ₃ _ _ _ ?_ ?_ a b x y
    · exact cechCupInt_pullback (j := 𝟙 X) (Category.id_comp sX)
        CX₂ CX₃ (CX₁.interCoverRight CX₂) (CX₁.interCoverRight_le CX₂)
    · exact cechCupInt_pullback (j := 𝟙 U) (Category.id_comp sU)
        CU₂ CU₃ (CU₁.interCoverRight CU₂) (CU₁.interCoverRight_le CU₂)
  · rw [refinementMap_mapH_eq_coverIso, refinementMap_mapH_eq_coverIso]
    exact (LinearEquiv.congr_fun (coverIso_trans sX CX₁ CX₂ CX₃ b) y).symm

open QcrGysinClassFinal QcrGysinClassClosing
open QcrCurveSmooth QcrPfaffianSeed QcrCurveIncidence

section IncidenceConnecting

private abbrev incidenceChartSystem := affineIntersectionCoverSystem curveCover
private abbrev incidenceComplementSystem := incidenceChartSystem.complementSystem U_C CW
private abbrev incidenceSupportInclusion := finiteAffineSupportInclusion curveCover U_C CW

/-- The ordered three-dlog class on the actual incidence-chart complement. -/
def curveLocalLogClass (k : Fin curveCover.m) :
    H_dR ((incidenceComplementSystem.open_ (affineChartLabel curveCover k)).ι ≫ sAmbientXL)
      ⟨incidenceComplementSystem.cover (affineChartLabel curveCover k)⟩ 5 :=
  localRegularImmersionLogClassOn (q := 2)
    (j := ambientXL.homOfLE (incidenceSupportInclusion.open_le (affineChartLabel curveCover k)))
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (affineChartLabel_isAffine_top curveCover k) (curveModelGenerators k)
    (curveModelGenerators_complement k) _

/-- The actual supported fundamental class restricts to the positive three-dlog connecting class. -/
theorem gammaSupported_restrict_connecting (k : Fin curveCover.m) :
    finiteAffineSupportRestrict curveCover U_C CW sAmbientXL hAmbient hUC 6 k
        QcrGysinClassClosing.gammaSupported =
      H_dR_support_connecting
        (j := ambientXL.homOfLE (incidenceSupportInclusion.open_le (affineChartLabel curveCover k)))
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        ⟨incidenceChartSystem.cover (affineChartLabel curveCover k)⟩
        ⟨incidenceComplementSystem.cover (affineChartLabel curveCover k)⟩ 6 (curveLocalLogClass k) :=
  (gammaSupported_restrict k).trans
    (localRegularImmersionClassOn_eq_connecting (q := 2)
      (j := ambientXL.homOfLE (incidenceSupportInclusion.open_le (affineChartLabel curveCover k)))
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (affineChartLabel_isAffine_top curveCover k) (curveModelGenerators k)
      (curveModelGenerators_complement k) _ _)

end IncidenceConnecting

/-- Remove normalization while retaining the hypersurface and incidence coordinates. -/
def fourNormalIndex : Fin 4 → Fin 5 := Fin.cons 0 (fun k : Fin 3 ↦ k.succ.succ)

private theorem exists_seven_basis_after_normalization
    {A : Type} [CommRing A] [Algebra GenericField A]
    (t : Fin 5 → A) (b : Module.Basis (Fin 8) A (KaehlerDifferential GenericField A))
    (hb : ∀ i : Fin 5, b (Fin.castAdd 3 i) = KaehlerDifferential.D GenericField A (t i)) :
    ∃ c : Module.Basis (Fin 7) (A ⧸ Ideal.span {t 1})
        (KaehlerDifferential GenericField (A ⧸ Ideal.span {t 1})),
      ∀ i : Fin 4, c (Fin.castAdd 3 i) =
        KaehlerDifferential.D GenericField (A ⧸ Ideal.span {t 1})
          (algebraMap A (A ⧸ Ideal.span {t 1}) (t (fourNormalIndex i))) := by
  let b' := b.reindex (Equiv.swap (0 : Fin 8) 1)
  have hzero : b' 0 = KaehlerDifferential.D GenericField A (t 1) := by
    have h1 : Fin.castAdd 3 (1 : Fin 5) = (1 : Fin 8) := rfl
    simpa only [b', Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left]
      using (congrArg b h1).symm.trans (hb 1)
  obtain ⟨c, hc⟩ := exists_kaehlerBasis_quotient_coordinate (t 1) b' hzero
  refine ⟨c, fun i ↦ ?_⟩
  have hidx : (Equiv.swap (0 : Fin 8) 1) ((Fin.castAdd 3 i).succ) =
      Fin.castAdd 3 (fourNormalIndex i) := by
    fin_cases i <;> decide
  rw [hc, show b' = b.reindex (Equiv.swap (0 : Fin 8) 1) from rfl,
    Module.Basis.reindex_apply, Equiv.symm_swap, hidx, hb, KaehlerDifferential.map_D]

private theorem secondIdeal_le_doubleQuotientKer {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (I J : Ideal A) : J ≤ RingHom.ker (DoubleQuot.quotQuotMkₐ K I J).toRingHom := by
  change J ≤ RingHom.ker (DoubleQuot.quotQuotMk I J)
  rw [DoubleQuot.ker_quotQuotMk]
  exact le_sup_right

private def normalizationFirstMap {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (I J : Ideal A) :
    (A ⧸ J) →ₐ[K] ((A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) :=
  Ideal.Quotient.liftₐ J (DoubleQuot.quotQuotMkₐ K I J)
    (secondIdeal_le_doubleQuotientKer I J)

private theorem normalizationFirstMap_surjective {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (I J : Ideal A) : Function.Surjective (normalizationFirstMap (K := K) I J) :=
  Ideal.Quotient.lift_surjective_of_surjective _ _ (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)

private theorem normalizationFirstMap_ker {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (I J : Ideal A) :
    RingHom.ker (normalizationFirstMap (K := K) I J).toRingHom = J.map (Ideal.Quotient.mk J) ⊔
      I.map (Ideal.Quotient.mk J) := by
  exact (Ideal.ker_quotient_lift (DoubleQuot.quotQuotMk I J)
    (secondIdeal_le_doubleQuotientKer (K := K) I J)).trans
      (by rw [DoubleQuot.ker_quotQuotMk, Ideal.map_sup, sup_comm])

section FourNormalCharts

variable (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
  (hr : r ∈ pivotCurveIndices i j) (v : Fin 6)

/-- The ordered tuple `(F,t₀,t₁,t₂)` before quotienting by `F`. -/
def fourNormalGenerators : Fin 4 → NormalizedPolynomialLocalization a i j hij r hr v :=
  fun k ↦ algebraMap (FormalPolynomialLocalization a i j hij r hr v)
    (NormalizedPolynomialLocalization a i j hij r hr v)
    (formalLocalizedEquations a i j hij r hr v (fourNormalIndex k))

/-- The four equations extend to an absolute cotangent basis over `GenericField`. -/
theorem fourNormalGenerators_coordinates :
    ∃ c : Module.Basis (Fin 7) (NormalizedPolynomialLocalization a i j hij r hr v)
        (KaehlerDifferential GenericField (NormalizedPolynomialLocalization a i j hij r hr v)),
      ∀ k : Fin 4, c (Fin.castAdd 3 k) =
        KaehlerDifferential.D GenericField (NormalizedPolynomialLocalization a i j hij r hr v)
          (fourNormalGenerators a i j hij r hr v k) := by
  obtain ⟨b, hb⟩ := exists_localized_jacobianBasis (ambientJacobianEquations a i j hij r hr) v
    (formalRefinementDenominator a i j hij r hr v) (formalJacobian_isUnit a i j hij r hr v)
  let A := FormalPolynomialLocalization a i j hij r hr v
  let t := formalLocalizedEquations a i j hij r hr v
  suffices ∀ J : Ideal A, J = Ideal.span {t 1} →
      ∃ c : Module.Basis (Fin 7) (A ⧸ J) (KaehlerDifferential GenericField (A ⧸ J)),
        ∀ k : Fin 4, c (Fin.castAdd 3 k) = KaehlerDifferential.D GenericField (A ⧸ J)
          (algebraMap A (A ⧸ J) (t (fourNormalIndex k))) by
    exact this _ (formalNormalizationBaseIdeal_map a i j hij r hr v)
  intro J hJ
  subst J
  exact exists_seven_basis_after_normalization t b hb

private theorem normalizationIdeal_map :
    ((formalNormalizationBaseIdeal a).map
      (algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v))).map
        (Ideal.Quotient.mk (Ideal.span {formalLocalizedEquations a i j hij r hr v 0})) =
      formalNormalizationIdeal a i j hij r hr v := by
  rw [formalNormalizationBaseIdeal_map, Ideal.map_span, Set.image_singleton]
  rfl

/-- The ambient hypersurface map, with its prequotient normal equations retained. -/
def normalizedToAmbient :
    NormalizedPolynomialLocalization a i j hij r hr v →ₐ[GenericField]
      FormalAmbientRefinementRing a i j hij r hr v :=
  (Ideal.quotientEquivAlgOfEq GenericField (normalizationIdeal_map a i j hij r hr v)).toAlgHom.comp
    (normalizationFirstMap (Ideal.span {formalLocalizedEquations a i j hij r hr v 0})
      ((formalNormalizationBaseIdeal a).map
        (algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v))))

theorem normalizedToAmbient_surjective :
    Function.Surjective (normalizedToAmbient a i j hij r hr v) :=
  (Ideal.quotientEquivAlgOfEq GenericField (normalizationIdeal_map a i j hij r hr v)).surjective.comp
    (normalizationFirstMap_surjective _ _)

/-- The sole kernel equation is the retained local hypersurface equation. -/
theorem normalizedToAmbient_ker :
    RingHom.ker (normalizedToAmbient a i j hij r hr v).toRingHom =
      Ideal.span {fourNormalGenerators a i j hij r hr v 0} := by
  let I := Ideal.span {formalLocalizedEquations a i j hij r hr v 0}
  let J := (formalNormalizationBaseIdeal a).map
    (algebraMap SpatialPolynomial (FormalPolynomialLocalization a i j hij r hr v))
  have hI : I.map (Ideal.Quotient.mk J) =
      Ideal.span {fourNormalGenerators a i j hij r hr v 0} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  exact (RingHom.ker_comp_of_injective
    (normalizationFirstMap (K := GenericField) I J).toRingHom
    (Ideal.quotientEquivAlgOfEq GenericField (normalizationIdeal_map a i j hij r hr v)).injective).trans
      ((normalizationFirstMap_ker (K := GenericField) I J).trans
        (by rw [Ideal.map_quotient_self, bot_sup_eq, hI]))

/-- Lifting the three incidence equations through the hypersurface quotient is explicit. -/
theorem normalizedToAmbient_incidence (k : Fin 3) :
    normalizedToAmbient a i j hij r hr v (fourNormalGenerators a i j hij r hr v k.succ) =
      formalAmbientGenerators a i j hij r hr v k := rfl

/-- The same quotient comparison into the actual smooth hypersurface chart. -/
def fourNormalToActual : NormalizedPolynomialLocalization a i j hij r hr v →ₐ[GenericField]
    SmoothAmbientRefinementRing a i j hij r hr v :=
  (formalAmbientEquiv a i j hij r hr v).toAlgHom.comp (normalizedToAmbient a i j hij r hr v)

theorem fourNormalToActual_surjective : Function.Surjective (fourNormalToActual a i j hij r hr v) :=
  (formalAmbientEquiv a i j hij r hr v).surjective.comp
    (normalizedToAmbient_surjective a i j hij r hr v)

theorem fourNormalToActual_ker :
    RingHom.ker (fourNormalToActual a i j hij r hr v).toRingHom =
      Ideal.span {fourNormalGenerators a i j hij r hr v 0} :=
  (RingHom.ker_comp_of_injective (normalizedToAmbient a i j hij r hr v).toRingHom
    (formalAmbientEquiv a i j hij r hr v).injective).trans
    (normalizedToAmbient_ker a i j hij r hr v)

theorem fourNormalToActual_incidence (k : Fin 3) :
    fourNormalToActual a i j hij r hr v (fourNormalGenerators a i j hij r hr v k.succ) =
      smoothAmbientGenerators a i j hij r hr v k := by
  change formalAmbientToActual a i j hij r hr v
    (normalizedToAmbient a i j hij r hr v (fourNormalGenerators a i j hij r hr v k.succ)) = _
  rw [normalizedToAmbient_incidence, formalAmbientToActual_generators]

end FourNormalCharts

private theorem comap_span_cons {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (F : R) (hker : RingHom.ker f = Ideal.span {F})
    (t : Fin 3 → R) :
    (Ideal.span (Set.range (f ∘ t))).comap f = Ideal.span (Set.range (Fin.cons F t)) := by
  have hm : (Ideal.span (Set.range t)).map f = Ideal.span (Set.range (f ∘ t)) := by
    rw [Ideal.map_span, Set.range_comp]
  rw [← hm, Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, hker,
    Fin.range_cons, Ideal.span_insert, sup_comm]

/-- The four lifted equations generate the pullback of the actual projective incidence ideal. -/
theorem fourNormalGenerators_projectiveIncidenceIdeal
    (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    (((iC.ker.comap (smoothAmbientChart a i j hij r hr v)).ideal
      ⟨⊤, isAffineOpen_top _⟩).map
        (Scheme.ΓSpecIso (CommRingCat.of (SmoothAmbientRefinementRing a i j hij r hr v))).hom.hom).comap
          (fourNormalToActual a i j hij r hr v).toRingHom =
      Ideal.span (Set.range (fourNormalGenerators a i j hij r hr v)) := by
  rw [smoothAmbient_curveIdealTop_eq_span]
  have hgen : smoothAmbientGenerators a i j hij r hr v =
      (fourNormalToActual a i j hij r hr v).toRingHom ∘
        Fin.tail (fourNormalGenerators a i j hij r hr v) :=
    funext fun k ↦ (fourNormalToActual_incidence a i j hij r hr v k).symm
  rw [hgen, comap_span_cons _ (fourNormalToActual_surjective a i j hij r hr v) _
    (fourNormalToActual_ker a i j hij r hr v), Fin.cons_self_tail]

section SplitAffineCoordinates

/-- Four coordinates left after fixing the two projection coordinates. -/
def componentAffineCoordinates (D : CurveTraceData) (k : Fin 4) : D.E :=
  D.generic (curveOverlapSecEquiv
    (curveOverlapMap0 (curveAffineQuotient 0 (MvPolynomial.X (Fin.natAdd 2 k)))))

/-- The actual component coordinates at a split embedding. -/
def componentSplitCoordinates (D : CurveTraceData) {N : Type} [CommRing N]
    [Algebra (RatFunc PfaffianField) N] (sigma : D.E →ₐ[RatFunc PfaffianField] N) : Fin 4 → N :=
  sigma ∘ componentAffineCoordinates D

/-- Translation by a point on affine four-space. -/
def fourTranslatedCoordinate {N : Type} [CommRing N] (a : Fin 4 → N) (i : Fin 4) :
    MvPolynomial (Fin 4) N := MvPolynomial.X i - MvPolynomial.C (a i)

def fourAffineTranslation {N : Type} [CommRing N] (a : Fin 4 → N) :
    MvPolynomial (Fin 4) N ≃ₐ[N] MvPolynomial (Fin 4) N :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fourTranslatedCoordinate a))
    (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp [AlgHom.comp_apply, fourTranslatedCoordinate])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp [AlgHom.comp_apply, fourTranslatedCoordinate])

/-- The translation fixes the common base, even for a parameter-dependent point. -/
def fourAffineTranslationOverBase {K N : Type} [CommRing K] [CommRing N] [Algebra K N]
    (a : Fin 4 → N) : MvPolynomial (Fin 4) N ≃ₐ[K] MvPolynomial (Fin 4) N :=
  (fourAffineTranslation a).restrictScalars K

theorem fourAffineTranslation_X {N : Type} [CommRing N] (a : Fin 4 → N) (i : Fin 4) :
    fourAffineTranslation a (MvPolynomial.X i) = fourTranslatedCoordinate a i :=
  MvPolynomial.aeval_X _ _

/-- Translation generates exactly the point ideal, including points with zero coordinates. -/
theorem fourTranslatedPointIdeal_eq_ker {N : Type} [CommRing N] (a : Fin 4 → N) :
    Ideal.span (Set.range (fourTranslatedCoordinate a)) = RingHom.ker (MvPolynomial.eval a) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change MvPolynomial.eval a (fourTranslatedCoordinate a i) = 0
    simp [fourTranslatedCoordinate]
  · intro f hf
    let I := Ideal.span (Set.range (fourTranslatedCoordinate a))
    let q := Ideal.Quotient.mk I
    have hX (i : Fin 4) : q (MvPolynomial.X i) = q (MvPolynomial.C (a i)) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    have hmap : q = q.comp (MvPolynomial.C.comp (MvPolynomial.eval a)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro i
        simpa only [RingHom.comp_apply, MvPolynomial.eval_X] using hX i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (RingHom.congr_fun hmap f).trans (by
      change q (MvPolynomial.C (MvPolynomial.eval a f)) = 0
      rw [show MvPolynomial.eval a f = 0 from hf, map_zero, map_zero])

/-- Absolute differentiation retains the differential of the translating point. -/
theorem fourTranslatedCoordinate_D {K N : Type} [CommRing K] [CommRing N] [Algebra K N]
    (a : Fin 4 → N) (i : Fin 4) :
    KaehlerDifferential.D K (MvPolynomial (Fin 4) N) (fourTranslatedCoordinate a i) =
      KaehlerDifferential.D K (MvPolynomial (Fin 4) N) (MvPolynomial.X i) -
        KaehlerDifferential.map K K N (MvPolynomial (Fin 4) N)
          (KaehlerDifferential.D K N (a i)) := by
  rw [KaehlerDifferential.map_D]
  exact map_sub (KaehlerDifferential.D K (MvPolynomial (Fin 4) N)) _ _

end SplitAffineCoordinates

/-- Coefficient descent for four-normal expansions over the component's normal closure.
The constant-term and split-sum hypotheses are the geometric inputs. -/
theorem component_differentialTrace_eq_of_fourNormal_expansions (D : CurveTraceData) :
    let N := IntermediateField.normalClosure (RatFunc PfaffianField) D.E
      (AlgebraicClosure (RatFunc PfaffianField))
    let : Algebra GenericField N :=
      ((algebraMap (RatFunc PfaffianField) N).comp
        (algebraMap GenericField (RatFunc PfaffianField))).toAlgebra
    let : IsScalarTower GenericField (RatFunc PfaffianField) N :=
      IsScalarTower.of_algebraMap_eq (R := GenericField) (S := RatFunc PfaffianField) (A := N) (fun _ ↦ rfl)
    let R := RingCat.of (ExteriorAlgebra N (KaehlerDifferential GenericField N))
    ∀ (omega : deRhamModule GenericField D.E 3)
      (theta : deRhamModule GenericField (RatFunc PfaffianField) 3)
      (eta : (D.E →ₐ[RatFunc PfaffianField] N) → iteratedLaurentRing R 4),
      (∀ sigma, iteratedLaurentConstant R 4 (eta sigma) =
        (deRhamMap (sigma.restrictScalars GenericField) 3 omega).1) →
      (deRhamMap (IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField) N) 3 theta).1 =
        ∑ sigma, iteratedLaurentResidue R 4 (iteratedDlogCoefficient R 4 * eta sigma) →
      theta = finiteDiffTrace GenericField (RatFunc PfaffianField) D.E 3 omega := by
  let N := IntermediateField.normalClosure (RatFunc PfaffianField) D.E
    (AlgebraicClosure (RatFunc PfaffianField))
  let : Algebra GenericField N :=
    ((algebraMap (RatFunc PfaffianField) N).comp
      (algebraMap GenericField (RatFunc PfaffianField))).toAlgebra
  let : IsScalarTower GenericField (RatFunc PfaffianField) N :=
    IsScalarTower.of_algebraMap_eq (R := GenericField) (S := RatFunc PfaffianField) (A := N) (fun _ ↦ rfl)
  dsimp only
  intro omega theta eta hconst hsplit
  apply component_differentialTrace_eq_of_split D omega theta
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact hsplit.trans (Finset.sum_congr rfl fun sigma _ ↦
    iteratedLaurent_dlog_deRham_residue 4 3
      (deRhamMap (sigma.restrictScalars GenericField) 3 omega) (eta sigma) (hconst sigma))

end QcrGysinBTFourNormal
