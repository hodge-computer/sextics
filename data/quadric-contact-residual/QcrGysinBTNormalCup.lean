import Proposal.QcrGysinBTStdSeal

/-!
# Logarithmic representatives of the actual supported cup

The double mapping fiber below uses the frozen hypersurface divisor data. Its
residue equivalence gives a cohomological logarithmic lift of the actual supported
cup. Residue cancellation with canonical support-cover transports is proved in
the abstract divisor context.

The comparison of these representatives with four-normal coordinate expansions
and the finite differential trace is not established in this module.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBinding
open QcrGysinBT QcrGysinBTFinal QcrGysinBTFinalGlue QcrGysinBTClosing
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue
open QcrHypersurfaceBridge (sX hX)

namespace QcrGysinBTNormalCup

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] QcrHypersurfaceResidue.traceP5 projectiveCurveSupportExcision
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
attribute [local irreducible] supportedResidueChain shiftedDivisorSupportEquiv
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] SmoothDivisorData.logComplex SmoothDivisorData.incl1
attribute [local irreducible] SmoothDivisorData.shift2Z SmoothDivisorData.fibResMap
attribute [local irreducible] SmoothDivisorHom.logPullback SmoothDivisorHom.shift2ZPullback
attribute [local irreducible] doubleFiberProjection KChainMap.mapH
attribute [local irreducible] KComplex.fibMap KComplex.fibSwap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap

section AbstractResidue

variable {K : Type} [Field K] [CharZero K]
variable {M₁ U₁ Z₁ M₂ U₂ Z₂ : Scheme.{0}}
variable [M₁.IsSeparated] [U₁.IsSeparated] [Z₁.IsSeparated]
variable [M₂.IsSeparated] [U₂.IsSeparated] [Z₂.IsSeparated]
variable {sM₁ : M₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
variable {sZ₁ : Z₁ ⟶ Spec (CommRingCat.of K)}
variable {sM₂ : M₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
variable {sZ₂ : Z₂ ⟶ Spec (CommRingCat.of K)}
variable {j₁ : U₁ ⟶ M₁} {i₁ : Z₁ ⟶ M₁} {j₂ : U₂ ⟶ M₂} {i₂ : Z₂ ⟶ M₂}
variable {hj₁ : j₁ ≫ sM₁ = sU₁} {hi₁ : i₁ ≫ sM₁ = sZ₁}
variable {hj₂ : j₂ ≫ sM₂ = sU₂} {hi₂ : i₂ ≫ sM₂ = sZ₂}
variable {D₁ : SmoothDivisorData (K := K) hj₁ hi₁}
variable {D₂ : SmoothDivisorData (K := K) hj₂ hi₂}
variable {fM : M₂ ⟶ M₁} {fU : U₂ ⟶ U₁} {fZ : Z₂ ⟶ Z₁}
variable {hfM : fM ≫ sM₁ = sM₂} {hfU : fU ≫ sU₁ = sU₂} {hfZ : fZ ≫ sZ₁ = sZ₂}

/-- Compose residue with its degree shift before specializing the divisor data. -/
def logResidueCoverEquiv (F : SmoothDivisorHom D₁ D₂ hfM hfU hfZ) :
    (KComplex.fib (logSupportRestriction F)).H 12 ≃ₗ[K]
      (KComplex.fib (divisorRestriction F)).H 10 :=
  ((supportedResidueChain_isQuasiIso F).equiv 12).trans (shiftedDivisorSupportEquiv F)

/-- Residue, shift and canonical-cover transport for a supported divisor. -/
def supportedLogResidueEquiv (F : SmoothDivisorHom D₁ D₂ hfM hfU hfZ)
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂)) :
    (KComplex.fib (logSupportRestriction F)).H 12 ≃ₗ[K]
      H_dR_support hfZ hZ₁ hZ₂ 10 :=
  (logResidueCoverEquiv F).trans
    (H_dR_support_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 10)

/-- Residue cancellation with canonical support-cover transports included. -/
theorem supportedDivisorGysin_supportedLogResidueEquiv
    (F : SmoothDivisorHom D₁ D₂ hfM hfU hfZ)
    (hM₁ : Nonempty (FinAffineCover M₁)) (hM₂ : Nonempty (FinAffineCover M₂))
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂))
    (w : (KComplex.fib (logSupportRestriction F)).H 12) :
    supportedDivisorGysin F hM₁ hM₂ hZ₁ hZ₂ (supportedLogResidueEquiv F hZ₁ hZ₂ w) =
      H_dR_support_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 12
        ((doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
          F.logPullback F.incl1_natural).mapH 12 w) := by
  unfold supportedDivisorGysin supportedLogResidueEquiv logResidueCoverEquiv
  change H_dR_support_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 12
    (supportedGysinCover F
      ((H_dR_support_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 10).symm
        (H_dR_support_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 10
          (shiftedDivisorSupportEquiv F ((supportedResidueChain F).mapH 12 w))))) = _
  erw [LinearEquiv.symm_apply_apply]
  exact congrArg (H_dR_support_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 12)
    (supportedGysinCover_residue F w)

end AbstractResidue

/-- The actual incidence-supported cup before applying divisor Gysin. -/
def incidenceSupportedCup (alpha : H_dR sX hX 4) :
    H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 :=
  H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
    QcrGysinClassClosing.gammaSupported
    (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)

/-- The concrete logarithmic double fiber, retaining both complement primitives. -/
abbrev incidenceLogComplex : KComplex GenericField :=
  KComplex.fib (logSupportRestriction projectiveDivisorRestrictionHom)

attribute [local irreducible] incidenceSupportedCup

/-- The residue equivalence for this exact logarithmic double fiber. -/
def incidenceLogResidueEquiv : incidenceLogComplex.H 12 ≃ₗ[GenericField]
    H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 :=
  supportedLogResidueEquiv (K := GenericField)
    (D₁ := projectiveHypersurfaceDivisorData) (D₂ := projectiveRestrictedDivisorData)
    projectiveDivisorRestrictionHom hAmbient hUC

attribute [local irreducible] incidenceLogResidueEquiv

/-- The cohomological logarithmic lift of the actual cup, before choosing a cocycle. -/
def incidenceLogCup (alpha : H_dR sX hX 4) : incidenceLogComplex.H 12 :=
  incidenceLogResidueEquiv.symm (incidenceSupportedCup alpha)

theorem incidenceLogCup_residue (alpha : H_dR sX hX 4) :
    incidenceLogResidueEquiv (incidenceLogCup alpha) = incidenceSupportedCup alpha := by
  exact incidenceLogResidueEquiv.apply_symm_apply _

/-- The actual cup has a closed logarithmic double-fiber lift. This existence
statement does not prescribe its expansion in four normal coordinates. -/
theorem exists_incidenceLogCup_cocycle (alpha : H_dR sX hX 4) :
    ∃ (w : incidenceLogComplex.obj 12) (hw : incidenceLogComplex.d 12 w = 0),
      incidenceLogComplex.mkH 12 w hw = incidenceLogCup alpha ∧
      incidenceLogResidueEquiv (incidenceLogComplex.mkH 12 w hw) = incidenceSupportedCup alpha := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective
    (incidenceLogComplex.boundariesInCycles 12) (incidenceLogCup alpha)
  refine ⟨w.1, w.2, hw, ?_⟩
  exact (congrArg incidenceLogResidueEquiv hw).trans (incidenceLogCup_residue alpha)

end QcrGysinBTNormalCup
