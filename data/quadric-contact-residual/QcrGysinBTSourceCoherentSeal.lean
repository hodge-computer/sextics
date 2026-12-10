import Proposal.QcrGysinBTSourceMVSeal
import Proposal.QcrGysinBTCoherentDivisorRepSeal
import Proposal.QcrGysinBTCoherentChartComplete
import Proposal.QcrGysinBTHalf1Plugged

/-!
# Sealing the coherent overlap half and assembling the conditional certificate

* `F_sealed`: the coherent overlap image `coherentEnlarge.comp gluedOverlapNormalImage`.
* `hcoh_sealed`: the divisor representative identity matching `overlapPushforward_sealed`
  with `(localCupUnit : GenericField) • overlapFractionToSupport (F_sealed θ)`.
* `hchart_sealed`, `hcomp_sealed`: chart localization agreement and off-curve vanishing
  for `F_sealed`.
* `globalSourceSealData_of_ABC`: assembles `GlobalSourceSealData` from the three
  Mayer–Vietoris comparison hypotheses `(A, B, C)`.
* `hasCertificate_of_ABC` (and `hasCertificate_of_comparisons`): closes
  `HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`
  from `(A, B, C)`.
-/

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham
open QcrSymbols QcrCurveIncidence QcrTraceForm QcrGysinBT QcrGysinBTFinal
open QcrGysinBTGlobalBridge QcrGysinBTGlobalEnlargeDet
open QcrGysinClass hiding sX hX
open QcrGysinBTMonicFractions QcrGysinBTMVSource QcrGysinBTMVSourceGlue
open QcrGysinBTMVSourceFactor QcrGysinBTRegularNumerator
open QcrGysinBTCoherentEnlarge QcrGysinBTCoherentEnlargeFinal
open QcrGysinBTGluedOverlapClose QcrGysinBTCoherentOverlapLift
open QcrGysinBTSourceMVSeal QcrGysinBTHalf1Plugged

attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] sAmbientP5L sAmbientXL ambientToProjective
attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_to_H_dR H_dR_support_equiv H_dR_equiv
attribute [local irreducible] δ_MV monicMayerVietorisConnecting
attribute [local irreducible] overlapFractionToSupport regularOverlapClass curveOverlapClass
attribute [local irreducible] divisorAndEnlarge normalToSupport
attribute [local irreducible] coherentEnlarge gluedOverlapNormalImage
attribute [local irreducible] overlapTopFraction overlapFractionLocalization
attribute [local irreducible] chartDenominator overlapCurveIdeal
attribute [local irreducible] G_sealed

namespace QcrGysinBTSourceCoherentSeal

/-- The sealed coherent overlap image, obtained by composing the glued overlap
normal image with the coherent enlargement to `OverlapFractions`. -/
def F_sealed :
    deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] OverlapFractions :=
  coherentEnlarge.comp gluedOverlapNormalImage

private theorem comp_apply_bridge {K : Type} [Semiring K] {A B C : Type}
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B] [AddCommMonoid C] [Module K C]
    (F : A →ₗ[K] C) (E : B →ₗ[K] C) (G : A →ₗ[K] B) (h : F = E.comp G) (x : A) :
    F x = E (G x) := by
  subst h
  rfl

private theorem coh_bridge {K : Type} [Ring K] {Θ N S M F : Type}
    [AddCommGroup Θ] [Module K Θ]
    [AddCommGroup N] [Module K N]
    [AddCommGroup S] [Module K S]
    [AddCommGroup M] [Module K M]
    [AddCommGroup F] [Module K F]
    (P : Θ →ₗ[K] M) (D : S →ₗ[K] M) (Nmap : N →ₗ[K] S) (G : Θ →ₗ[K] N)
    (hP : P = D.comp (Nmap.comp G))
    (Fmap : Θ →ₗ[K] F) (E : N →ₗ[K] F) (hF : Fmap = E.comp G)
    (R : F →ₗ[K] M) (u : K) (hu : u = -1)
    (θ : Θ) (h : D (Nmap (G θ)) = -R (E (G θ))) :
    P θ = u • R (Fmap θ) := by
  subst hP hF hu
  rw [neg_one_smul]
  exact h

/-- Coherent representative identity on the overlap: `overlapPushforward_sealed`
equals `(localCupUnit : GenericField) • overlapFractionToSupport (F_sealed θ)`. -/
theorem hcoh_sealed :
    ∀ theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3,
      overlapPushforward_sealed theta =
        (localCupUnit : GenericField) • overlapFractionToSupport (F_sealed theta) := fun theta ↦
  coh_bridge overlapPushforward_sealed divisorAndEnlarge normalToSupport gluedOverlapNormalImage
    rfl F_sealed coherentEnlarge rfl overlapFractionToSupport (localCupUnit : GenericField)
    localCupUnit_val theta
    (QcrGysinBTCoherentDivisorRepSeal.divisor_representative_of_eq_overlapTopFraction
      (gluedOverlapNormalImage theta) theta
      (QcrGysinBTCoherentChartComplete.coherentEnlarge_gluedOverlapNormalImage_eq theta))

/-- Chart localization condition for `F_sealed`. -/
theorem hchart_sealed :
    ∀ (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) (a : SmoothIncidenceChart),
      overlapFractionLocalization (chartDenominator a) (F_sealed theta) =
        overlapFractionLocalization (chartDenominator a) (overlapTopFraction theta) :=
  fun theta a ↦
    (congrArg (overlapFractionLocalization (chartDenominator a))
      (comp_apply_bridge F_sealed coherentEnlarge gluedOverlapNormalImage rfl theta)).trans
      (QcrGysinBTCoherentChartComplete.hchart theta a)

/-- Complement vanishing condition for `F_sealed`. -/
theorem hcomp_sealed :
    ∀ (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) (g : S),
      g ∈ overlapCurveIdeal → overlapFractionLocalization g (F_sealed theta) = 0 :=
  fun theta g hg ↦
    (congrArg (overlapFractionLocalization g)
      (comp_apply_bridge F_sealed coherentEnlarge gluedOverlapNormalImage rfl theta)).trans
      (QcrGysinBTCoherentChartComplete.hcomp theta g hg)

/-- Transport of `coherentCondition` across respelled instances, comparing unapplied objects. -/
private theorem fit_coh_bridge {K M Θ Fr FP FP' FR FR' FF FF' : Type}
    (i i' : HSMul K M M) (hi : i = i') (x : K)
    (dP : DFunLike FP Θ (fun _ ↦ M)) (dP' : DFunLike FP' Θ (fun _ ↦ M)) (P : FP) (P' : FP')
    (hFP : FP = FP') (hdP : HEq dP dP') (hP : HEq P P')
    (dR : DFunLike FR Fr (fun _ ↦ M)) (dR' : DFunLike FR' Fr (fun _ ↦ M)) (R : FR) (R' : FR')
    (hFR : FR = FR') (hdR : HEq dR dR') (hR : HEq R R')
    (dF : DFunLike FF Θ (fun _ ↦ Fr)) (dF' : DFunLike FF' Θ (fun _ ↦ Fr)) (F : FF) (F' : FF')
    (hFF : FF = FF') (hdF : HEq dF dF') (hF : HEq F F')
    (θ : Θ)
    (h : @DFunLike.coe FP' Θ (fun _ ↦ M) dP' P' θ =
      @HSMul.hSMul K M M i' x
        (@DFunLike.coe FR' Fr (fun _ ↦ M) dR' R' (@DFunLike.coe FF' Θ (fun _ ↦ Fr) dF' F' θ))) :
    @DFunLike.coe FP Θ (fun _ ↦ M) dP P θ =
      @HSMul.hSMul K M M i x
        (@DFunLike.coe FR Fr (fun _ ↦ M) dR R (@DFunLike.coe FF Θ (fun _ ↦ Fr) dF F θ)) := by
  subst hi hFP hFR hFF
  cases hdP
  cases hdR
  cases hdF
  cases hP
  cases hR
  cases hF
  exact h

/-- Transport of `chartCondition` across respelled instances, comparing unapplied objects. -/
private theorem fit_chart_bridge {Θ Fr T FF FF' FL FL' : Type}
    (dL : DFunLike FL Fr (fun _ ↦ T)) (dL' : DFunLike FL' Fr (fun _ ↦ T)) (L : FL) (L' : FL')
    (hFL : FL = FL') (hdL : HEq dL dL') (hL : HEq L L')
    (dF : DFunLike FF Θ (fun _ ↦ Fr)) (dF' : DFunLike FF' Θ (fun _ ↦ Fr)) (F : FF) (F' : FF')
    (hFF : FF = FF') (hdF : HEq dF dF') (hF : HEq F F')
    (θ : Θ) (b : T)
    (h : @DFunLike.coe FL' Fr (fun _ ↦ T) dL' L' (@DFunLike.coe FF' Θ (fun _ ↦ Fr) dF' F' θ) = b) :
    @DFunLike.coe FL Fr (fun _ ↦ T) dL L (@DFunLike.coe FF Θ (fun _ ↦ Fr) dF F θ) = b := by
  subst hFL hFF
  cases hdL
  cases hdF
  cases hL
  cases hF
  exact h

/-- Complete `GlobalSourceSealData` assembled from the three Mayer–Vietoris comparisons
`(SourceMVComparison, UnionTransportComparison, OverlapTransportComparison)`. -/
def globalSourceSealData_of_ABC
    (hA : SourceMVComparison)
    (hB : UnionTransportComparison)
    (hC : OverlapTransportComparison) :
    GlobalSourceSealData :=
  globalSourceSealData_of_comparisons hA hB hC F_sealed
    (fun theta ↦ by
      refine fit_coh_bridge _ _ ?_ _ _ _ _ _ ?_ ?_ ?_ _ _ _ _ ?_ ?_ ?_ _ _ _ _ ?_ ?_ ?_ theta
        (hcoh_sealed theta)
      · rfl
      · rfl
      · exact HEq.rfl
      · exact HEq.rfl
      · rfl
      · exact HEq.rfl
      · exact HEq.rfl
      · rfl
      · exact HEq.rfl
      · exact HEq.rfl)
    (fun theta a ↦ by
      refine fit_chart_bridge _ _ _ _ ?_ ?_ ?_ _ _ _ _ ?_ ?_ ?_ theta _
        (hchart_sealed theta a)
      · rfl
      · exact HEq.rfl
      · exact HEq.rfl
      · rfl
      · exact HEq.rfl
      · exact HEq.rfl)
    (fun theta g hg ↦ by
      refine fit_chart_bridge _ _ _ _ ?_ ?_ ?_ _ _ _ _ ?_ ?_ ?_ theta _
        (hcomp_sealed theta g hg)
      · rfl
      · exact HEq.rfl
      · exact HEq.rfl
      · rfl
      · exact HEq.rfl
      · exact HEq.rfl)

/-- Conditional Hodge certificate from the three Mayer–Vietoris comparisons `(A, B, C)`. -/
theorem hasCertificate_of_ABC
    (hA : SourceMVComparison)
    (hB : UnionTransportComparison)
    (hC : OverlapTransportComparison) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  hasCertificate_of_globalSourceSealData (globalSourceSealData_of_ABC hA hB hC)

/-- Alias for `hasCertificate_of_ABC`. -/
theorem hasCertificate_of_comparisons
    (hA : SourceMVComparison)
    (hB : UnionTransportComparison)
    (hC : OverlapTransportComparison) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  hasCertificate_of_ABC hA hB hC

end QcrGysinBTSourceCoherentSeal
