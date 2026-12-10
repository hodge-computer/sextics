import Proposal.QcrGysinBTGlobalEnlargeDet
import Proposal.QcrGysinBTRegularNumeratorEnd

/-!
# Foundations for the supported Mayer–Vietoris source comparison

The positive Mayer–Vietoris boundary is natural for morphisms of excision
squares. The regular numerator gives a bounded top-form generalized fraction,
annihilated by the curve ideal, and its scalar numerator is uniquely determined
by the smooth-chart formulas and vanishing on the curve complement.

The ambient comparison is reduced to its monic-supported comparison. Passing
`overlapTopFraction` to `MonicOverlapSupport`, identifying the actual supported
divisor Gysin representative, and carrying the two-open lift through that
comparison remain open. This module does not export
`ambientIncidenceClass_eq_δ_MV`.
-/

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrTraceForm QcrTraceFormInstance
open QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTMonicFractions QcrGysinBTMonicCover
open QcrGysinBTRegularNumerator QcrGysinBTRegularNumeratorEnd
open QcrGysinBTRegularNumeratorSeal

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement

namespace QcrGysinBTMVSource

section MayerVietorisNaturality

variable {K : Type} [CommRing K] {S T : KChainSquare K}

/-- A morphism of excision squares commutes with the positive Mayer–Vietoris boundary. -/
theorem mayerVietorisConnecting_natural (j : S.Map T)
    (hS : S.comparison.IsQuasiIso) (hT : T.comparison.IsQuasiIso)
    (n : ℤ) (x : S.D.H n) :
    j.a.mapH (n + 1) (mayerVietorisConnecting S hS n x) =
      mayerVietorisConnecting T hT n (j.d.mapH n x) := by
  unfold mayerVietorisConnecting
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← KComplex.fibMap_proj_mapH j.a j.b j.comm_f.symm]
  apply congrArg ((KComplex.fibProj T.f).mapH (n + 1))
  apply (hT.equiv (n + 1)).injective
  rw [LinearEquiv.apply_symm_apply]
  change T.comparison.mapH (n + 1)
    (j.topFiberMap.mapH (n + 1) ((hS.equiv (n + 1)).symm _)) = _
  rw [← LinearMap.comp_apply, ← KChainMap.mapH_comp, ← j.comparison_comm,
    KChainMap.mapH_comp, LinearMap.comp_apply]
  change j.bottomFiberMap.mapH (n + 1)
    ((hS.equiv (n + 1)) ((hS.equiv (n + 1)).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact KComplex.fibBoundary_natural S.k T.k j.c j.d j.comm_k.symm n x

end MayerVietorisNaturality

attribute [local irreducible] m_R regularNumerator

section RegularOverlapFraction

/-- The bounded representative of an element of the regular monic quotient. -/
def regularNormalForm (u : B) : S :=
  ∑ e : MonicExponent m_R, regularMonicBasis.repr u e • boundedMonomial m_R e

/-- Passing back to the quotient recovers the original numerator. -/
theorem monicQuotient_regularNormalForm (u : B) :
    monicQuotient m_R (regularNormalForm u) = u := by
  simp only [regularNormalForm, map_sum, map_smul]
  simpa only [regularMonicBasis, monicBasis_apply] using regularMonicBasis.sum_repr u

/-- The scalar first fraction of the glued regular numerator. -/
def overlapScalarFraction
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    GenFrac S (mPoly m_R) :=
  regularFirstFraction (regularNumerator θ)

/-- The first fraction can be computed using the bounded polynomial representative. -/
theorem overlapScalarFraction_eq_genFrac
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    overlapScalarFraction θ =
      genFrac (regularNormalForm (regularNumerator θ)) (mPoly m_R) :=
  (congrArg regularFirstFraction
    (monicQuotient_regularNormalForm (regularNumerator θ))).symm.trans
      (regularFirstDenominator_mk (mPoly_isPermRegular m_R m_R_monic) _)

/-- Curve-ideal elements annihilate the scalar first fraction before de Rham quotienting. -/
theorem overlapScalarFraction_annihilated (g : S) (hg : g ∈ overlapCurveIdeal)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    g • overlapScalarFraction θ = 0 := by
  change g • regularFirstFraction (regularNumerator θ) = 0
  rw [← map_smul]
  change regularFirstFraction (monicQuotient m_R g * regularNumerator θ) = 0
  rw [regularNumerator_annihilated g hg θ, map_zero]

/-- The glued numerator vanishes on each principal open in the curve complement. -/
theorem regularNumerator_complement_zero (g : S) (hg : g ∈ overlapCurveIdeal)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    algebraMap B (Localization.Away (monicQuotient m_R g)) (regularNumerator θ) = 0 := by
  apply (IsLocalization.Away.algebraMap_isUnit (monicQuotient m_R g)).mul_left_cancel
  rw [← map_mul, regularNumerator_annihilated g hg θ, map_zero, mul_zero]

/-- The smooth-chart formulas and zero complement formulas determine a numerator in `B`. -/
theorem regularNumerator_eq_of_local_formula
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) (b : B)
    (hchart : ∀ a : SmoothIncidenceChart,
      algebraMap B (ChartNumeratorRing a) b = chartLocalNumerator a θ)
    (hcomp : ∀ (g : S), g ∈ overlapCurveIdeal →
      algebraMap B (Localization.Away (monicQuotient m_R g)) b = 0) :
    b = regularNumerator θ := by
  apply principalRestriction_injective (K := GenericField) quotientChartCover quotientChartCover_span
  funext d
  rcases d with ⟨d, (⟨a, rfl⟩ | ⟨g, hg, rfl⟩)⟩
  · exact (hchart a).trans (regularNumerator_local_formula a θ).symm
  · exact (hcomp g hg).trans (regularNumerator_complement_zero g hg θ).symm

/-- The ordered seven-form used by the regular numerator. -/
def overlapVolume : deRhamModule GenericField S 7 :=
  exteriorPower.ιMulti S 7 overlapKaehlerBasis

/-- Attach the ordered ambient volume to a scalar numerator. -/
def overlapVolumeMap : S →ₗ[S] deRhamModule GenericField S 7 :=
  LinearMap.toSpanSingleton S _ overlapVolume

/-- The algebraic top-form fraction, before passage to supported de Rham cohomology. -/
def overlapTopFraction
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    GenFrac (deRhamModule GenericField S 7) (mPoly m_R) :=
  mapNumerator (mPoly m_R) overlapVolumeMap (overlapScalarFraction θ)

/-- The algebraic fraction has precisely the regular normal-form numerator. -/
theorem overlapTopFraction_eq_genFrac
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    overlapTopFraction θ =
      genFrac (regularNormalForm (regularNumerator θ) • overlapVolume) (mPoly m_R) := by
  rw [overlapTopFraction, overlapScalarFraction_eq_genFrac, mapNumerator_genFrac]
  rfl

end RegularOverlapFraction

section SupportedSource

open QcrGysinBTNormalCup QcrGysinBTFinalGlue
open QcrHypersurfaceBridge (sX hX)
open QcrGysinBinding
open QcrGysinClass (hAmbient hUC)

attribute [local irreducible] supportedDivisorGysin incidenceSupportedCup ambientIncidenceClass
attribute [local irreducible] projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] curveToMonicSupportEnlarge monicMayerVietorisConnecting δ_MV

private theorem monicForget_apply
    (x : H_dR_support (j := QcrGysinBTGlobalBridgeClose.monicComplementUnion.ι)
      (sX := sAmbientP5L) rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12) :
    forgetSupport_monicComplementEquiv x =
      H_dR_support_to_H_dR (j := QcrGysinBTGlobalBridgeClose.monicComplementUnion.ι)
        (sX := sAmbientP5L) rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12 x := rfl

attribute [local irreducible] forgetSupport_monicComplementEquiv

private theorem monicForget_curveEnlarge
    (z : H_dR_support (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12) :
    forgetSupport_monicComplementEquiv (curveToMonicSupportEnlarge z) =
      H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
        rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 z := by
  rw [monicForget_apply]
  exact curveToMonicSupportEnlarge_forget z

/-- The unique monic-supported lift of the actual ambient incidence class. -/
def incidenceMonicSource (alpha : H_dR sX hX 4) :
    H_dR_support (j := QcrGysinBTGlobalBridgeClose.monicComplementUnion.ι)
      (sX := sAmbientP5L) rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12 :=
  forgetSupport_monicComplementEquiv.symm (ambientIncidenceClass alpha)

attribute [local irreducible] incidenceMonicSource

/-- Forgetting the enlarged support recovers the actual ambient incidence class. -/
theorem incidenceMonicSource_forget (alpha : H_dR sX hX 4) :
    forgetSupport_monicComplementEquiv (incidenceMonicSource alpha) =
      ambientIncidenceClass alpha := by
  unfold incidenceMonicSource
  exact forgetSupport_monicComplementEquiv.apply_symm_apply _

/-- The ambient source identity is equivalent to the identity retaining monic support. -/
theorem ambientIncidenceClass_eq_δ_MV_iff (alpha : H_dR sX hX 4)
    (u : GenericFieldˣ) (x : MonicOverlapSupport) :
    ambientIncidenceClass alpha = (u : GenericField) • δ_MV x ↔
      incidenceMonicSource alpha = (u : GenericField) • monicMayerVietorisConnecting x := by
  rw [← forgetSupport_monicComplementEquiv.injective.eq_iff]
  simp only [incidenceMonicSource_forget, map_smul, δ_MV, LinearMap.comp_apply,
    LinearEquiv.coe_coe]

end SupportedSource

end QcrGysinBTMVSource

#print axioms QcrGysinBTMVSource.mayerVietorisConnecting_natural
#print axioms QcrGysinBTMVSource.overlapTopFraction_eq_genFrac
#print axioms QcrGysinBTMVSource.regularNumerator_eq_of_local_formula
#print axioms QcrGysinBTMVSource.ambientIncidenceClass_eq_δ_MV_iff
