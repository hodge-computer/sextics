import Proposal.QcrGysinBTMVSourceGlue
import Proposal.QcrGysinBTCurveMVSign

/-!
# Coherent overlap lifts and the conditional global source seal

This wrapper implements the terminal reduction of Astra's final-seal blueprint,
Sections 4–6. `GlobalSourceSealData` retains the independently constructed global
Gysin map and its coherent overlap representative as explicit inputs. In
particular, it neither chooses the regular fraction as that representative nor
inverts the map from coherent fractions to supported de Rham cohomology.

The curve Mayer–Vietoris sign and the four-normal cup sign are both negative;
the ordered overlap volume has positive orientation. Their product is one.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrPfaffianFamily
open QcrGysinBT QcrGysinBTFinal QcrGysinBTGlobalBridge
open QcrGysinBTGlobalBridgeSeal QcrGysinBTGlobalBridgeClose
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTMVSource QcrGysinBTMVSourceClose QcrGysinBTMVSourceFactor
open QcrGysinBTMVSourceGlue QcrGysinBTCurveMVSign
open QcrGysinBTNormalCup QcrGysinBTRegularNumerator QcrGysinBinding
open QcrGysinBTCoherentGysin QcrGysinBTCoherentGysinClose
open QcrGysinBTMonicFractions QcrGysinBTRegularNumeratorEnd QcrGysinBTFourNormal
open QcrGysinBTRegularNumeratorSeal QcrGysinBTNumeratorBridge
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] sAmbientP5L ambientIncidenceClass δ_MV
attribute [local irreducible] overlapFractionToSupport regularOverlapClass curveOverlapClass
attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement
attribute [local irreducible] supportedDivisorGysin incidenceSupportedCup
attribute [local irreducible] projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] curveToMonicSupportEnlarge monicMayerVietorisConnecting
attribute [local irreducible] incidenceMonicSource forgetSupport_monicComplementEquiv
attribute [local irreducible] m_R regularNumerator chartDenominator overlapCurveIdeal
attribute [local irreducible] QcrGysinBTMVImageClose.monicOverlapFractionClass
attribute [local irreducible] fractionBoundaries overlapVolume overlapVolumeMap
attribute [local irreducible] overlapTopFraction overlapScalarFraction
attribute [local irreducible] QcrGysinBTMVSource.regularNormalForm
attribute [local irreducible] chartNormals chartMonics chartCurveRestriction
attribute [local irreducible] chartLocalNumerator chartMatrix chartTopCoord chartMonicLocalizationMap

namespace QcrGysinBTCoherentOverlapLift

/-- Curve suspension, four-normal cup, and ordered volume orientation. -/
def mvSourceUnit : GenericFieldˣ :=
  curveMVSign⁻¹ * localCupUnit * volumeOrientationUnit

theorem mvSourceUnit_eq_one : mvSourceUnit = 1 := by
  simp [mvSourceUnit, curveMVSign, localCupUnit, volumeOrientationUnit]

private theorem curve_mv_inverse_val : (curveMVSign⁻¹ : GenericField) = -1 := by
  simp only [curveMVSign, Units.val_neg, Units.val_one, inv_neg, inv_one]

private theorem volume_unit_val : (volumeOrientationUnit : GenericField) = 1 := rfl

-- Naming this law keeps structure projection generation from expanding the
-- concrete coefficient field and the cohomology module instances repeatedly.
private def overlapMVCondition
    (G : H_dR curveToK hCurve 4 →ₗ[GenericField] H_dR sAmbientP5L hAmbientP5L 12)
    (P : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] MonicOverlapSupport) :
    Prop :=
  ∀ theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3,
    G (curveOverlapClass theta) = (curveMVSign⁻¹ : GenericField) • δ_MV (P theta)

private def sourceCondition
    (G : H_dR curveToK hCurve 4 →ₗ[GenericField] H_dR sAmbientP5L hAmbientP5L 12) : Prop :=
  ∀ alpha : H_dR sX hX 4, ambientIncidenceClass alpha =
    G (H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha)

private def coherentCondition
    (F : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] OverlapFractions)
    (P : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] MonicOverlapSupport) :
    Prop :=
  ∀ theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3,
    P theta = (localCupUnit : GenericField) • overlapFractionToSupport (F theta)

private def chartCondition
    (F : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] OverlapFractions) :
    Prop :=
  ∀ (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) (a : SmoothIncidenceChart),
    overlapFractionLocalization (chartDenominator a) (F theta) =
      overlapFractionLocalization (chartDenominator a) (overlapTopFraction theta)

private def complementCondition
    (F : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] OverlapFractions) :
    Prop :=
  ∀ (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) (g : S),
    g ∈ overlapCurveIdeal → overlapFractionLocalization g (F theta) = 0

set_option genInjectivity false in
set_option genSizeOf false in
/-- Geometric inputs to the source seal. Chart and complement conditions concern
coherent fractions before passing to supported de Rham cohomology. -/
structure GlobalSourceSealData where
  G : H_dR curveToK hCurve 4 →ₗ[GenericField] H_dR sAmbientP5L hAmbientP5L 12
  hsource : sourceCondition G
  overlapCoherentImage :
    deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] OverlapFractions
  overlapPushforward :
    deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] MonicOverlapSupport
  hoverlap_mv : overlapMVCondition G overlapPushforward
  hoverlap_coherent : coherentCondition overlapCoherentImage overlapPushforward
  hchart : chartCondition overlapCoherentImage
  hcomp : complementCondition overlapCoherentImage

/-- The coherent representative is forced by chart agreement and complement
vanishing; the supported comparison keeps its computed volume orientation. -/
theorem overlapCoherentImage_eq_of_data (D : GlobalSourceSealData)
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    D.overlapCoherentImage theta = overlapTopFraction theta ∧
      overlapFractionToSupport (D.overlapCoherentImage theta) =
        (volumeOrientationUnit : GenericField) • regularOverlapClass theta := by
  simpa only [regularOverlapClass] using
    master_coherent_overlap_gluing theta (D.overlapCoherentImage theta)
      (D.hchart theta) (D.hcomp theta)

private theorem seal_curve_overlap
    (G : H_dR curveToK hCurve 4 →ₗ[GenericField] H_dR sAmbientP5L hAmbientP5L 12)
    (F : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] OverlapFractions)
    (P : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] MonicOverlapSupport)
    (hmv : overlapMVCondition G P) (hcoh : coherentCondition F P)
    (hchart : chartCondition F) (hcomp : complementCondition F)
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    G (curveOverlapClass theta) = δ_MV (regularOverlapClass theta) := by
  have hsupport : overlapFractionToSupport (F theta) =
      (volumeOrientationUnit : GenericField) • regularOverlapClass theta := by
    as_aux_lemma =>
      simpa only [regularOverlapClass] using
        (master_coherent_overlap_gluing theta (F theta) (hchart theta) (hcomp theta)).2
  as_aux_lemma =>
    simpa only [hcoh theta, hsupport, curve_mv_inverse_val, localCupUnit_val,
      volume_unit_val, one_smul, neg_one_smul, LinearMap.map_neg δ_MV, neg_neg] using hmv theta

/-- The two negative signs cancel after the coherent gluing comparison. -/
theorem curveOverlapClass_eq_δ_MV_of_data (D : GlobalSourceSealData)
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    D.G (curveOverlapClass theta) = δ_MV (regularOverlapClass theta) :=
  seal_curve_overlap D.G D.overlapCoherentImage D.overlapPushforward
    D.hoverlap_mv D.hoverlap_coherent D.hchart D.hcomp theta

/-- Terminal source seal for every alternating representative and two-open lift. -/
theorem ambientIncidenceClass_eq_δ_MV_of_data (D : GlobalSourceSealData) :
    ∀ (alpha : H_dR sX hX 4) (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0),
      curveClass z hz = H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha →
      ∀ L : TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
        3 (curveAltTopSlot z).val,
        ambientIncidenceClass alpha =
          (mvSourceUnit : GenericField) • δ_MV (regularOverlapClass L.θ₀inf) :=
  final_of_concrete_curve_map mvSourceUnit D.G D.hsource (fun theta => by
    simpa only [mvSourceUnit_eq_one, Units.val_one, one_smul] using
      curveOverlapClass_eq_δ_MV_of_data D theta)

/-- A local four-normal representative gives the required chart condition.
The hypothesis retains the ordered normal wedge and its determinant transition
in the coherent module. Ambient lifts exist on each concrete smooth chart. -/
theorem overlapCoherentImage_chart_of_local_fourNormal
    (F : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] OverlapFractions)
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3)
    (a : SmoothIncidenceChart)
    (hlocal : ∀ eta : deRhamModule GenericField (SmoothIncidenceRing a) 3,
      deRhamMap (Ideal.Quotient.mkₐ GenericField
          (Ideal.span (Set.range (chartNormals a)))) 3 eta =
        deRhamMap (chartCurveRestriction a) 3 theta →
      overlapFractionLocalization (chartDenominator a) (F theta) =
        chartFirstTopFraction a
          (chartMonicLocalizationMap a ((chartMatrix a).det * chartTopCoord a
            (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 eta
              (normalWedge (chartNormals a)))))) :
    overlapFractionLocalization (chartDenominator a) (F theta) =
      overlapFractionLocalization (chartDenominator a) (overlapTopFraction theta) :=
  (exists_chart_coherent_lift a theta).elim fun eta heta =>
    (hlocal eta heta).trans (chart_coherent_transition a theta eta heta).2.symm

/-- A faithful coherent localization comparison transports a representative's
zero restriction off the curve. The comparison is required to be injective
before taking de Rham cohomology. -/
theorem overlapCoherentImage_complement_of_zero_off_curve
    (F : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField] OverlapFractions)
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3)
    (g : S) (hg : g ∈ overlapCurveIdeal)
    {M : Type*} [AddCommGroup M]
    (comparison : LocalizedModule (Submonoid.powers g) OverlapFractions →+ M)
    (hinj : Function.Injective comparison)
    (hzero : g ∈ overlapCurveIdeal →
      comparison (overlapFractionLocalization g (F theta)) = 0) :
    overlapFractionLocalization g (F theta) = 0 :=
  hinj ((hzero hg).trans comparison.map_zero.symm)

end QcrGysinBTCoherentOverlapLift
