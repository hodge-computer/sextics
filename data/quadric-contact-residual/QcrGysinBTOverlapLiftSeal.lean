import Proposal.QcrGysinBTOverlapChartClose
import Proposal.QcrGysinBTCoherentOverlapLift

/-!
# Assembly of a coherent overlap lift

This module assembles the frozen coherent-lift interface into the global source
seal. It retains `CoherentOverlapLiftData` as an explicit geometric input.
Constructing those data from a cohomology-level overlap curve Gysin and its
smooth-chart restrictions is a separate, still required step. In particular,
this module does not recover coherent representatives by inverting the map to
supported de Rham cohomology.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinClass hiding sX hX
open QcrGysinBT QcrGysinBTFinal QcrGysinBinding QcrGysinBTFourNormal
open QcrGysinBTGlobalBridgeSeal QcrGysinBTGlobalBridgeClose
open QcrGysinBTGlobalBridge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTMonicFractions
open QcrGysinBTCoherentGysin QcrGysinBTCoherentGysinClose
open QcrGysinBTRegularNumerator QcrGysinBTRegularNumeratorSeal
open QcrGysinBTGlobalCurveGysin QcrGysinBTCurveCoverMV
open QcrGysinBTMVSource QcrGysinBTMVSourceGlue QcrGysinBTMVSourceFactor
open QcrGysinBTNumeratorBridge QcrGysinBTCurveMVSign QcrGysinBTNormalCup
open QcrGysinBTOverlapDivisorBridge (CoherentOverlapLiftData OverlapSource)
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] sAmbientP5L ambientToProjective ambientIncidenceClass δ_MV
attribute [local irreducible] overlapFractionToSupport regularOverlapClass
attribute [local irreducible] curveOverlapClass overlapTopFraction
attribute [local irreducible] chartDenominator overlapCurveIdeal chartNormals
attribute [local irreducible] chartCurveRestriction chartMatrix chartTopCoord
attribute [local irreducible] chartMonicLocalizationMap
attribute [local irreducible] QcrGysinBTDivisorNorm.supportedDivisorGysinNine
attribute [local irreducible] QcrGysinBTDivisorNorm.localThreeNormalCupSupportClass
attribute [local irreducible] localFourNormalCupSupportClass firstPowerSupportClass
attribute [local irreducible] deRhamMap deRhamWedge normalWedge

namespace QcrGysinBTOverlapLiftSeal

/-- The independently specified normal row followed by coherent enlargement. -/
def overlapCoherentImage (D : CoherentOverlapLiftData) :
    OverlapSource →ₗ[GenericField] OverlapFractions :=
  QcrGysinBTOverlapDivisorBridge.overlapCoherentImage D

/-- The independently specified curve Gysin followed by divisor Gysin and enlargement. -/
def overlapPushforward (D : CoherentOverlapLiftData) :
    OverlapSource →ₗ[GenericField] MonicOverlapSupport :=
  QcrGysinBTOverlapDivisorBridge.overlapPushforward D

/-- The global representative law retains the negative four-normal cup sign. -/
theorem hoverlap_coherent (D : CoherentOverlapLiftData) (θ : OverlapSource) :
    overlapPushforward D θ =
      (localCupUnit : GenericField) • overlapFractionToSupport (overlapCoherentImage D θ) :=
  QcrGysinBTOverlapDivisorBridge.overlapPushforward_coherent D θ

/-- Coherent restriction retains the ordered determinant numerator on a smooth chart. -/
theorem overlapCoherentImage_chart_first (D : CoherentOverlapLiftData)
    (θ : OverlapSource) (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3)
    (hη : deRhamMap (Ideal.Quotient.mkₐ GenericField
        (Ideal.span (Set.range (chartNormals a)))) 3 η =
      deRhamMap (chartCurveRestriction a) 3 θ) :
    overlapFractionLocalization (chartDenominator a) (overlapCoherentImage D θ) =
      chartFirstTopFraction a
        (chartMonicLocalizationMap a ((chartMatrix a).det * chartTopCoord a
          (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η
            (normalWedge (chartNormals a))))) :=
  (D.chart_restriction a (D.normalImage θ)).trans
    ((congrArg (D.chartEnlarge a)
      ((D.chart_normal θ a).trans (chart_coherent_transition a θ η hη).1)).trans
        (D.chart_first_fraction a η))

/-- The ordered local four-normal representative identifies the chart restriction. -/
theorem hchart (D : CoherentOverlapLiftData) (θ : OverlapSource)
    (a : SmoothIncidenceChart) :
    overlapFractionLocalization (chartDenominator a) (overlapCoherentImage D θ) =
      overlapFractionLocalization (chartDenominator a) (overlapTopFraction θ) :=
  QcrGysinBTCoherentOverlapLift.overlapCoherentImage_chart_of_local_fourNormal
    (overlapCoherentImage D) θ a (overlapCoherentImage_chart_first D θ a)

/-- Coherent restriction factors through the zero normal row off the curve. -/
theorem hcomp (D : CoherentOverlapLiftData) (θ : OverlapSource)
    (g : S) (hg : g ∈ overlapCurveIdeal) :
    overlapFractionLocalization g (overlapCoherentImage D θ) = 0 :=
  QcrGysinBTOverlapDivisorBridge.overlapCoherentImage_complement D θ g hg

/-- Faithful coherent gluing fixes both the fraction and its supported orientation. -/
theorem overlapCoherentImage_eq (D : CoherentOverlapLiftData) (θ : OverlapSource) :
    overlapCoherentImage D θ = overlapTopFraction θ ∧
      overlapFractionToSupport (overlapCoherentImage D θ) =
        (volumeOrientationUnit : GenericField) • regularOverlapClass θ := by
  simpa only [regularOverlapClass] using
    master_coherent_overlap_gluing θ (overlapCoherentImage D θ)
      (hchart D θ) (hcomp D θ)

/-- The independent pushforward has the product of the cup and volume units. -/
theorem overlapPushforward_eq_regular (D : CoherentOverlapLiftData) (θ : OverlapSource) :
    overlapPushforward D θ =
      (localCupUnit * volumeOrientationUnit : GenericField) • regularOverlapClass θ := by
  simpa only [smul_smul] using (hoverlap_coherent D θ).trans
    (congrArg (fun x : MonicOverlapSupport ↦ (localCupUnit : GenericField) • x)
      (overlapCoherentImage_eq D θ).2)

/-- The four-normal cup is negative and the overlap volume is positively oriented. -/
theorem overlapUnit_eq_neg_one :
    (localCupUnit * volumeOrientationUnit : GenericField) = -1 := by
  simp only [localCupUnit_val, volumeOrientationUnit, Units.val_one, mul_one]

/-- The overlap pushforward has exact sign `-1`. -/
theorem overlapPushforward_eq_neg_regular (D : CoherentOverlapLiftData)
    (θ : OverlapSource) :
    overlapPushforward D θ = -regularOverlapClass θ := by
  simpa only [overlapUnit_eq_neg_one, neg_one_smul] using
    overlapPushforward_eq_regular D θ

/-- Assemble the global source seal from coherent geometric data and the two
global source laws. The extra input `D` is essential to this conditional builder;
its construction from only an overlap curve Gysin is not supplied here. -/
def mkGlobalSourceSealData (D : CoherentOverlapLiftData) :=
  fun G hsource hoverlap_mv ↦
    ({ G := G
       hsource := hsource
       overlapCoherentImage := overlapCoherentImage D
       overlapPushforward := overlapPushforward D
       hoverlap_mv := hoverlap_mv
       hoverlap_coherent := hoverlap_coherent D
       hchart := hchart D
       hcomp := hcomp D } : QcrGysinBTCoherentOverlapLift.GlobalSourceSealData)

/-- With the explicit coherent input, the two negative signs cancel in the source seal. -/
theorem ambientIncidenceClass_eq_δ_MV
    (D : QcrGysinBTCoherentOverlapLift.GlobalSourceSealData) :
    ∀ (α : H_dR sX hX 4) (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0),
      curveClass z hz = H_dR_pullback curveToX_comp_sX hCurve hX 4 α →
      ∀ L : TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
        3 (curveAltTopSlot z).val,
        ambientIncidenceClass α = δ_MV (regularOverlapClass L.θ₀inf) := by
  simpa only [QcrGysinBTCoherentOverlapLift.mvSourceUnit_eq_one,
    Units.val_one, one_smul] using
    QcrGysinBTCoherentOverlapLift.ambientIncidenceClass_eq_δ_MV_of_data
      D

end QcrGysinBTOverlapLiftSeal
