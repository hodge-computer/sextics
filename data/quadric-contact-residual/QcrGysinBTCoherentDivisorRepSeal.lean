import Proposal.QcrGysinBTOverlapChartClose
import Proposal.QcrGysinBTCoherentOverlapLift
import Proposal.QcrGysinBTDivisorRoof
import Proposal.QcrGysinBTGlobalOuterUnit

/-!
# QcrGysinBTCoherentDivisorRepSeal

Consolidated module combining: `QcrGysinBTOverlapLiftSeal`, `QcrGysinBTCoherentDivisorRepSeal`.
-/

set_option autoImplicit false

section

/-!
# Assembly of a coherent overlap lift

This module assembles the frozen coherent-lift interface into the global source
seal. It retains `CoherentOverlapLiftData` as an explicit geometric input.
Constructing those data from a cohomology-level overlap curve Gysin and its
smooth-chart restrictions is a separate, still required step. In particular,
this module does not recover coherent representatives by inverting the map to
supported de Rham cohomology.
-/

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

end

end

section

/-!
# Coherent overlap enlargement and signed divisor representatives

This consolidated module builds:
1. The geometric overlap divisor and enlargement maps (`QcrGysinBTCoherentEnlarge`).
2. The fixed-degree coherent residue boundary (`QcrGysinBTCoherentEnlargeClose`).
3. Coherent restriction of the overlap divisor boundary to the monic four-open
   fraction module (`QcrGysinBTCoherentEnlargeFinal`).
4. Logarithmic representatives and totalization sign (`QcrGysinBTCoherentDivisorRep`).
5. Explicit principal Čech realization of coherent fractions and its agreement with
   the sealed overlap fraction realization (`QcrGysinBTCoherentDivisorRepClose`).
6. Cover comparison between the coherent normal representative and the positive
   divisor support class (`QcrGysinBTCoherentDivisorRepEnd`).
7. The signed coherent overlap divisor representative theorem
   (`QcrGysinBTCoherentDivisorRepSeal`).
-/

noncomputable section

section CoherentEnlarge

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClass QcrGysinBT QcrGysinBTFinal
open QcrGysinBTCurveCoverMV QcrGysinBTCurveMVSign
open QcrGysinBTOverlapDivisorBridge QcrGysinBTDivisorRoof
open QcrGysinBTGlobalBridge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTMVImage
open QcrGysinBTDivisorNorm QcrGysinBTMVSourceGlue
open QcrHypersurfaceResidue
open QcrGysinBTMonicProjectiveTraceSeal
open QcrGysinBTGlobalCurveGysin

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] supportedDivisorGysinNine supportEnlargeAlong

namespace QcrGysinBTCoherentEnlarge

/-- The overlap vertex is the original-coordinate affine overlap. -/
theorem divisorMVOpen_overlap : divisorMVOpen 3 = monicOverlapOpen := rfl

/-- The hypersurface over the overlap is exactly `X₀₁`. -/
theorem overlap_hypersurface : ambientToProjective ⁻¹ᵁ monicOverlapOpen = X₀₁ := by
  exact (Scheme.Hom.preimage_inf _).trans
    (congrArg₂ (· ⊓ ·) (X_eq_preimage 0).symm (X_eq_preimage 1).symm)

/-- The complement vertex on the hypersurface is the actual curve complement. -/
theorem overlap_hypersurface_complement :
    ambientToProjective ⁻¹ᵁ (monicOverlapOpen ⊓ projectiveCurveComplement) =
      X₀₁ ⊓ U_C := by
  rw [Scheme.Hom.preimage_inf, overlap_hypersurface,
    ambientToProjective_preimage_curveComplement]

private theorem curveOverlapOff_image :
    X₀₁.ι ''ᵁ curveOverlapOff = X₀₁ ⊓ U_C := by
  exact (Scheme.Hom.image_preimage_eq_opensRange_inf _ _).trans
    (congrArg (· ⊓ U_C) (Scheme.Opens.opensRange_ι X₀₁))

/-- A finite affine cover of the actual curve complement in the overlap. -/
theorem hOff : Nonempty (FinAffineCover curveOverlapOff.toScheme) :=
  ⟨regularImmersionCoverPullbackIso
    (regularImmersionNestedOpenIso X₀₁ (X₀₁ ⊓ U_C) curveOverlapOff curveOverlapOff_image)
    ((FinAffineCover.ofIsAffineOpen X₀₁_isAffine).interOpens CW)⟩

private abbrev vertexX := ambientToProjective ⁻¹ᵁ divisorMVOpen 3
private abbrev vertexOff :=
  ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)

private def vertexXIso : vertexX.toScheme ≅ X₀₁.toScheme :=
  IsOpenImmersion.isoOfRangeEq vertexX.ι X₀₁.ι (by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
      Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact congrArg (fun O : ambientXL.Opens ↦ (O : Set ambientXL)) overlap_hypersurface)

private theorem vertexXIso_fac : vertexXIso.hom ≫ X₀₁.ι = vertexX.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private def vertexOffIso : vertexOff.toScheme ≅ curveOverlapOff.toScheme :=
  IsOpenImmersion.isoOfRangeEq vertexOff.ι (curveOverlapOff.ι ≫ X₀₁.ι) (by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
      Scheme.Opens.opensRange_ι, Scheme.Hom.opensRange_comp,
      Scheme.Opens.opensRange_ι, curveOverlapOff_image]
    exact congrArg (fun O : ambientXL.Opens ↦ (O : Set ambientXL))
      overlap_hypersurface_complement)

private theorem vertexOffIso_fac :
    vertexOffIso.hom ≫ (curveOverlapOff.ι ≫ X₀₁.ι) = vertexOff.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private abbrev hVertexX : Nonempty (FinAffineCover vertexX.toScheme) :=
  ⟨(divisorMVData 3).covZ⟩

private abbrev hVertexOff : Nonempty (FinAffineCover vertexOff.toScheme) :=
  ⟨(divisorMVComplementData 3).covZ⟩

/-- Canonical cover and open-immersion transport to the divisor roof's source. -/
def curveOverlapSupportEquiv :
    CurveOverlapSupport hOff ≃ₗ[GenericField]
      H_dR_support (openHypersurface_structure
        (inf_le_left : divisorMVOpen 3 ⊓ projectiveCurveComplement ≤ divisorMVOpen 3))
        hVertexX hVertexOff 9 :=
  H_dR_support_iso
    (openHypersurface_structure inf_le_left) rfl vertexXIso vertexOffIso
    (by rw [← Category.assoc, vertexXIso_fac])
    (by simpa only [Category.assoc] using
      congrArg (fun f ↦ f ≫ sAmbientXL) vertexOffIso_fac)
    (by
      apply (cancel_mono X₀₁.ι).mp
      rw [Category.assoc, vertexOffIso_fac, Category.assoc, vertexXIso_fac,
        Scheme.homOfLE_ι])
    hVertexX overlapAmbientCover hVertexOff hOff 9

private abbrev hOverlapAmbient : Nonempty (FinAffineCover monicOverlapOpen.toScheme) :=
  ⟨(divisorMVData 3).covM⟩

private abbrev hOverlapCurveOff :
    Nonempty (FinAffineCover (monicOverlapOpen ⊓ projectiveCurveComplement).toScheme) :=
  ⟨(divisorMVComplementData 3).covM⟩

private abbrev monicOff := QcrGysinBTMVImageClose.monicOverlapComplement

private abbrev hMonicOff : Nonempty (FinAffineCover monicOff.toScheme) :=
  ⟨ambientMonicComplementCover monicOverlapOpen monicOverlapOpen_isAffine⟩

def monicToCurveOff :
    monicOff.toScheme ⟶ (monicOverlapOpen ⊓ projectiveCurveComplement).toScheme :=
  monicOverlapOpen.ι.resLE (monicOverlapOpen ⊓ projectiveCurveComplement) monicOff
    (fun x hx ↦ ⟨x.property, monicComplementUnion_le_curveComplement hx⟩)

theorem monicToCurveOff_comp :
    monicToCurveOff ≫ ambientP5L.homOfLE
        (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen) =
      monicOff.ι := by
  apply (cancel_mono monicOverlapOpen.ι).mp
  rw [Category.assoc, Scheme.homOfLE_ι]
  exact Scheme.Hom.resLE_comp_ι _ _

theorem monicToCurveOff_structure :
    monicToCurveOff ≫
        ((monicOverlapOpen ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L) =
      monicOff.ι ≫ (monicOverlapOpen.ι ≫ sAmbientP5L) := by
  rw [← Scheme.homOfLE_ι ambientP5L
    (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen),
    Category.assoc, ← Category.assoc monicToCurveOff, monicToCurveOff_comp]

/-- Actual degree-eleven enlargement of curve support on the affine overlap. -/
def curveToMonicSupportEnlarge :
    H_dR_support (openAmbient_structure
      (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
      hOverlapAmbient hOverlapCurveOff 11 →ₗ[GenericField] MonicOverlapSupport := by
  let E : H_dR_support (openAmbient_structure
      (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
      hOverlapAmbient hOverlapCurveOff 11 →ₗ[GenericField]
      H_dR_support (j := monicOff.ι) (sX := monicOverlapOpen.ι ≫ sAmbientP5L)
        rfl hOverlapAmbient hMonicOff 11 :=
    supportEnlargeAlong
      (jV := ambientP5L.homOfLE
        (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
      (jU := monicToCurveOff) (j := monicOff.ι)
      (openAmbient_structure inf_le_left) monicToCurveOff_structure
      hOverlapAmbient hOverlapCurveOff hMonicOff rfl monicToCurveOff_comp 11
  exact QcrGysinBTMVImageClose.monicOverlapSupportEquiv.toLinearMap.comp E

/-- The geometric `9 → 11` divisor Gysin followed by overlap support enlargement. -/
def divisorAndEnlarge : CurveOverlapSupport hOff →ₗ[GenericField] MonicOverlapSupport := by
  let P : H_dR_support (openHypersurface_structure
      (inf_le_left : divisorMVOpen 3 ⊓ projectiveCurveComplement ≤ divisorMVOpen 3))
      hVertexX hVertexOff 9 →ₗ[GenericField]
      H_dR_support (openAmbient_structure
        (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
        hOverlapAmbient hOverlapCurveOff 11 :=
    supportedDivisorGysinNine (divisorMVHom 3)
      hOverlapAmbient hOverlapCurveOff hVertexX hVertexOff
  exact curveToMonicSupportEnlarge.comp (P.comp curveOverlapSupportEquiv.toLinearMap)

private abbrev vertexStructure := vertexX.ι ≫ sAmbientXL

private theorem vertex_seven_subsingleton_on_chart
    (α : Fin 1 → Fin (divisorMVData 3).covM.m) :
    Subsingleton (deRhamSec vertexStructure ((divisorMVData 3).covZ.inter α) 7) := by
  let D := divisorMVData 3
  have hB : Subsingleton (deRhamSec
      (((divisorMVOpen 3).ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫
        ((divisorMVOpen 3).ι ≫ sAmbientP5L)) (D.covU.inter α) 8) :=
    openPullback_topZero _ rfl 8 (ambientChart_topZero (divisorMVOpen 3))
      _ (D.covU.inter_isAffine α)
  have hL : Subsingleton (logForms (K := GenericField) (D.mapU α) (D.t α) 8) :=
    ⟨fun x y ↦ Subtype.ext (hB.elim x.val y.val)⟩
  exact @Function.Surjective.subsingleton _ _ _ hL
    (localRes_surjective (D.hLoc α) (D.hQuot α) (D.hSmooth α) 7)

/-- Seventh forms vanish on every affine subopen of the hypersurface overlap. -/
theorem overlap_seven_subsingleton (T : X₀₁.toScheme.Opens) (hT : IsAffineOpen T) :
    Subsingleton (deRhamSec (X₀₁.ι ≫ sAmbientXL) T 7) := by
  let D := divisorMVData 3
  have hTop : IsAffineOpen (⊤ : vertexX.toScheme.Opens) := by
    let : IsAffine vertexX.toScheme := by
      rw [show vertexX = X₀₁ from overlap_hypersurface]
      exact X₀₁_isAffine
    exact isAffineOpen_top _
  have hGlobal : Subsingleton (deRhamSec vertexStructure ⊤ 7) := by
    have hinj := (cechAugExact_of_affine vertexStructure hTop
      D.covZ.open_ D.covZ.isAffine D.covZ.covers 7).inj
    exact ⟨fun x y ↦ hinj (funext fun α ↦
      (vertex_seven_subsingleton_on_chart α).elim _ _)⟩
  have hAll (V : vertexX.toScheme.Opens) (hV : IsAffineOpen V) :
      Subsingleton (deRhamSec vertexStructure V 7) := by
    let := hGlobal
    exact deRhamSec_subsingleton_of_le vertexStructure hV hTop le_top 7
  exact openPullback_topZero vertexXIso.inv
    (by
      change vertexXIso.inv ≫ (vertexX.ι ≫ sAmbientXL) = X₀₁.ι ≫ sAmbientXL
      rw [← vertexXIso_fac]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]) 7 hAll T hT

section TopCech

variable {K : Type} [Field K] {Y : Scheme} [Y.IsSeparated]
variable (s : Y ⟶ Spec (CommRingCat.of K)) (C : FinAffineCover Y)
variable (hZero : ∀ T : Y.Opens, IsAffineOpen T → Subsingleton (deRhamSec s T 7))

private def topSingle : cechObj s C.open_ 6 2 →ₗ[K]
    (cechDeRhamBicomplex s C).totObj 8 where
  toFun := (cechDeRhamBicomplex s C).totSingle rfl
  map_add' x y := by
    funext p q h
    change (cechDeRhamBicomplex s C).totSingle rfl (x + y) p q h =
      (cechDeRhamBicomplex s C).totSingle rfl x p q h +
        (cechDeRhamBicomplex s C).totSingle rfl y p q h
    by_cases hp : p = 6
    · subst p
      have hq : q = 2 := by have := h.down; omega
      subst q
      simp only [KBicomplex.totSingle, ↓reduceDIte]
      rfl
    · simp only [KBicomplex.totSingle, hp, ↓reduceDIte, add_zero]
  map_smul' a x := by
    funext p q h
    change (cechDeRhamBicomplex s C).totSingle rfl (a • x) p q h =
      a • (cechDeRhamBicomplex s C).totSingle rfl x p q h
    by_cases hp : p = 6
    · subst p
      have hq : q = 2 := by have := h.down; omega
      subst q
      simp only [KBicomplex.totSingle, ↓reduceDIte]
      rfl
    · simp only [KBicomplex.totSingle, hp, ↓reduceDIte, smul_zero]

include hZero in
private theorem topCech_dH_zero (q : ℕ) (x : cechObj s C.open_ 6 q) :
    cechDeRhamDH s C 6 q x = 0 := by
  exact funext fun α ↦ (hZero _ (C.inter_isAffine α)).elim _ _

private def topCycleClass : (cechFormComplex s C 6).cycles 2 →ₗ[K]
    (cechDeRhamComplex s C).H 8 :=
  ((cechDeRhamComplex s C).boundariesInCycles 8).mkQ.comp
    (((topSingle s C).comp ((cechFormComplex s C 6).cycles 2).subtype).codRestrict
      ((cechDeRhamComplex s C).cycles 8) (fun x ↦
        (cechDeRhamBicomplex s C).totSingle_closed rfl x.val
          (topCech_dH_zero s C hZero 2 x.val) x.property))

private theorem topCycleClass_boundary
    (x : (cechFormComplex s C 6).cycles 2)
    (hx : x ∈ (cechFormComplex s C 6).boundariesInCycles 2) :
    topCycleClass s C hZero x = 0 := by
  obtain ⟨b, hb⟩ := ((cechFormComplex s C 6).mem_boundaries_succ_iff 1 x.val).mp hx
  change cechDiff s C.open_ 6 1 b = x.val at hb
  change (cechDeRhamComplex s C).mkH 8
    ((cechDeRhamBicomplex s C).totSingle rfl x.val) _ = 0
  apply ((cechDeRhamComplex s C).mkH_eq_zero_iff _ _ _).mpr
  apply ((cechDeRhamComplex s C).mem_boundaries_succ_iff 7 _).mpr
  refine ⟨(cechDeRhamBicomplex s C).totSingle (by decide : 6 + 1 = 7) b, ?_⟩
  exact ((cechDeRhamBicomplex s C).totD_totSingle_of_dH_eq_zero rfl b
    (topCech_dH_zero s C hZero 1 b)).trans
    (congrArg ((cechDeRhamBicomplex s C).totSingle (by decide : 6 + 2 = 8))
      (by
        change (-1 : ℤ) ^ 6 • cechDiff s C.open_ 6 1 b = x.val
        simpa only [show (-1 : ℤ) ^ 6 = 1 from rfl, one_smul] using hb))

/-- Top-degree coherent Čech classes map to total de Rham classes before support. -/
def topCechToDeRham : H_cech s C 6 2 →ₗ[K] (cechDeRhamComplex s C).H 8 :=
  ((cechFormComplex s C 6).boundariesInCycles 2).liftQ
    (topCycleClass s C hZero) (topCycleClass_boundary s C hZero)

end TopCech

private def normalOffAmbientCover : FinAffineCover (X₀₁ ⊓ U_C).toScheme :=
  FinAffineCover.ofOpensFamily (fun k ↦ X₀₁ ⊓ CW.toAmbient k)
    (fun k ↦ le_inf inf_le_left (inf_le_right.trans (CW.toAmbient_le k)))
    (fun k ↦ X₀₁_isAffine.inf (CW.toAmbient_isAffine k))
    (by rw [← inf_iSup_eq, CW.toAmbient_iSup])

private abbrev normalOffIso :=
  regularImmersionNestedOpenIso X₀₁ (X₀₁ ⊓ U_C) curveOverlapOff curveOverlapOff_image

private def normalOffCover : FinAffineCover curveOverlapOff.toScheme :=
  regularImmersionCoverPullbackIso normalOffIso normalOffAmbientCover

private abbrev normalOffMap := curveOverlapOff.ι ≫ X₀₁.ι
private abbrev normalOffStructure := curveOverlapOff.ι ≫ (X₀₁.ι ≫ sAmbientXL)

private theorem normalOffCover_le (k : Fin normalOffCover.m) :
    normalOffCover.open_ k ≤ normalOffMap ⁻¹ᵁ (X₀₁ ⊓ CW.toAmbient k) := by
  change normalOffIso.hom ⁻¹ᵁ
    ((X₀₁ ⊓ U_C).ι ⁻¹ᵁ (X₀₁ ⊓ CW.toAmbient k)) ≤ _
  rw [← Scheme.Hom.comp_preimage, regularImmersionNestedOpenIso_fac]

private def normalOffColumnPullback :
    KChainMap (fixedColumn sAmbientXL CW.toAmbient 6 X₀₁)
      (cechFormComplex normalOffStructure normalOffCover 6) where
  f n := match n with
    | Int.ofNat q => familyCechPullback (Category.assoc _ _ _)
        (fixedFamily CW.toAmbient X₀₁) normalOffCover.open_ id normalOffCover_le 6 q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext fun x ↦
        familyCechPullback_diff (Category.assoc _ _ _)
          (fixedFamily CW.toAmbient X₀₁) normalOffCover.open_ id normalOffCover_le 6 q x
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- The coherent degree-six overlap row followed by the positive support boundary.
Top-form vanishing makes every representative closed for the exterior derivative. -/
def normalToSupport : OverlapNormalRow →ₗ[GenericField] CurveOverlapSupport hOff :=
  (positiveConnecting rfl overlapAmbientCover hOff 8).comp
    ((H_dR_equiv normalOffStructure hOff normalOffCover 8).toLinearMap.comp
      ((topCechToDeRham normalOffStructure normalOffCover
        (openPullback_topZero curveOverlapOff.ι rfl 7 overlap_seven_subsingleton)).comp
        (normalOffColumnPullback.mapH 2)))

/-- The overlap curve map determined by a specified coherent normal image. -/
def curveOverlapGysin3 (normalImage : OverlapSource →ₗ[GenericField] OverlapNormalRow) :
    OverlapSource →ₗ[GenericField] CurveOverlapSupport hOff :=
  normalToSupport.comp normalImage

/-- The curve map retains its given coherent representative by construction. -/
theorem curve_representative
    (normalImage : OverlapSource →ₗ[GenericField] OverlapNormalRow) (θ : OverlapSource) :
    curveOverlapGysin3 normalImage θ = normalToSupport (normalImage θ) := rfl

end QcrGysinBTCoherentEnlarge

end CoherentEnlarge

section CoherentEnlargeClose

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrHypersurfaceResidue QcrGysinBTSealed
open QcrGysinBTHodge

namespace QcrGysinBTCoherentEnlargeClose

section Boundary

variable {K : Type} [Field K] {A B C : KComplex K}
variable (i : KChainMap A B) (r : KChainMap B C)
variable (hi : ∀ n, Function.Injective (i.f n))
variable (hr : ∀ n, Function.Surjective (r.f n))
variable (hex : ∀ n, LinearMap.range (i.f n) = LinearMap.ker (r.f n))

private def residueSection (n : ℤ) : C.obj n →ₗ[K] B.obj n :=
  ((r.f n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hr n))).choose

private theorem residueSection_spec (n : ℤ) (z : C.obj n) :
    r.f n (residueSection r hr n z) = z :=
  LinearMap.congr_fun
    ((r.f n).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (hr n))).choose_spec z

private def residueBoundaryLift : C.cycles 2 →ₗ[K] A.obj 3 :=
  (i.f 3).leftInverse.comp
    ((B.d 2).comp ((residueSection r hr 2).comp (C.cycles 2).subtype))

include hi hex in
private theorem residueBoundaryLift_spec (z : C.cycles 2) :
    i.f 3 (residueBoundaryLift i r hr z) = B.d 2 (residueSection r hr 2 z) := by
  have hmem : B.d 2 (residueSection r hr 2 z) ∈ LinearMap.range (i.f 3) := by
    rw [hex]
    change r.f 3 (B.d 2 (residueSection r hr 2 z)) = 0
    exact (r.comm_apply 2 _).symm.trans
      ((congrArg (C.d 2) (residueSection_spec r hr 2 z)).trans z.property)
  obtain ⟨a, ha⟩ := hmem
  exact (congrArg (fun b ↦ i.f 3 ((i.f 3).leftInverse b)) ha).symm.trans
    ((congrArg (i.f 3)
      (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (hi 3)) a)).trans ha)

include hi hex in
private theorem residueBoundaryLift_closed (z : C.cycles 2) :
    A.d 3 (residueBoundaryLift i r hr z) = 0 :=
  hi 4 ((i.comm_apply 3 _).symm.trans
    ((congrArg (B.d 3) (residueBoundaryLift_spec i r hi hr hex z)).trans
      ((B.d_d 2 _).trans (map_zero (i.f 4)).symm)))

private def residueBoundaryCycleClass : C.cycles 2 →ₗ[K] A.H 3 :=
  (A.boundariesInCycles 3).mkQ.comp
    ((residueBoundaryLift i r hr).codRestrict (A.cycles 3)
      (residueBoundaryLift_closed i r hi hr hex))

private theorem residueBoundaryCycleClass_eq
    (z : C.cycles 2) (l : B.obj 2) (a : A.cycles 3)
    (hl : r.f 2 l = z.val) (ha : i.f 3 a.val = B.d 2 l) :
    residueBoundaryCycleClass i r hi hr hex z = A.mkH 3 a.val a.property := by
  apply (A.mkH_eq_mkH_iff 3 _ _ _ _).mpr
  have hmem : residueSection r hr 2 z - l ∈ LinearMap.range (i.f 2) :=
    (hex 2).symm ▸ ((map_sub (r.f 2) _ _).trans
      ((congrArg₂ (· - ·) (residueSection_spec r hr 2 z) hl).trans (sub_self z.val)))
  obtain ⟨y, hy⟩ := hmem
  exact (A.mem_boundaries_succ_iff 2 _).mpr ⟨y, hi 3
    ((i.comm_apply 2 y).symm.trans
      ((congrArg (B.d 2) hy).trans ((map_sub (B.d 2) _ _).trans
        ((congrArg₂ (· - ·) (residueBoundaryLift_spec i r hi hr hex z) ha).symm.trans
          (map_sub (i.f 3) _ _).symm))))⟩

private theorem residueBoundaryCycleClass_boundary (z : C.cycles 2)
    (hz : z ∈ C.boundariesInCycles 2) :
    residueBoundaryCycleClass i r hi hr hex z = 0 := by
  obtain ⟨b, hb⟩ := (C.mem_boundaries_succ_iff 1 z.val).mp hz
  exact residueBoundaryCycleClass_eq i r hi hr hex z
    (B.d 1 (residueSection r hr 1 b)) 0
    ((r.comm_apply 1 _).symm.trans
      ((congrArg (C.d 1) (residueSection_spec r hr 1 b)).trans hb))
    ((map_zero (i.f 3)).trans (B.d_d 1 _).symm)

/-- The coherent connecting map of a degreewise short exact sequence.
Only cochains of the fixed coefficient complexes enter this construction. -/
def coherentResidueBoundaryOfExact : C.H 2 →ₗ[K] A.H 3 :=
  (C.boundariesInCycles 2).liftQ (residueBoundaryCycleClass i r hi hr hex)
    (residueBoundaryCycleClass_boundary i r hi hr hex)

/-- Any logarithmic lift computes the same coherent boundary class. -/
theorem coherentResidueBoundaryOfExact_mkH
    (z : C.obj 2) (hz : C.d 2 z = 0) (l : B.obj 2) (a : A.cycles 3)
    (hl : r.f 2 l = z) (ha : i.f 3 a.val = B.d 2 l) :
    coherentResidueBoundaryOfExact i r hi hr hex (C.mkH 2 z hz) =
      A.mkH 3 a.val a.property :=
  residueBoundaryCycleClass_eq i r hi hr hex ⟨z, hz⟩ l a hl ha

end Boundary

section DivisorColumn

variable {K : Type} [Field K] [CharZero K]
variable {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
variable {sZ : Z ⟶ Spec (CommRingCat.of K)} {j : U ⟶ M} {i : Z ⟶ M}
variable {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
variable (D : SmoothDivisorData (K := K) hj hi)

private def regularLogCech (p q : ℕ) :
    cechObj sM D.covM.open_ p q →ₗ[K] D.logBicomplex.obj p q where
  toFun c := ⟨fun α ↦ deRhamMap (D.mapU α) p (c α),
    fun α ↦ deRhamMap_mem_logForms (D.mapU α) (D.t α) p (c α)⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' a c := Subtype.ext (funext fun α ↦ map_smul _ a (c α))

omit [CharZero K] in
private theorem regularLogCech_diff (p q : ℕ) (c : cechObj sM D.covM.open_ p q) :
    D.logBicomplex.dV p q (regularLogCech D p q c) =
      regularLogCech D p (q + 1) (cechDiff sM D.covM.open_ p q c) :=
  Subtype.ext (QcrGysinBTGlobalEnlargeDet.familyCechPullback_diff hj
    D.covM.open_ D.covU.open_ id D.hUle p q c)

/-- Inclusion of regular forms into logarithmic forms at fixed form degree. -/
def regularLogColumn (p : ℕ) :
    KChainMap (cechFormComplex sM D.covM p)
      (KBicomplexHom.colComplex D.logBicomplex p) where
  f n := match n with
    | Int.ofNat q => regularLogCech D p q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext (regularLogCech_diff D p q)
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- Poincaré residue as a map of coherent Čech columns. -/
def logResidueColumn (p : ℕ) :
    KChainMap (KBicomplexHom.colComplex D.logBicomplex (p + 1))
      (cechFormComplex sZ D.covZ p) where
  f n := match n with
    | Int.ofNat q => logCechResidue D p q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext fun c ↦ (logCechResidue_dV D p q c).symm
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

omit [CharZero K] in
/-- Regular forms embed in logarithmic forms on every coherent cochain group. -/
theorem regularLogColumn_injective (p : ℕ) (n : ℤ) :
    Function.Injective ((regularLogColumn D p).f n) := by
  cases n with
  | negSucc _ => exact fun x y _ ↦ @Subsingleton.elim PUnit inferInstance x y
  | ofNat q =>
    exact fun x y h ↦ funext fun α ↦
      (D.hLoc α).deRhamMap_injective_of_smooth (D.hSmooth α) p
        (congrFun (congrArg Subtype.val h) α)

/-- Residues lift degreewise, before any totalization or supported realization. -/
theorem logResidueColumn_surjective (p : ℕ) (n : ℤ) :
    Function.Surjective ((logResidueColumn D p).f n) := by
  cases n with
  | negSucc _ => exact fun x ↦ ⟨0, @Subsingleton.elim PUnit inferInstance _ x⟩
  | ofNat q =>
    intro c
    choose b hb using fun α : Fin (q + 1) → Fin D.covM.m ↦
      localRes_surjective (D.hLoc α) (D.hQuot α) (D.hSmooth α) p (c α)
    exact ⟨⟨fun α ↦ (b α).val, fun α ↦ (b α).property⟩, funext hb⟩

/-- The residue sequence is exact on coherent cochains in each degree. -/
theorem logResidueColumn_exact (p : ℕ) (n : ℤ) :
    LinearMap.range ((regularLogColumn D (p + 1)).f n) =
      LinearMap.ker ((logResidueColumn D p).f n) := by
  cases n with
  | negSucc _ =>
    exact @Subsingleton.elim (Submodule K PUnit) inferInstance _ _
  | ofNat q =>
    apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      exact funext fun α ↦
        ((localRes_exact (D.hLoc α) (D.hQuot α) (D.hSmooth α)).2 p
          ⟨deRhamMap (D.mapU α) (p + 1) (b α),
            deRhamMap_mem_logForms (D.mapU α) (D.t α) (p + 1) (b α)⟩).mpr ⟨b α, rfl⟩
    · intro c hc
      choose b hb using fun α : Fin (q + 1) → Fin D.covM.m ↦
        ((localRes_exact (D.hLoc α) (D.hQuot α) (D.hSmooth α)).2 p
          ⟨c.val α, c.property α⟩).mp (congrFun hc α)
      exact ⟨b, Subtype.ext (funext hb)⟩

/-- The divisor residue boundary on the coherent row, prior to de Rham
realization and enlargement of support. -/
def coherentDivisorBoundary (p : ℕ) :
    H_cech sZ D.covZ p 2 →ₗ[K] H_cech sM D.covM (p + 1) 3 :=
  coherentResidueBoundaryOfExact (regularLogColumn D (p + 1)) (logResidueColumn D p)
    (regularLogColumn_injective D (p + 1)) (logResidueColumn_surjective D p)
    (logResidueColumn_exact D p)

/-- The fixed-degree divisor boundary is computed by differentiating any
logarithmic lift in the Čech direction. -/
theorem coherentDivisorBoundary_mkH (p : ℕ)
    (z : cechObj sZ D.covZ.open_ p 2) (hz : cechDiff sZ D.covZ.open_ p 2 z = 0)
    (l : D.logBicomplex.obj (p + 1) 2)
    (a : (cechFormComplex sM D.covM (p + 1)).cycles 3)
    (hl : logCechResidue D p 2 l = z)
    (ha : (regularLogColumn D (p + 1)).f 3 a.val = D.logBicomplex.dV (p + 1) 2 l) :
    coherentDivisorBoundary D p ((cechFormComplex sZ D.covZ p).mkH 2 z hz) =
      (cechFormComplex sM D.covM (p + 1)).mkH 3 a.val a.property :=
  coherentResidueBoundaryOfExact_mkH (regularLogColumn D (p + 1)) (logResidueColumn D p)
    (regularLogColumn_injective D (p + 1)) (logResidueColumn_surjective D p)
    (logResidueColumn_exact D p) z hz l a hl ha

end DivisorColumn

end QcrGysinBTCoherentEnlargeClose

end CoherentEnlargeClose

section CoherentEnlargeFinal

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrHypersurfaceResidue QcrGysinBTSealed QcrGysinBTHodge
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalEnlargeDet
open QcrGysinBTGlobalCurveGysinBridge QcrGysinBTCoherentEnlargeClose
open QcrGysinBTMonicFractions QcrGysinBTCoherentRow
open QcrGysinBTOverlapDivisorBridge QcrGysinBTDivisorRoof
open QcrGysinClass QcrGysinBTFinal QcrGysinBTGlobalBridge
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTMonicProjectiveTraceSeal
open QcrGysinBT QcrGysinBTMVImage QcrGysinBTCurveCoverMV QcrGysinBTMVSourceGlue
open QcrSymbols
open QcrGysinBTCoherentRowSeal
open QcrGysinBTRegularNumerator
open QcrGysinBTMonicCover

attribute [local implicit_reducible] divisorMVOpen
attribute [local irreducible] sAmbientP5L ambientToProjective

namespace QcrGysinBTCoherentEnlargeFinal

section OpenFamilies

variable {K : Type} [Field K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ sY = sX)
variable {m : ℕ} (V : Fin m → X.Opens)

private theorem image_inter {q : ℕ} (α : Fin (q + 1) → Fin m) :
    f ''ᵁ opensInter V α = opensInter (fun i ↦ f ''ᵁ V i) α := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_opensInter _ _ _).mpr fun i ↦
      ⟨x, (mem_opensInter V α x).mp hx i, rfl⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_opensInter _ _ y).mp hy 0
    refine ⟨x, (mem_opensInter V α x).mpr fun i ↦ ?_, rfl⟩
    obtain ⟨z, hz, hzx⟩ := (mem_opensInter _ _ _).mp hy i
    exact f.isOpenEmbedding.injective hzx ▸ hz

private theorem image_family_le (i : Fin m) : V i ≤ f ⁻¹ᵁ (f ''ᵁ V i) :=
  (f.preimage_image_eq (V i)).ge

private def imageColumnPullback (p : ℕ) :
    KChainMap (cechCohomComplex sY (fun i ↦ f ''ᵁ V i) p)
      (cechCohomComplex sX V p) where
  f n := match n with
    | Int.ofNat q => familyCechPullback hf _ V id (image_family_le f V) p q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext (familyCechPullback_diff hf _ V id
        (image_family_le f V) p q)
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

private theorem imageColumnPullback_isQuasiIso (p : ℕ) :
    (imageColumnPullback f hf V p).IsQuasiIso := by
  apply KChainMap.isQuasiIso_of_bijective
  intro n
  cases n with
  | negSucc _ =>
    change Function.Bijective (0 : PUnit →ₗ[K] PUnit)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | ofNat q =>
    have h (α : Fin (q + 1) → Fin m) : Function.Bijective
        (deRhamMap (secPullback hf
          (show opensInter V α ≤ f ⁻¹ᵁ opensInter (fun i ↦ f ''ᵁ V i) (id ∘ α) from
            fun x hx ↦ (mem_opensInter (fun i ↦ f ''ᵁ V i) (id ∘ α) (f x)).mpr fun i ↦
              ⟨x, (mem_opensInter V α x).mp hx i, rfl⟩)) p) := by
      exact (formsEquiv (AlgEquiv.ofBijective (secPullback hf _)
        (by
          change Function.Bijective (f.appLE _ _ _).hom
          exact KunnethPullbackAux.bijective_appLE_of_eq f (image_inter f V α) _)) p).bijective
    exact ⟨fun x y hxy ↦ funext fun α ↦ (h α).injective (congrFun hxy α),
      fun y ↦ ⟨fun α ↦ ((h α).surjective (y α)).choose,
        funext fun α ↦ ((h α).surjective (y α)).choose_spec⟩⟩

end OpenFamilies

section RestrictFamilies

variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m k : ℕ}
variable (V : Fin m → X.Opens) (D : Fin k → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ i, IsAffineOpen (D i))
variable (hle : (⨆ i, D i) ≤ ⨆ i, V i)

private def restrictedFamily (i : Fin (m * k)) : X.Opens :=
  V (finProdFinEquiv.symm i).1 ⊓ D (finProdFinEquiv.symm i).2

omit [X.IsSeparated] in
include hle in
private theorem restrictedFamily_union :
    ⨆ i, restrictedFamily V D i = ⨆ i, D i := by
  apply le_antisymm
  · exact iSup_le fun i ↦ inf_le_right.trans (le_iSup D _)
  · intro x hx
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hle hx)
    apply TopologicalSpace.Opens.mem_iSup.mpr
    exact ⟨finProdFinEquiv (i, j), by
      change x ∈ V (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 ⊓
        D (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
      simpa only [Equiv.symm_apply_apply] using (show x ∈ V i ⊓ D j from ⟨hi, hj⟩)⟩

/-- Restrict coherent Čech cohomology through the intersection cover.
No refinement of individual target opens is assumed. -/
def coherentOpenRestriction (p : ℕ) (n : ℤ) :
    (cechCohomComplex s V p).H n →ₗ[K] (cechCohomComplex s D p).H n :=
  (coefficientCoverEquiv s (restrictedFamily V D) D
    (fun _ ↦ (hV _).inf (hD _)) hD (restrictedFamily_union V D hle) p n).toLinearMap.comp
      ((familyCechRestrictionMap s V (restrictedFamily V D)
        (fun i ↦ (finProdFinEquiv.symm i).1) (fun _ ↦ inf_le_left) p).mapH n)

end RestrictFamilies

section PrincipalFractions

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) {c : ℕ} (t : Fin (c + 1) → Sec s W)

private def principalCycleFraction (p : ℕ) :
    (cechCohomComplex s (basicOpenFam s t) p).cycles c →ₗ[K]
      GenFrac (deRhamSec s W p) t :=
  (topRowProjection t p).comp ((principalCoefficientRestriction s hW t p c).comp
    ((cechCohomComplex s (basicOpenFam s t) p).cycles c).subtype)

private theorem principalCycleFraction_boundary (p : ℕ)
    (x : (cechCohomComplex s (basicOpenFam s t) p).cycles c)
    (hx : x ∈ (cechCohomComplex s (basicOpenFam s t) p).boundariesInCycles c) :
    principalCycleFraction s hW t p x = 0 := by
  cases c with
  | zero =>
    obtain ⟨b, hb⟩ := hx
    have hb' : x.val = 0 := by
      exact hb.symm.trans (map_zero _)
    exact (congrArg ((topRowProjection t p).comp
      (principalCoefficientRestriction s hW t p 0)) hb').trans (map_zero _)
  | succ c =>
    obtain ⟨b, hb⟩ :=
      ((cechCohomComplex s (basicOpenFam s t) p).mem_boundaries_succ_iff c x.val).mp hx
    change cechObj s (basicOpenFam s t) p c at b
    change cechDiff s (basicOpenFam s t) p c b = x.val at hb
    change topRowProjection t p (principalCoefficientRestriction s hW t p (c + 1) x.val) = 0
    rw [← hb, principalCoefficientRestriction_cech]
    exact topRowProjection_dV t p _

/-- Project a principal Čech class to the top generalized-fraction quotient.
This construction works for any positive number of principal opens. -/
def principalCechToFraction (p : ℕ) :
    (cechCohomComplex s (basicOpenFam s t) p).H c →ₗ[K]
      GenFrac (deRhamSec s W p) t :=
  ((cechCohomComplex s (basicOpenFam s t) p).boundariesInCycles c).liftQ
    (principalCycleFraction s hW t p) (principalCycleFraction_boundary s hW t p)

end PrincipalFractions

attribute [local irreducible] Sec Sec.commRing Sec.algebra

private abbrev curveAmbientOpen := divisorMVOpen 3 ⊓ projectiveCurveComplement
private abbrev curveHypersurfaceOpen := ambientToProjective ⁻¹ᵁ curveAmbientOpen
private abbrev overlapDivisor := divisorMVComplementData 3

private def normalBoundaryFamily (i : Fin overlapDivisor.covZ.m) : ambientXL.Opens :=
  curveHypersurfaceOpen.ι ''ᵁ overlapDivisor.covZ.open_ i

private theorem normalBoundaryFamily_affine (i : Fin overlapDivisor.covZ.m) :
    IsAffineOpen (normalBoundaryFamily i) :=
  (overlapDivisor.covZ.isAffine i).image_of_isOpenImmersion curveHypersurfaceOpen.ι

private theorem normalBoundaryFamily_union :
    ⨆ i, normalBoundaryFamily i = X₀₁ ⊓ U_C := by
  change (⨆ i, curveHypersurfaceOpen.ι ''ᵁ overlapDivisor.covZ.open_ i) = _
  rw [← Scheme.Hom.image_iSup, overlapDivisor.covZ.covers,
    Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  exact QcrGysinBTCoherentEnlarge.overlap_hypersurface_complement

private theorem normalFamily_union :
    ⨆ i, fixedFamily CW.toAmbient X₀₁ i = ⨆ i, normalBoundaryFamily i := by
  rw [normalBoundaryFamily_union]
  change (⨆ i, X₀₁ ⊓ CW.toAmbient i) = _
  rw [← inf_iSup_eq, CW.toAmbient_iSup]

/-- The coherent normal row expressed on the curve-complement divisor cover. -/
def normalToDivisorColumn :
    OverlapNormalRow →ₗ[GenericField]
      H_cech (curveHypersurfaceOpen.ι ≫ sAmbientXL) overlapDivisor.covZ 6 2 :=
  ((imageColumnPullback curveHypersurfaceOpen.ι rfl overlapDivisor.covZ.open_ 6).mapH 2).comp
    (coefficientCoverEquiv sAmbientXL (fixedFamily CW.toAmbient X₀₁) normalBoundaryFamily
      (fun i ↦ X₀₁_isAffine.inf (CW.toAmbient_isAffine i)) normalBoundaryFamily_affine
      normalFamily_union 6 2).toLinearMap

private abbrev overlapStructure := monicOverlapOpen.ι ≫ sAmbientP5L

private abbrev curveAmbientInclusion : curveAmbientOpen.toScheme ⟶ monicOverlapOpen.toScheme :=
  ambientP5L.homOfLE (inf_le_left : curveAmbientOpen ≤ monicOverlapOpen)

private instance : IsOpenImmersion curveAmbientInclusion :=
  inferInstanceAs (IsOpenImmersion (ambientP5L.homOfLE
    (inf_le_left : curveAmbientOpen ≤ monicOverlapOpen)))

private theorem curveAmbientInclusion_structure :
    curveAmbientInclusion ≫ overlapStructure = curveAmbientOpen.ι ≫ sAmbientP5L := by
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun f : curveAmbientOpen.toScheme ⟶ ambientP5L ↦ f ≫ sAmbientP5L)
      (Scheme.homOfLE_ι ambientP5L (inf_le_left : curveAmbientOpen ≤ monicOverlapOpen)))

private def ambientBoundaryFamily (i : Fin overlapDivisor.covM.m) :
    monicOverlapOpen.toScheme.Opens :=
  curveAmbientInclusion ''ᵁ overlapDivisor.covM.open_ i

private theorem ambientBoundaryFamily_affine (i : Fin overlapDivisor.covM.m) :
    IsAffineOpen (ambientBoundaryFamily i) :=
  (overlapDivisor.covM.isAffine i).image_of_isOpenImmersion curveAmbientInclusion

private theorem ambientBoundaryFamily_union :
    ⨆ i, ambientBoundaryFamily i = curveAmbientInclusion.opensRange := by
  change (⨆ i, curveAmbientInclusion ''ᵁ overlapDivisor.covM.open_ i) = _
  rw [← Scheme.Hom.image_iSup, overlapDivisor.covM.covers,
    Scheme.Hom.image_top_eq_opensRange]

private abbrev overlapCoordinates := QcrGysinBTOverlapChartInst.overlapCoordinates

/-- The four frozen monic equations on the affine overlap. -/
abbrev monicOverlapFour : Fin 4 → S := mPoly m_R

private abbrev overlapMonics : Fin 4 → Sec overlapStructure ⊤ :=
  overlapCoordinates ∘ monicOverlapFour

private theorem overlapMonics_affine (i : Fin 4) :
    IsAffineOpen (basicOpenFam overlapStructure overlapMonics i) :=
  QcrGysinBTMVImageClose.monicOverlap_top_isAffine.basicOpen _

private theorem overlapMonics_le_curve :
    (⨆ i, basicOpenFam overlapStructure overlapMonics i) ≤ ⨆ i, ambientBoundaryFamily i := by
  have hr : curveAmbientInclusion.opensRange = monicOverlapOpen.ι ⁻¹ᵁ curveAmbientOpen :=
    Scheme.opensRange_homOfLE (inf_le_left : curveAmbientOpen ≤ monicOverlapOpen)
  rw [ambientBoundaryFamily_union, hr]
  change basicOpenSup overlapStructure overlapMonics ≤ monicOverlapOpen.ι ⁻¹ᵁ curveAmbientOpen
  rw [show basicOpenSup overlapStructure overlapMonics =
      QcrGysinBTMVImageClose.monicOverlapComplement from
    QcrGysinBTMVImageClose.basicOpenSup_mappedOverlapMonics]
  exact fun x hx ↦ ⟨x.property, monicComplementUnion_le_curveComplement hx⟩

private def fractionCoordinates :
    GenFrac (deRhamSec overlapStructure ⊤ 7) overlapMonics →ₗ[GenericField] OverlapFractions := by
  let F := genFracMap overlapCoordinates.symm.toAlgHom overlapMonics 7
  have h : overlapCoordinates.symm.toAlgHom ∘ overlapMonics = monicOverlapFour :=
    funext fun i ↦ overlapCoordinates.symm_apply_apply (monicOverlapFour i)
  change GenFrac (deRhamSec overlapStructure ⊤ 7) overlapMonics →ₗ[GenericField]
    GenFrac (deRhamModule GenericField S 7) monicOverlapFour
  exact h ▸ F

/-- Restrict the coherent divisor target to the four monic opens and express
its top Čech class in the frozen affine fraction presentation. -/
def divisorColumnToFractions :
    H_cech (curveAmbientOpen.ι ≫ sAmbientP5L) overlapDivisor.covM 7 3 →ₗ[GenericField]
      OverlapFractions :=
  fractionCoordinates.comp
    ((principalCechToFraction overlapStructure
      QcrGysinBTMVImageClose.monicOverlap_top_isAffine overlapMonics 7).comp
      ((coherentOpenRestriction overlapStructure ambientBoundaryFamily
        (basicOpenFam overlapStructure overlapMonics) ambientBoundaryFamily_affine
        overlapMonics_affine overlapMonics_le_curve 7 3).comp
          ((imageColumnPullback_isQuasiIso curveAmbientInclusion
            curveAmbientInclusion_structure overlapDivisor.covM.open_ 7).equiv 3).symm.toLinearMap))

/-- The fixed-degree divisor residue boundary followed by restriction to
the monic four-open complement, before total de Rham realization. -/
def coherentEnlarge : OverlapNormalRow →ₗ[GenericField] OverlapFractions :=
  divisorColumnToFractions.comp
    ((coherentDivisorBoundary overlapDivisor 6).comp normalToDivisorColumn)

/-- Any logarithmic lift computes the fraction assigned by `coherentEnlarge`.
All representatives remain in the fixed coherent columns. -/
theorem coherentEnlarge_mkH (x : OverlapNormalRow)
    (z : cechObj (curveHypersurfaceOpen.ι ≫ sAmbientXL) overlapDivisor.covZ.open_ 6 2)
    (hz : cechDiff (curveHypersurfaceOpen.ι ≫ sAmbientXL) overlapDivisor.covZ.open_ 6 2 z = 0)
    (l : overlapDivisor.logBicomplex.obj 7 2)
    (a : (cechFormComplex (curveAmbientOpen.ι ≫ sAmbientP5L) overlapDivisor.covM 7).cycles 3)
    (hx : normalToDivisorColumn x =
      (cechFormComplex (curveHypersurfaceOpen.ι ≫ sAmbientXL) overlapDivisor.covZ 6).mkH 2 z hz)
    (hl : logCechResidue overlapDivisor 6 2 l = z)
    (ha : (regularLogColumn overlapDivisor 7).f 3 a.val = overlapDivisor.logBicomplex.dV 7 2 l) :
    coherentEnlarge x = divisorColumnToFractions
      ((cechFormComplex (curveAmbientOpen.ι ≫ sAmbientP5L) overlapDivisor.covM 7).mkH
        3 a.val a.property) :=
  congrArg divisorColumnToFractions
    ((congrArg (coherentDivisorBoundary overlapDivisor 6) hx).trans
      (coherentDivisorBoundary_mkH overlapDivisor 6 z hz l a hl ha))

section TotalSign

open QcrGysinBTDivisorNormClose

variable {K : Type} [Field K] [CharZero K]
variable {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
variable {sZ : Z ⟶ Spec (CommRingCat.of K)} {j : U ⟶ M} {i : Z ⟶ M}
variable {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
variable (D : SmoothDivisorData (K := K) hj hi)

omit [CharZero K] in
/-- The coherent Čech differential in form degree seven acquires a minus
sign under totalization. This statement precedes supported realization. -/
theorem logLift_totalDifferential_neg
    (hZero : ∀ T : U.Opens, IsAffineOpen T → Subsingleton (deRhamSec sU T 8))
    (l : D.logBicomplex.obj 7 2) (a : cechObj sM D.covM.open_ 7 3)
    (ha : (regularLogColumn D 7).f 3 a = D.logBicomplex.dV 7 2 l) :
    D.logComplex.d 9 (D.logBicomplex.totSingle (by decide : 7 + 2 = 9) l) =
      -D.incl1.f 10 ((cechDeRhamBicomplex sM D.covM).totSingle
        (by decide : 7 + 3 = 10) a) := by
  have hH : D.logBicomplex.dH 7 2 l = 0 :=
    Subtype.ext (funext fun α ↦ (hZero _ (D.covU.inter_isAffine α)).elim _ _)
  have hreg : D.incl1.f 10 ((cechDeRhamBicomplex sM D.covM).totSingle
      (by decide : 7 + 3 = 10) a) =
      D.logBicomplex.totSingle (by decide : 7 + 3 = 10) ((regularLogColumn D 7).f 3 a) := by
    exact totSingle_pointwise (cechDeRhamBicomplex sM D.covM) D.logBicomplex
      (fun p q ↦ (regularLogColumn D p).f q) (fun _ _ ↦ map_zero _) rfl a
  change D.logBicomplex.totD 9 (D.logBicomplex.totSingle (by decide : 7 + 2 = 9) l) =
    -(show D.logBicomplex.totObj 10 from D.incl1.f 10
      ((cechDeRhamBicomplex sM D.covM).totSingle (by decide : 7 + 3 = 10) a))
  rw [KBicomplex.totD_totSingle_of_dH_eq_zero _ rfl l hH, hreg, ha]
  simpa only [show (-1 : ℤ) ^ 7 = -1 from rfl, neg_one_zsmul] using
    totSingle_neg D.logBicomplex (by decide : 7 + 3 = 9 + 1) (D.logBicomplex.dV 7 2 l)

end TotalSign

end QcrGysinBTCoherentEnlargeFinal

end CoherentEnlargeFinal

section CoherentDivisorRep

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrHypersurfaceResidue QcrGysinBTSealed
open QcrGysinBTCoherentEnlargeClose
open QcrGysinBTCoherentEnlargeFinal hiding overlapDivisor
open QcrGysinBTDivisorRoof QcrGysinBTOverlapDivisorBridge
open QcrGysinClass QcrGysinBT QcrGysinBTGlobalBridge
open QcrGysinBTGlobalEnlargeDet

attribute [local irreducible] Sec Sec.commRing Sec.algebra sAmbientP5L ambientToProjective

namespace QcrGysinBTCoherentDivisorRep

private abbrev overlapDivisor := divisorMVComplementData 3

private abbrev boundaryStructure :=
  (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).ι ≫ sAmbientXL

private abbrev ambientStructure :=
  (divisorMVOpen 3 ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L

/-- Every normal-row class admits a logarithmic lift and a regular coherent boundary. -/
theorem logarithmic_representative_exists (x : OverlapNormalRow) :
    ∃ (z : (cechFormComplex boundaryStructure overlapDivisor.covZ 6).cycles 2)
      (l : overlapDivisor.logBicomplex.obj 7 2)
      (a : (cechFormComplex ambientStructure overlapDivisor.covM 7).cycles 3),
      normalToDivisorColumn x =
          (cechFormComplex boundaryStructure overlapDivisor.covZ 6).mkH 2 z.val z.property ∧
        logCechResidue overlapDivisor 6 2 l = z.val ∧
        (regularLogColumn overlapDivisor 7).f 3 a.val = overlapDivisor.logBicomplex.dV 7 2 l ∧
        coherentEnlarge x = divisorColumnToFractions
          ((cechFormComplex ambientStructure overlapDivisor.covM 7).mkH 3 a.val a.property) := by
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective
    ((cechFormComplex boundaryStructure overlapDivisor.covZ 6).boundariesInCycles 2)
    (normalToDivisorColumn x)
  obtain ⟨l, hl⟩ := logResidueColumn_surjective overlapDivisor 6 2 z.val
  have hker : (logResidueColumn overlapDivisor 6).f 3
      (overlapDivisor.logBicomplex.dV 7 2 l) = 0 :=
    ((logResidueColumn overlapDivisor 6).comm_apply 2 l).symm.trans
      ((congrArg ((cechFormComplex boundaryStructure overlapDivisor.covZ 6).d 2) hl).trans
        z.property)
  obtain ⟨a, ha⟩ := (show overlapDivisor.logBicomplex.dV 7 2 l ∈
      LinearMap.range ((regularLogColumn overlapDivisor 7).f 3) from
    (logResidueColumn_exact overlapDivisor 6 3).symm ▸ hker)
  have hac : (cechFormComplex ambientStructure overlapDivisor.covM 7).d 3 a = 0 :=
    regularLogColumn_injective overlapDivisor 7 4
      (((regularLogColumn overlapDivisor 7).comm_apply 3 a).symm.trans
        ((congrArg (overlapDivisor.logBicomplex.dV 7 3) ha).trans
          ((LinearMap.congr_fun (overlapDivisor.logBicomplex.dV_dV 7 2) l).trans
            (map_zero _).symm)))
  exact ⟨z, l, ⟨a, hac⟩, hz.symm, hl, ha,
    coherentEnlarge_mkH x z.val z.property l ⟨a, hac⟩ hz.symm hl ha⟩

/-- The actual overlap logarithmic lift has total differential with sign `-1`. -/
theorem logarithmic_totalDifferential_neg
    (l : overlapDivisor.logBicomplex.obj 7 2)
    (a : cechObj ambientStructure overlapDivisor.covM.open_ 7 3)
    (ha : (regularLogColumn overlapDivisor 7).f 3 a =
      overlapDivisor.logBicomplex.dV 7 2 l) :
    overlapDivisor.logComplex.d 9
        (overlapDivisor.logBicomplex.totSingle (by decide : 7 + 2 = 9) l) =
      -overlapDivisor.incl1.f 10
        ((cechDeRhamBicomplex ambientStructure overlapDivisor.covM).totSingle
          (by decide : 7 + 3 = 10) a) :=
  logLift_totalDifferential_neg overlapDivisor
    (QcrGysinBTDivisorNorm.openPullback_topZero _ rfl 8
      (ambientChart_topZero (divisorMVOpen 3 ⊓ projectiveCurveComplement))) l a ha

end QcrGysinBTCoherentDivisorRep

end CoherentDivisorRep

section CoherentDivisorRepClose

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrSymbols QcrHypersurfaceResidue QcrGysinClass QcrGysinBT
open QcrGysinBTGlobalBridge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTMonicFractions
open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTMonicCover
open QcrGysinBTOverlapDivisorBridge QcrGysinBTDivisorRoof
open QcrGysinBTCoherentEnlarge QcrGysinBTCoherentEnlargeClose
open QcrGysinBTCoherentEnlargeFinal hiding
  fractionCoordinates overlapCoordinates overlapMonics overlapStructure
open QcrGysinBTCoherentDivisorRep
open QcrGysinBTMVSource QcrGysinBTMVSourceGlue
open QcrGysinBTRegularNumerator
open QcrGysinBTMVImage QcrGysinBTFinal
open QcrGysinBTCoherentRow QcrGysinBTCoherentRowSeal
open QcrGysinBTGlobalCurveGysinBridge QcrGysinBTGlobalCurveGysinQuasiIso

namespace QcrGysinBTCoherentDivisorRepClose

section FirstPowerFraction

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K))
variable (hTop : IsAffineOpen (⊤ : X.Opens)) {c : ℕ} (t : Fin (c + 2) → Sec s ⊤)

private theorem firstPower_id_top (p : ℕ) (ω : deRhamSec s ⊤ p) :
    firstPowerCechCochain s t ω (ordRefl (c + 2)) =
      (∏ i, Ring.inverse (secRes s
        (le_top : opensInter (basicOpenFam s t) (ordRefl (c + 2)) ≤ ⊤) (t i))) •
      deRhamSecRes s
        (le_top : opensInter (basicOpenFam s t) (ordRefl (c + 2)) ≤ ⊤) p ω := by
  change (secRes s _
      (((1 : Matrix (Fin (c + 2)) (Fin (c + 2)) (Sec s ⊤)).submatrix id id).det) *
      ∏ i, Ring.inverse (secRes s _ (t i))) • deRhamSecRes s _ p ω = _
  rw [Matrix.submatrix_id_id, Matrix.det_one, map_one, one_mul]

private theorem principalFirstFraction_top (p : ℕ) (ω : deRhamSec s ⊤ p) :
    principalCechToFraction s hTop t p
      ((cechCohomComplex s (basicOpenFam s t) p).mkH (Int.ofNat (c + 1))
        (firstPowerCechCochain s t ω) (firstPowerCechCochain_closed s t ω)) =
      genFrac ω t := by
  let hI : opensInter (basicOpenFam s t) (ordRefl (c + 2)) ≤ ⊤ := le_top
  let F := (locSubMapK (K := K) t
    (Finset.subset_univ (ordFinset (ordRefl (c + 2))))).comp
      (localizationToIntersection s hTop t (ordRefl (c + 2))).symm.toAlgHom
  have hbase (a : Sec s ⊤) : F (secRes s hI a) = algebraMap (Sec s ⊤) _ a := by
    change locSubMap t (Finset.subset_univ (ordFinset (ordRefl (c + 2))))
      ((localizationToIntersection s hTop t (ordRefl (c + 2))).symm
        (secRes s hI a)) = _
    rw [← localizationToIntersection_algebraMap s hTop t (ordRefl (c + 2)) a,
      AlgEquiv.symm_apply_apply, locSubMap_algebraMap]
  have hu (i : Fin (c + 2)) : IsUnit (secRes s hI (t i)) := by
    have h : IsUnit (secRes s (X.basicOpen_le (secToΓ s ⊤ (t i))) (t i)) :=
      X.toRingedSpace.isUnit_res_basicOpen (secToΓ s ⊤ (t i))
    have hi : opensInter (basicOpenFam s t) (ordRefl (c + 2)) ≤
        X.basicOpen (secToΓ s ⊤ (t i)) :=
      opensInter_le (basicOpenFam s t) (ordRefl (c + 2)) i
    have h' := h.map (secRes s hi).toRingHom
    change IsUnit (secRes s hi (secRes s (X.basicOpen_le (secToΓ s ⊤ (t i))) (t i))) at h'
    rw [← AlgHom.comp_apply, secRes_comp] at h'
    exact h'
  have hinv : F (∏ i, Ring.inverse (secRes s hI (t i))) =
      IsLocalization.Away.invSelf (∏ i, t i) (S := LocFull (Sec s ⊤) t) := by
    apply (IsLocalization.Away.algebraMap_isUnit (∏ i, t i)
      (S := LocFull (Sec s ⊤) t)).mul_left_cancel
    rw [IsLocalization.Away.mul_invSelf, ← hbase, ← map_mul, map_prod,
      ← Finset.prod_mul_distrib]
    simp only [Ring.mul_inverse_cancel _ (hu _), Finset.prod_const_one, map_one]
  change coherentQuotient t p
    (deRhamMap (locSubMapK t (Finset.subset_univ (ordFinset (ordRefl (c + 2))))) p
      (deRhamMap (localizationToIntersection s hTop t (ordRefl (c + 2))).symm.toAlgHom p
        (firstPowerCechCochain s t ω (ordRefl (c + 2))))) = _
  rw [← deRhamMap_comp_apply]
  change coherentQuotient t p
    (deRhamMap F p (firstPowerCechCochain s t ω (ordRefl (c + 2)))) = _
  rw [firstPower_id_top, deRhamMap_smul, hinv]
  have hcomp : F.comp (secRes s hI) =
      IsScalarTower.toAlgHom K (Sec s ⊤) (LocFull (Sec s ⊤) t) := AlgHom.ext hbase
  change coherentQuotient t p (IsLocalization.Away.invSelf (∏ i, t i) •
    deRhamMap F p (deRhamMap (secRes s hI) p ω)) = _
  rw [← deRhamMap_comp_apply, hcomp]
  rw [← deRhamModuleBaseChange_tmul]
  change (coherentFractionEquiv t p).symm ((coherentFractionEquiv t p) (genFrac ω t)) = _
  exact (coherentFractionEquiv t p).symm_apply_apply _

end FirstPowerFraction

attribute [local irreducible] Sec Sec.commRing Sec.algebra sAmbientP5L ambientToProjective
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] QcrGysinBTMVImageClose.overlapSupportPresentationEquiv
attribute [local irreducible] firstPowerSupportClass
attribute [local irreducible] m_R fractionBoundaries overlapFractionToSupport

section TopCech73

variable {K : Type} [Field K] {Y : Scheme} [Y.IsSeparated]
variable (s : Y ⟶ Spec (CommRingCat.of K)) (C : FinAffineCover Y)
variable (hZero : ∀ T : Y.Opens, IsAffineOpen T → Subsingleton (deRhamSec s T 8))

private def topSingle73 : cechObj s C.open_ 7 3 →ₗ[K]
    (cechDeRhamBicomplex s C).totObj 10 where
  toFun := (cechDeRhamBicomplex s C).totSingle (by decide : 7 + 3 = 10)
  map_add' x y := by
    funext p q h
    change (cechDeRhamBicomplex s C).totSingle (by decide : 7 + 3 = 10) (x + y) p q h =
      (cechDeRhamBicomplex s C).totSingle (by decide : 7 + 3 = 10) x p q h +
        (cechDeRhamBicomplex s C).totSingle (by decide : 7 + 3 = 10) y p q h
    by_cases hp : p = 7
    · subst p
      have hq : q = 3 := by have := h.down; omega
      subst q
      simp only [KBicomplex.totSingle, ↓reduceDIte]
      rfl
    · simp only [KBicomplex.totSingle, hp, ↓reduceDIte, add_zero]
  map_smul' a x := by
    funext p q h
    change (cechDeRhamBicomplex s C).totSingle (by decide : 7 + 3 = 10) (a • x) p q h =
      a • (cechDeRhamBicomplex s C).totSingle (by decide : 7 + 3 = 10) x p q h
    by_cases hp : p = 7
    · subst p
      have hq : q = 3 := by have := h.down; omega
      subst q
      simp only [KBicomplex.totSingle, ↓reduceDIte]
      rfl
    · simp only [KBicomplex.totSingle, hp, ↓reduceDIte, smul_zero]

include hZero in
private theorem topCech73_dH_zero (q : ℕ) (x : cechObj s C.open_ 7 q) :
    cechDeRhamDH s C 7 q x = 0 :=
  funext fun α ↦ (hZero _ (C.inter_isAffine α)).elim _ _

private def topCycleClass73 : (cechFormComplex s C 7).cycles 3 →ₗ[K]
    (cechDeRhamComplex s C).H 10 :=
  ((cechDeRhamComplex s C).boundariesInCycles 10).mkQ.comp
    (((topSingle73 s C).comp ((cechFormComplex s C 7).cycles 3).subtype).codRestrict
      ((cechDeRhamComplex s C).cycles 10) (fun x ↦
        (cechDeRhamBicomplex s C).totSingle_closed (by decide : 7 + 3 = 10) x.val
          (topCech73_dH_zero s C hZero 3 x.val) x.property))

private theorem topCycleClass73_boundary
    (x : (cechFormComplex s C 7).cycles 3)
    (hx : x ∈ (cechFormComplex s C 7).boundariesInCycles 3) :
    topCycleClass73 s C hZero x = 0 := by
  obtain ⟨b, hb⟩ := ((cechFormComplex s C 7).mem_boundaries_succ_iff 2 x.val).mp hx
  change cechObj s C.open_ 7 2 at b
  change cechDiff s C.open_ 7 2 b = x.val at hb
  change (cechDeRhamComplex s C).mkH 10
    ((cechDeRhamBicomplex s C).totSingle (by decide : 7 + 3 = 10) x.val) _ = 0
  apply ((cechDeRhamComplex s C).mkH_eq_zero_iff _ _ _).mpr
  apply ((cechDeRhamComplex s C).mem_boundaries_succ_iff 9 _).mpr
  refine ⟨(cechDeRhamBicomplex s C).totSingle (by decide : 7 + 2 = 9) (-b), ?_⟩
  exact ((cechDeRhamBicomplex s C).totD_totSingle_of_dH_eq_zero (by decide : 7 + 2 = 9) (-b)
    (topCech73_dH_zero s C hZero 2 (-b))).trans
    (congrArg ((cechDeRhamBicomplex s C).totSingle (by decide : 7 + 3 = 10))
      (by
        change (-1 : ℤ) ^ 7 • cechDiff s C.open_ 7 2 (-b) = x.val
        rw [map_neg, smul_neg, show (-1 : ℤ) ^ 7 = -1 from rfl, neg_one_zsmul, neg_neg]
        exact hb))

private def topCechToDeRham73 : H_cech s C 7 3 →ₗ[K] (cechDeRhamComplex s C).H 10 :=
  ((cechFormComplex s C 7).boundariesInCycles 3).liftQ
    (topCycleClass73 s C hZero) (topCycleClass73_boundary s C hZero)

end TopCech73

section PrincipalFractionIso

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) {c : ℕ} (t : Fin (c + 2) → Sec s W) (p : ℕ)

private theorem topProjection_exact (x : algCechDeRhamObj K t p (c + 2)) :
    topRowProjection t p x = 0 ↔ ∃ y, algCechDeRhamDV t p (c + 1) y = x := by
  constructor
  · intro hx
    have hz := congrArg (coherentFractionEquiv t p) hx
    change coherentFractionEquiv t p ((coherentFractionEquiv t p).symm
      ((localDeRhamSub K (Sec s W) t p).mkQ (algCechDeRhamTopEval t p x))) =
        coherentFractionEquiv t p 0 at hz
    rw [LinearEquiv.apply_symm_apply, map_zero] at hz
    exact (algCechDeRhamTopEval_mem_localDeRhamSub_iff t p x).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hz)
  · rintro ⟨y, rfl⟩
    exact topRowProjection_dV t p y

private def orderedColumnToFraction :
    (orderedCechColumn s t p).H (c + 1) →ₗ[K] GenFrac (deRhamSec s W p) t :=
  let C := orderedCechColumn s t p
  (C.boundariesInCycles (c + 1)).liftQ
    ((topRowProjection t p).comp (C.cycles (c + 1)).subtype)
    (by
      intro x hx
      obtain ⟨y, hy⟩ := (C.mem_boundaries_succ_iff (c : ℤ) x.val).mp hx
      exact (topProjection_exact s t p x.val).mpr ⟨y, hy⟩)

private theorem topProjection_surjective :
    Function.Surjective (topRowProjection (K := K) t p) := by
  intro x
  obtain ⟨ω, hω⟩ := (localDeRhamSub K (Sec s W) t p).mkQ_surjective
    (coherentFractionEquiv t p x)
  let z : algCechDeRhamObj K t p (c + 2) := fun α ↦
    deRhamMap (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset α by
      rw [ordEmb_fin_self_eq_refl α, ordFinset_refl])) p ω
  have hz : algCechDeRhamTopEval t p z = ω := by
    change (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p ∘ₗ
      deRhamMap (locSubMapK (K := K) t _) p) ω = ω
    rw [← deRhamMap_comp]
    have h : (locSubMapK (K := K) t (Finset.subset_univ _)).comp
        (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset (ordRefl (c + 2)) by
          rw [ordFinset_refl])) = AlgHom.id K (LocFull (Sec s W) t) := by
      apply AlgHom.ext
      intro a
      change locSubMap t (Finset.subset_univ (ordFinset (ordRefl (c + 2))))
        (locSubMap t (show Finset.univ ⊆ ordFinset (ordRefl (c + 2)) by
          rw [ordFinset_refl]) a) = a
      rw [← AlgHom.comp_apply, locSubMap_comp, locSubMap_id]
      rfl
    rw [h, deRhamMap_id, LinearMap.id_apply]
  refine ⟨z, (coherentFractionEquiv t p).injective ?_⟩
  change coherentFractionEquiv t p ((coherentFractionEquiv t p).symm
    ((localDeRhamSub K (Sec s W) t p).mkQ (algCechDeRhamTopEval t p z))) = _
  rw [LinearEquiv.apply_symm_apply, hz, hω]

private theorem orderedColumnToFraction_bijective :
    Function.Bijective (orderedColumnToFraction s t p) := by
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro z hz
    change z = 0
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      apply (KComplex.mkH_eq_zero_iff _ _ _ _).mpr
      exact (KComplex.mem_boundaries_succ_iff _ (c : ℤ) _).mpr
        ((topProjection_exact s t p x.val).mp hz)
  · intro z
    obtain ⟨x, hx⟩ := topProjection_surjective s t p z
    have hc : algCechDeRhamDV t p (c + 2) x = 0 := by
      funext α
      exact (isEmpty_ordEmb_of_lt (by omega : c + 2 < c + 2 + 1)).elim α
    exact ⟨(orderedCechColumn s t p).mkH (c + 1) x hc, hx⟩

private theorem principalCechToFraction_eq :
    principalCechToFraction s hW t p =
      (orderedColumnToFraction s t p).comp ((principalCechToOrdered s hW t p).mapH (c + 1)) := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

def principalFractionEquiv [CharZero K] [X.IsSeparated] :
    (cechCohomComplex s (basicOpenFam s t) p).H (c + 1) ≃ₗ[K]
      GenFrac (deRhamSec s W p) t :=
  LinearEquiv.ofBijective (principalCechToFraction s hW t p)
    (by
      rw [principalCechToFraction_eq]
      exact (orderedColumnToFraction_bijective s t p).comp
        (principalCechToOrdered_isQuasiIso s hW t p (c + 1)))

end PrincipalFractionIso

section CoordinateEquiv

variable {K A B C : Type} [Field K] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra K A] [Algebra K B] [Algebra K C]

private def localLocMap {r : ℕ} (φ : A →ₐ[K] B) (t : Fin r → A)
    (J : Finset (Fin r)) : LocSub A t J →ₐ[K] LocSub B (φ ∘ t) J :=
  IsLocalization.Away.liftAlgHom (prodSub t J)
    (f := (IsScalarTower.toAlgHom K B (LocSub B (φ ∘ t) J)).comp φ)
    (by
      change IsUnit (algebraMap B (LocSub B (φ ∘ t) J) (φ (prodSub t J)))
      have h : φ (prodSub t J) = prodSub (φ ∘ t) J := by
        simp only [prodSub_eq, map_prod, Function.comp_apply]
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit _)

private theorem localLocMap_algebraMap {r : ℕ} (φ : A →ₐ[K] B) (t : Fin r → A)
    (J : Finset (Fin r)) (a : A) :
    localLocMap φ t J (algebraMap A (LocSub A t J) a) =
      algebraMap B (LocSub B (φ ∘ t) J) (φ a) := by
  simp only [localLocMap, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.comp_apply]
  rfl

private theorem genFracMap_comp_apply {r : ℕ} (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C)
    (t : Fin r → A) (p : ℕ) (x : GenFrac (deRhamModule K A p) t) :
    genFracMap ψ (φ ∘ t) p (genFracMap φ t p x) = genFracMap (ψ.comp φ) t p x := by
  apply (coherentFractionEquiv (ψ ∘ φ ∘ t) p).injective
  dsimp only [genFracMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  generalize coherentFractionEquiv t p x = y
  induction y using Submodule.Quotient.induction_on with
  | H ω =>
    change (localDeRhamSub K C (ψ ∘ φ ∘ t) p).mkQ
        (deRhamMap (localLocMap ψ (φ ∘ t) Finset.univ) p
          (deRhamMap (localLocMap φ t Finset.univ) p ω)) =
      (localDeRhamSub K C ((ψ.comp φ) ∘ t) p).mkQ
        (deRhamMap (localLocMap (ψ.comp φ) t Finset.univ) p ω)
    rw [← deRhamMap_comp_apply]
    have hmap : (localLocMap ψ (φ ∘ t) Finset.univ).comp (localLocMap φ t Finset.univ) =
        localLocMap (ψ.comp φ) t Finset.univ := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t Finset.univ))
      ext a
      change localLocMap ψ (φ ∘ t) Finset.univ (localLocMap φ t Finset.univ (algebraMap A _ a)) =
        localLocMap (ψ.comp φ) t Finset.univ (algebraMap A _ a)
      rw [localLocMap_algebraMap, localLocMap_algebraMap, localLocMap_algebraMap]
      rfl
    rw [hmap]
    rfl

private theorem genFracMap_id_apply {r : ℕ} (t : Fin r → A) (p : ℕ)
    (x : GenFrac (deRhamModule K A p) t) :
    genFracMap (AlgHom.id K A) t p x = x := by
  apply (coherentFractionEquiv t p).injective
  dsimp only [genFracMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [LinearEquiv.apply_symm_apply]
  generalize coherentFractionEquiv t p x = y
  induction y using Submodule.Quotient.induction_on with
  | H ω =>
    change (localDeRhamSub K A t p).mkQ
        (deRhamMap (localLocMap (AlgHom.id K A) t Finset.univ) p ω) =
      (localDeRhamSub K A t p).mkQ ω
    have hmap : localLocMap (AlgHom.id K A) t Finset.univ = AlgHom.id K (LocFull A t) := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t Finset.univ))
      ext a
      exact localLocMap_algebraMap (AlgHom.id K A) t Finset.univ a
    have hde : deRhamMap (localLocMap (AlgHom.id K A) t Finset.univ) p ω = ω :=
      (congrArg (fun f : LocFull A t →ₐ[K] LocFull A t ↦ deRhamMap f p ω) hmap).trans
        (by rw [deRhamMap_id]; rfl)
    exact congrArg (localDeRhamSub K A t p).mkQ hde

private theorem genFracMap_eqRec {r : ℕ} (φ : A →ₐ[K] B) {t₁ t₂ : Fin r → A}
    (h : t₁ = t₂) (p : ℕ) (x : GenFrac (deRhamModule K A p) t₁) :
    genFracMap φ t₂ p (h ▸ x) = (congrArg (φ ∘ ·) h) ▸ genFracMap φ t₁ p x := by
  subst h
  rfl

private theorem reindex_map_apply {r : ℕ} (φ : B →ₐ[K] A) (u : Fin r → B) (f : Fin r → A)
    (h : φ ∘ u = f) (p : ℕ) (y : GenFrac (deRhamModule K B p) u) :
    (h ▸ genFracMap φ u p) y = h ▸ genFracMap φ u p y := by
  subst f
  rfl

private theorem genFracMap_equiv_leftInv {r : ℕ} (e : A ≃ₐ[K] B) (f : Fin r → A) (p : ℕ)
    (h : e.symm.toAlgHom ∘ (e.toAlgHom ∘ f) = f)
    (y : GenFrac (deRhamModule K B p) (e.toAlgHom ∘ f)) :
    genFracMap e.toAlgHom f p ((h ▸ genFracMap e.symm.toAlgHom (e.toAlgHom ∘ f) p) y) = y := by
  rw [reindex_map_apply, genFracMap_eqRec, genFracMap_comp_apply]
  have hid : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K B := by
    ext b
    exact e.apply_symm_apply b
  have hcomp : ∀ (ψ : B →ₐ[K] B) (hψ : ψ = AlgHom.id K B)
      (heq : ψ ∘ (e.toAlgHom ∘ f) = e.toAlgHom ∘ f),
      heq ▸ genFracMap ψ (e.toAlgHom ∘ f) p y = y := by
    intro ψ hψ heq
    subst hψ
    exact genFracMap_id_apply (e.toAlgHom ∘ f) p y
  exact hcomp (e.toAlgHom.comp e.symm.toAlgHom) hid _

end CoordinateEquiv

private abbrev overlapStructure := monicOverlapOpen.ι ≫ sAmbientP5L
private abbrev overlapCoords := QcrGysinBTOverlapChartInst.overlapCoordinates
private abbrev overlapMonics :=
  mappedOverlapMonics overlapStructure QcrGysinBTMVImageClose.overlapRingHom
private abbrev monicBasicOpen := basicOpenSup overlapStructure overlapMonics
private abbrev monicBasicCover := basicOpenCover overlapStructure
  QcrGysinBTMVImageClose.monicOverlap_top_isAffine overlapMonics

private theorem monicBasic_topZero (O : monicBasicOpen.toScheme.Opens) (hO : IsAffineOpen O) :
    Subsingleton (deRhamSec (monicBasicOpen.ι ≫ overlapStructure) O 8) :=
  QcrGysinBTDivisorNorm.openPullback_topZero monicBasicOpen.ι rfl 8
    (ambientChart_topZero monicOverlapOpen) O hO

private def monicPullColumn :
    KChainMap (cechCohomComplex overlapStructure (basicOpenFam overlapStructure overlapMonics) 7)
      (cechFormComplex (monicBasicOpen.ι ≫ overlapStructure) monicBasicCover 7) where
  f n := match n with
    | Int.ofNat q => familyCechPullback rfl (basicOpenFam overlapStructure overlapMonics)
        monicBasicCover.open_ id (fun _ ↦ le_rfl) 7 q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext (familyCechPullback_diff rfl
        (basicOpenFam overlapStructure overlapMonics) monicBasicCover.open_
        id (fun _ ↦ le_rfl) 7 q)
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

private def monicClosedCech
    (b : (cechCohomComplex overlapStructure (basicOpenFam overlapStructure overlapMonics) 7).cycles 3) :
    ClosedCech (monicBasicOpen.ι ≫ overlapStructure) monicBasicCover 7 3 where
  val := familyCechPullback rfl (basicOpenFam overlapStructure overlapMonics)
    monicBasicCover.open_ id (fun _ ↦ le_rfl) 7 3 b.val
  cech_closed := (familyCechPullback_diff rfl (basicOpenFam overlapStructure overlapMonics)
    monicBasicCover.open_ id (fun _ ↦ le_rfl) 7 3 b.val).trans
      ((congrArg (familyCechPullback rfl (basicOpenFam overlapStructure overlapMonics)
        monicBasicCover.open_ id (fun _ ↦ le_rfl) 7 4) b.property).trans (map_zero _))
  deRham_closed := funext fun α ↦ (monicBasic_topZero _ (monicBasicCover.inter_isAffine α)).elim _ _

private theorem topCechToDeRham73_monicPull
    (b : (cechCohomComplex overlapStructure (basicOpenFam overlapStructure overlapMonics) 7).cycles 3) :
    topCechToDeRham73 (monicBasicOpen.ι ≫ overlapStructure) monicBasicCover monicBasic_topZero
        (monicPullColumn.mapH 3
          ((cechCohomComplex overlapStructure (basicOpenFam overlapStructure overlapMonics) 7).mkH
            3 b.val b.property)) =
      (monicClosedCech b).toTotalClass := by
  have hm : monicPullColumn.mapH 3
      ((cechCohomComplex overlapStructure (basicOpenFam overlapStructure overlapMonics) 7).mkH
        3 b.val b.property) =
      (cechFormComplex (monicBasicOpen.ι ≫ overlapStructure) monicBasicCover 7).mkH
        3 (monicClosedCech b).val (monicClosedCech b).cech_closed :=
    KChainMap.mapH_mkH monicPullColumn 3 b.val b.property
  exact congrArg (topCechToDeRham73 (monicBasicOpen.ι ≫ overlapStructure)
    monicBasicCover monicBasic_topZero) hm

private def fractionCoordinatesInv :
    OverlapFractions →ₗ[GenericField] GenFrac (deRhamSec overlapStructure ⊤ 7) overlapMonics :=
  genFracMap QcrGysinBTMVImageClose.overlapRingHom (mPoly m_R) 7

private def overlapPrincipalEquiv :=
  principalFractionEquiv overlapStructure QcrGysinBTMVImageClose.monicOverlap_top_isAffine
    overlapMonics 7

private theorem fractionCoordinates_leftInv
    (y : GenFrac (deRhamSec overlapStructure ⊤ 7) overlapMonics) :
    fractionCoordinatesInv (QcrGysinBTCoherentEnlargeFinal.fractionCoordinates y) = y :=
  genFracMap_equiv_leftInv overlapCoords (mPoly m_R) 7
    (funext fun i ↦ overlapCoords.symm_apply_apply (mPoly m_R i)) y

/-- Explicit principal Čech realization followed by the positive support boundary. -/
def coherentFractionToSupport : OverlapFractions →ₗ[GenericField] MonicOverlapSupport :=
  QcrGysinBTMVImageClose.overlapSupportPresentationEquiv.toLinearMap.comp
    ((positiveConnecting rfl ⟨singleOpenCover QcrGysinBTMVImageClose.monicOverlap_top_isAffine⟩
      ⟨monicBasicCover⟩ 10).comp
      ((H_dR_equiv (monicBasicOpen.ι ≫ overlapStructure) ⟨monicBasicCover⟩ monicBasicCover 10).toLinearMap.comp
        ((topCechToDeRham73 (monicBasicOpen.ι ≫ overlapStructure) monicBasicCover monicBasic_topZero).comp
          ((monicPullColumn.mapH 3).comp
            (overlapPrincipalEquiv.symm.toLinearMap.comp fractionCoordinatesInv)))))

private theorem coherentFractionToSupport_apply (x : OverlapFractions) :
    coherentFractionToSupport x =
      QcrGysinBTMVImageClose.overlapSupportPresentationEquiv
        (positiveConnecting rfl ⟨singleOpenCover QcrGysinBTMVImageClose.monicOverlap_top_isAffine⟩
          ⟨monicBasicCover⟩ 10
          (H_dR_equiv (monicBasicOpen.ι ≫ overlapStructure) ⟨monicBasicCover⟩ monicBasicCover 10
            (topCechToDeRham73 (monicBasicOpen.ι ≫ overlapStructure) monicBasicCover
              monicBasic_topZero
              (monicPullColumn.mapH 3 (overlapPrincipalEquiv.symm (fractionCoordinatesInv x)))))) :=
  rfl

private theorem overlapPrincipalEquiv_apply
    (z : (cechCohomComplex overlapStructure (basicOpenFam overlapStructure overlapMonics) 7).H 3) :
    overlapPrincipalEquiv z =
      principalCechToFraction overlapStructure
        QcrGysinBTMVImageClose.monicOverlap_top_isAffine overlapMonics 7 z := rfl

private theorem fractionCoordinatesInv_genFrac (ω : deRhamModule GenericField S 7) :
    fractionCoordinatesInv (genFrac ω (mPoly m_R)) =
      genFrac (deRhamMap QcrGysinBTMVImageClose.overlapRingHom 7 ω) overlapMonics :=
  genFracMap_genFrac QcrGysinBTMVImageClose.overlapRingHom (mPoly m_R) 7 ω

attribute [local irreducible] coherentFractionToSupport positiveConnecting topCechToDeRham73
attribute [local irreducible] monicPullColumn overlapPrincipalEquiv fractionCoordinatesInv
attribute [local irreducible] QcrGysinBTCoherentEnlargeFinal.fractionCoordinates principalCechToFraction

private theorem coherentFractionToSupport_apply_cycle
    (b : (cechCohomComplex overlapStructure (basicOpenFam overlapStructure overlapMonics) 7).cycles 3) :
    coherentFractionToSupport
        (QcrGysinBTCoherentEnlargeFinal.fractionCoordinates
          (principalCechToFraction overlapStructure
            QcrGysinBTMVImageClose.monicOverlap_top_isAffine overlapMonics 7
            ((cechCohomComplex overlapStructure (basicOpenFam overlapStructure overlapMonics) 7).mkH
              3 b.val b.property))) =
      QcrGysinBTMVImageClose.overlapSupportPresentationEquiv
        (positiveConnecting rfl ⟨(divisorMVData 3).covM⟩ ⟨monicBasicCover⟩ 10
          (H_dR_equiv (monicBasicOpen.ι ≫ overlapStructure) ⟨monicBasicCover⟩ monicBasicCover 10
            (monicClosedCech b).toTotalClass)) := by
  have h1 : overlapPrincipalEquiv.symm
      (fractionCoordinatesInv (QcrGysinBTCoherentEnlargeFinal.fractionCoordinates
        (principalCechToFraction overlapStructure
          QcrGysinBTMVImageClose.monicOverlap_top_isAffine overlapMonics 7
          ((cechCohomComplex overlapStructure (basicOpenFam overlapStructure overlapMonics) 7).mkH
            3 b.val b.property)))) =
      (cechCohomComplex overlapStructure (basicOpenFam overlapStructure overlapMonics) 7).mkH
        3 b.val b.property :=
    (congrArg overlapPrincipalEquiv.symm (fractionCoordinates_leftInv _)).trans
      ((congrArg overlapPrincipalEquiv.symm (overlapPrincipalEquiv_apply _).symm).trans
        (overlapPrincipalEquiv.symm_apply_apply _))
  refine (coherentFractionToSupport_apply _).trans ?_
  apply congrArg QcrGysinBTMVImageClose.overlapSupportPresentationEquiv
  apply congrArg (positiveConnecting rfl ⟨(divisorMVData 3).covM⟩ ⟨monicBasicCover⟩ 10)
  apply congrArg (H_dR_equiv (monicBasicOpen.ι ≫ overlapStructure)
    ⟨monicBasicCover⟩ monicBasicCover 10)
  exact (congrArg (fun u ↦ topCechToDeRham73 (monicBasicOpen.ι ≫ overlapStructure)
    monicBasicCover monicBasic_topZero (monicPullColumn.mapH 3 u)) h1).trans
      (topCechToDeRham73_monicPull b)

/-- The explicit and sealed realizations agree on every first-power fraction. -/
theorem coherentFractionToSupport_genFrac (ω : deRhamModule GenericField S 7) :
    coherentFractionToSupport (genFrac ω (mPoly m_R)) =
      overlapFractionToSupport (genFrac ω (mPoly m_R)) := by
  refine Eq.trans ?_ (overlapFractionToSupport_genFrac ω).symm
  let ω' := deRhamMap QcrGysinBTMVImageClose.overlapRingHom 7 ω
  let b : (cechCohomComplex overlapStructure
      (basicOpenFam overlapStructure overlapMonics) 7).cycles 3 :=
    ⟨firstPowerCechCochain overlapStructure overlapMonics ω',
      firstPowerCechCochain_closed overlapStructure overlapMonics ω'⟩
  have hfrac : fractionCoordinatesInv (genFrac ω (mPoly m_R)) = genFrac ω' overlapMonics :=
    fractionCoordinatesInv_genFrac ω
  have hfirst : overlapPrincipalEquiv.symm (genFrac ω' overlapMonics) =
      (cechCohomComplex overlapStructure (basicOpenFam overlapStructure overlapMonics) 7).mkH
        3 b.val b.property := by
    apply overlapPrincipalEquiv.injective
    exact (overlapPrincipalEquiv.apply_symm_apply _).trans
      ((principalFirstFraction_top overlapStructure
        QcrGysinBTMVImageClose.monicOverlap_top_isAffine overlapMonics 7 ω').symm.trans
        (overlapPrincipalEquiv_apply _).symm)
  have h1 : overlapPrincipalEquiv.symm (fractionCoordinatesInv (genFrac ω (mPoly m_R))) =
      (cechCohomComplex overlapStructure (basicOpenFam overlapStructure overlapMonics) 7).mkH
        3 b.val b.property :=
    (congrArg overlapPrincipalEquiv.symm hfrac).trans hfirst
  have h2 : topCechToDeRham73 (monicBasicOpen.ι ≫ overlapStructure) monicBasicCover
      monicBasic_topZero (monicPullColumn.mapH 3
        (overlapPrincipalEquiv.symm (fractionCoordinatesInv (genFrac ω (mPoly m_R))))) =
      (firstPowerClosedCech overlapStructure (ambientChart_topZero monicOverlapOpen)
        QcrGysinBTMVImageClose.monicOverlap_top_isAffine overlapMonics ω').toTotalClass :=
    (congrArg (fun u ↦ topCechToDeRham73 (monicBasicOpen.ι ≫ overlapStructure)
      monicBasicCover monicBasic_topZero (monicPullColumn.mapH 3 u)) h1).trans
        (topCechToDeRham73_monicPull b)
  refine (coherentFractionToSupport_apply _).trans ?_
  apply congrArg QcrGysinBTMVImageClose.overlapSupportPresentationEquiv
  unfold firstPowerSupportClass
  apply congrArg (positiveConnecting rfl
    ⟨singleOpenCover QcrGysinBTMVImageClose.monicOverlap_top_isAffine⟩ ⟨monicBasicCover⟩ 10)
  rw [firstPowerDeRhamClass_eq]
  exact congrArg (H_dR_equiv (monicBasicOpen.ι ≫ overlapStructure)
    ⟨monicBasicCover⟩ monicBasicCover 10) h2

/-- Coherent equality with the regular overlap fraction suffices for comparison. -/
theorem coherentFractionToSupport_eq_of_eq_overlapTopFraction
    (f : OverlapFractions) (θ : OverlapSource) (hf : f = overlapTopFraction θ) :
    coherentFractionToSupport f = overlapFractionToSupport f := by
  have h := hf.trans (overlapTopFraction_eq_genFrac θ)
  exact (congrArg coherentFractionToSupport h).trans
    ((coherentFractionToSupport_genFrac _).trans
      (congrArg overlapFractionToSupport h.symm))

section SignedDivisor

open QcrGysinBTSealed QcrGysinBTDivisorNorm QcrGysinBTDivisorNormClose

variable {K : Type} [Field K] [CharZero K]
variable {M₁ U₁ Z₁ M₂ U₂ Z₂ : Scheme}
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

/-- A negative regular differential gives exactly the negative positive support class. -/
theorem signed_divisor_of_logarithmic_lift
    (F : SmoothDivisorHom D₁ D₂ hfM hfU hfZ) (l : D₂.logComplex.obj 9)
    (a : (cechDeRhamComplex sM₂ D₂.covM).cycles 10)
    (ha : D₂.logComplex.d 9 l = -D₂.incl1.f 10 a.val)
    (C : FinAffineCover Z₂) (r : Fin D₂.covZ.m → Fin C.m)
    (hr : ∀ k, D₂.covZ.open_ k ≤ C.open_ (r k))
    (z : (cechDeRhamComplex sZ₂ C).cycles 8)
    (hz : D₂.resObj 8 l = (refinementMap sZ₂ C D₂.covZ r hr).f 8 z.val)
    (hM₁ : Nonempty (FinAffineCover M₁)) (hM₂ : Nonempty (FinAffineCover M₂))
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂)) :
    supportedDivisorGysinNine F hM₁ hM₂ hZ₁ hZ₂
        (positiveCycleClass hfZ hZ₁ hZ₂ C 8 z) =
      -positiveCycleClass hfM hM₁ hM₂ D₂.covM 10 a := by
  have h := supportedDivisorGysinNine_of_principalLift F l (-a)
    (by simpa only [Submodule.coe_neg, neg_neg] using ha)
    C r hr z hz hM₁ hM₂ hZ₁ hZ₂
  refine h.trans ?_
  change positiveConnecting hfM hM₁ hM₂ 10
      (H_dR_equiv sM₂ hM₂ D₂.covM 10
        (-((cechDeRhamComplex sM₂ D₂.covM).mkH 10 a.val a.property))) = _
  rw [map_neg, map_neg]
  rfl

end SignedDivisor

end QcrGysinBTCoherentDivisorRepClose

end CoherentDivisorRepClose

section CoherentDivisorRepEnd

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrSymbols QcrHypersurfaceResidue QcrGysinClass QcrGysinBT
open QcrGysinBTGlobalBridge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTMonicFractions
open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTMonicCover
open QcrGysinBTOverlapDivisorBridge QcrGysinBTDivisorRoof
open QcrGysinBTCoherentEnlarge hiding
  normalOffColumnPullback normalOffCover normalOffCover_le normalOffMap normalOffStructure
  vertexOffIso vertexOffIso_fac
open QcrGysinBTCoherentEnlargeClose
open QcrGysinBTCoherentEnlargeFinal hiding
  imageColumnPullback normalBoundaryFamily normalBoundaryFamily_affine normalFamily_union
open QcrGysinBTCoherentDivisorRep
open QcrGysinBTCoherentDivisorRepClose QcrGysinBTDivisorNorm
open QcrGysinBTDivisorNormClose QcrGysinBTMVSource QcrGysinBTMVSourceGlue
open QcrGysinBTRegularNumerator QcrGysinBTMVImage QcrGysinBTFinal

attribute [local irreducible] Sec Sec.commRing Sec.algebra sAmbientP5L ambientToProjective
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] supportedDivisorGysinNine supportEnlargeAlong

namespace QcrGysinBTCoherentDivisorRepEnd

private abbrev D := divisorMVComplementData 3
private abbrev sM := (divisorMVOpen 3 ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L
private abbrev sZ :=
  (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).ι ≫ sAmbientXL

private def ambientCycle (a : (cechFormComplex sM D.covM 7).cycles 3) :
    (cechDeRhamComplex sM D.covM).cycles 10 :=
  ⟨(cechDeRhamBicomplex sM D.covM).totSingle (by decide : 7 + 3 = 10) a.val,
    (cechDeRhamBicomplex sM D.covM).totSingle_closed rfl a.val
      (funext fun α ↦ (ambientChart_topZero
        (divisorMVOpen 3 ⊓ projectiveCurveComplement) _ (D.covM.inter_isAffine α)).elim _ _)
      a.property⟩

private theorem divisor_topZero (α : Fin 3 → Fin D.covZ.m) :
    Subsingleton (deRhamSec sZ (D.covZ.inter α) 7) := by
  have hB : Subsingleton (deRhamSec
      (((divisorMVOpen 3 ⊓ projectiveCurveComplement).ι ⁻¹ᵁ
        projectiveHypersurfaceComplement).ι ≫ sM) (D.covU.inter α) 8) :=
    openPullback_topZero _ rfl 8
      (ambientChart_topZero (divisorMVOpen 3 ⊓ projectiveCurveComplement))
      _ (D.covU.inter_isAffine α)
  have hL : Subsingleton (logForms (K := GenericField) (D.mapU α) (D.t α) 8) :=
    ⟨fun x y ↦ Subtype.ext (hB.elim x.val y.val)⟩
  exact @Function.Surjective.subsingleton _ _ _ hL
    (localRes_surjective (D.hLoc α) (D.hQuot α) (D.hSmooth α) 7)

private def divisorCycle (z : (cechFormComplex sZ D.covZ 6).cycles 2) :
    (cechDeRhamComplex sZ D.covZ).cycles 8 :=
  ⟨(cechDeRhamBicomplex sZ D.covZ).totSingle (by decide : 6 + 2 = 8) z.val,
    (cechDeRhamBicomplex sZ D.covZ).totSingle_closed rfl z.val
      (funext fun α ↦ (divisor_topZero α).elim _ _) z.property⟩

private theorem divisorCycle_val (z : (cechFormComplex sZ D.covZ 6).cycles 2) :
    (divisorCycle z).val =
      (cechDeRhamBicomplex sZ D.covZ).totSingle (by decide : 6 + 2 = 8) z.val := rfl

attribute [local irreducible] openDivisorData
attribute [local irreducible] SmoothDivisorData.logBicomplex SmoothDivisorData.incl1
attribute [local irreducible] SmoothDivisorData.resObj regularLogColumn

private theorem signed_on_divisor_cover
    (z : (cechFormComplex sZ D.covZ 6).cycles 2)
    (l : D.logBicomplex.obj 7 2)
    (a : (cechFormComplex sM D.covM 7).cycles 3)
    (hl : QcrGysinBTSealed.logCechResidue D 6 2 l = z.val)
    (ha : (regularLogColumn D 7).f 3 a.val = D.logBicomplex.dV 7 2 l) :
    supportedDivisorGysinNine (divisorMVHom 3)
        ⟨(divisorMVData 3).covM⟩ ⟨D.covM⟩ ⟨(divisorMVData 3).covZ⟩ ⟨D.covZ⟩
        (positiveCycleClass (openHypersurface_structure inf_le_left)
          ⟨(divisorMVData 3).covZ⟩ ⟨D.covZ⟩ D.covZ 8 (divisorCycle z)) =
      -positiveCycleClass (openAmbient_structure inf_le_left)
        ⟨(divisorMVData 3).covM⟩ ⟨D.covM⟩ D.covM 10 (ambientCycle a) := by
  refine signed_divisor_of_logarithmic_lift (D₁ := divisorMVData 3) (D₂ := D)
    (divisorMVHom 3)
    (D.logBicomplex.totSingle (by decide : 7 + 2 = 9) l) (ambientCycle a)
    (logLift_totalDifferential_neg D
      (openPullback_topZero _ rfl 8
        (ambientChart_topZero (divisorMVOpen 3 ⊓ projectiveCurveComplement)))
      l a.val ha) D.covZ id (fun _ ↦ le_rfl)
    (divisorCycle z) ?_ _ _ _ _
  rw [refinementMap_id]
  dsimp only [KChainMap.id, LinearMap.id_apply]
  conv_rhs => rw [divisorCycle_val]
  conv_lhs => rw [resObj_totSingle_threeNormal]
  exact congrArg ((cechDeRhamBicomplex sZ D.covZ).totSingle (p₀ := 6) (q₀ := 2)
    (by decide : 6 + 2 = 8)) hl

open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinClose
section CoverTotal
attribute [local implicit_reducible] doubleCechBicomplex pureDoubleCech doubleCechObj.addCommGroup doubleCechObj.module
attribute [local implicit_reducible] cechDeRhamBicomplex cechDeRhamComplex cechCohomComplex
variable {K : Type} [Field K] {X Y : Scheme} [X.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {g : X ⟶ Y} (hg : g ≫ sY = sX)
variable (U T : FinAffineCover X)
variable (V : Fin U.m → Y.Opens) (W : Fin T.m → Y.Opens)
variable (hU : ∀ i, U.open_ i ≤ g ⁻¹ᵁ V i) (hT : ∀ i, T.open_ i ≤ g ⁻¹ᵁ W i)

omit [X.IsSeparated] in
include hU hT in
private theorem double_inter_le {a b : ℕ} (α : Fin (a+1) → Fin U.m)
    (β : Fin (b+1) → Fin T.m) :
    U.inter α ⊓ T.inter β ≤ g ⁻¹ᵁ (opensInter V α ⊓ opensInter W β) := by
  intro x hx
  exact ⟨(mem_opensInter _ _ _).mpr (fun i ↦ hU _ ((mem_opensInter _ _ _).mp hx.1 i)),
    (mem_opensInter _ _ _).mpr (fun i ↦ hT _ ((mem_opensInter _ _ _).mp hx.2 i))⟩

private def doubleRealize (p n : ℕ) (x : (pureDoubleCech sY V W p).totObj n) :
    (doubleCechBicomplex sX U T).totObj (p+n) :=
  fun r b hr p' a hp α β ↦
    if he : p' = p then by
      subst p'
      exact deRhamMap (secPullback hg (double_inter_le U T V W hU hT α β)) p
        (x a b ⟨by have := hr.down; have := hp.down; omega⟩ α β)
    else 0
omit [X.IsSeparated] in
private theorem doubleObj_zsmul (r b : ℕ) (x : doubleCechObj sX U T r b)
    (c : ℤ) (p a : ℕ) (h : PLift (p+a=r))
    (α : Fin (a+1) → Fin U.m) (β : Fin (b+1) → Fin T.m) :
    (c • x) p a h α β = c • x p a h α β := rfl

omit [X.IsSeparated] in
private theorem pureObj_zsmul (p a b : ℕ) (x : pureDoubleCechObj sY V W p a b)
    (c : ℤ) (α : Fin (a+1) → Fin U.m) (β : Fin (b+1) → Fin T.m) :
    (c • x) α β = c • x α β := rfl

omit [X.IsSeparated] in
private theorem form_zsmul_add (O : X.Opens) (p : ℕ)
    (a b : deRhamSec sX O p) (c : ℤ) : c • (a+b) = c • a + c • b := by
  exact smul_add c a b

private theorem doubleRealize_diff (p n : ℕ)
    (hZero : ∀ O : X.Opens, IsAffineOpen O → Subsingleton (deRhamSec sX O (p+1)))
    (x : (pureDoubleCech sY V W p).totObj n) :
    (doubleCechBicomplex sX U T).totD (p+n)
        (doubleRealize hg U T V W hU hT p n x) =
      (-1 : ℤ)^p • doubleRealize hg U T V W hU hT p (n+1)
        ((pureDoubleCech sY V W p).totD n x) := by
  funext r b hr p' a hp α β
  have hr' := hr.down
  have hp' := hp.down
  change _ = (-1 : ℤ)^p •
    doubleRealize hg U T V W hU hT p (n+1)
      ((pureDoubleCech sY V W p).totD n x) r b hr p' a hp α β
  by_cases he : p' = p+1
  · subst p'
    exact (hZero _ ((U.inter_isAffine α).inf (T.inter_isAffine β))).elim _ _
  · by_cases he' : p' = p
    · subst p'
      subst r
      cases p <;> cases a <;> cases b <;> try omega
      all_goals first
        | erw [KBicomplex.totD_zero_succ]
        | erw [KBicomplex.totD_succ_zero]
        | erw [KBicomplex.totD_succ_succ]
      all_goals dsimp [doubleCechBicomplex, doubleCechDH, doubleCechDV, doubleRealize]
      all_goals try first
        | erw [KBicomplex.totD_zero_succ]
        | erw [KBicomplex.totD_succ_zero]
      all_goals dsimp [pureDoubleCech, pureDoubleCechDH, pureDoubleCechDV]
      all_goals simp only [doubleObj_zsmul, pureObj_zsmul, ↓reduceDIte, one_smul, map_add, map_sum, map_zsmul]
      all_goals try simp only [Nat.ne_add_one, map_zero, zero_add, ↓reduceDIte]
      all_goals try simp only [pow_add, mul_smul]
      all_goals try simp only [ite_true]
      all_goals try simp only [form_zsmul_add]
      iterate 10 all_goals first
        | exact deRhamSecRes_secPullback hg _ _ _ _ _ _
        | apply Finset.sum_congr rfl; intro i hi
        | congr 1
    · cases r <;> cases b <;> cases p' <;> cases a <;> try omega
      all_goals simp only [Nat.add_zero, KBicomplex.totD_zero_succ, KBicomplex.totD_succ_zero,
        KBicomplex.totD_succ_succ]
      all_goals dsimp [doubleCechBicomplex, doubleCechDH, doubleCechDV]
      all_goals simp_all [doubleRealize, doubleObj_zsmul]
omit [X.IsSeparated] in
private theorem doubleTotal_sub (n : ℕ) (x y : (doubleCechBicomplex sX U T).totObj n)
    (r b : ℕ) (hr : PLift (r+b=n)) (p a : ℕ) (hp : PLift (p+a=r))
    (α : Fin (a+1) → Fin U.m) (β : Fin (b+1) → Fin T.m) :
    (x-y) r b hr p a hp α β = x r b hr p a hp α β - y r b hr p a hp α β := rfl

omit [X.IsSeparated] in
private theorem pureTotal_sub (p n : ℕ) (x y : (pureDoubleCech sY V W p).totObj n)
    (a b : ℕ) (h : PLift (a+b=n))
    (α : Fin (a+1) → Fin U.m) (β : Fin (b+1) → Fin T.m) :
    (x-y) a b h α β = x a b h α β - y a b h α β := rfl

omit [X.IsSeparated] in
private theorem doubleTotal_zsmul (n : ℕ) (x : (doubleCechBicomplex sX U T).totObj n)
    (c : ℤ) (r b : ℕ) (hr : PLift (r+b=n)) (p a : ℕ) (hp : PLift (p+a=r))
    (α : Fin (a+1) → Fin U.m) (β : Fin (b+1) → Fin T.m) :
    (c • x) r b hr p a hp α β = c • x r b hr p a hp α β := rfl

omit [X.IsSeparated] in
private theorem pureTotal_zsmul (p n : ℕ) (x : (pureDoubleCech sY V W p).totObj n)
    (c : ℤ) (a b : ℕ) (h : PLift (a+b=n))
    (α : Fin (a+1) → Fin U.m) (β : Fin (b+1) → Fin T.m) :
    (c • x) a b h α β = c • x a b h α β := rfl

omit [X.IsSeparated] in
private theorem doubleRealize_sub (p n : ℕ)
    (x y : (pureDoubleCech sY V W p).totObj n) :
    doubleRealize hg U T V W hU hT p n (x-y) =
      doubleRealize hg U T V W hU hT p n x -
        doubleRealize hg U T V W hU hT p n y := by
  funext r b hr p' a hp α β
  rw [doubleTotal_sub]
  by_cases he : p'=p
  · subst p'
    simp only [doubleRealize, ↓reduceDIte, pureTotal_sub, map_sub]
  · simp only [doubleRealize, dite_eq_right he, sub_zero]

omit [X.IsSeparated] in
private theorem doubleRealize_zsmul (p n : ℕ)
    (x : (pureDoubleCech sY V W p).totObj n) (c : ℤ) :
    doubleRealize hg U T V W hU hT p n (c • x) =
      c • doubleRealize hg U T V W hU hT p n x := by
  funext r b hr p' a hp α β
  rw [doubleTotal_zsmul]
  by_cases he : p'=p
  · subst p'
    simp only [doubleRealize, ↓reduceDIte, pureTotal_zsmul, map_zsmul]
  · simp only [doubleRealize, dite_eq_right he, smul_zero]

omit [X.IsSeparated] in
private theorem pureCol_self (p q : ℕ) (x : cechObj sY V p q)
    (α : Fin (q+1) → Fin U.m) (β : Fin 1 → Fin T.m) :
    (pureDoubleCechColMap sY V W p).f (Int.ofNat q) x q 0 ⟨Nat.add_zero q⟩ α β =
      deRhamSecRes sY inf_le_left p (x α) := rfl

omit [X.IsSeparated] in
private theorem doubleIncl_self (n : ℕ) (x : (cechDeRhamBicomplex sX U).totObj n)
    (p a : ℕ) (h : PLift (p+a=n))
    (α : Fin (a+1) → Fin U.m) (β : Fin 1 → Fin T.m) :
    (doubleCechIncl sX U T).f (Int.ofNat n) x n 0 ⟨Nat.add_zero n⟩ p a h α β =
      deRhamSecRes sX inf_le_left p (x p a h α) := rfl

omit [X.IsSeparated] in
private theorem doubleRealize_col (p q : ℕ) (x : cechObj sY V p q) :
    doubleRealize hg U T V W hU hT p q
        ((pureDoubleCechColMap sY V W p).f q x) =
      (doubleCechIncl sX U T).f (Int.ofNat (p+q))
        ((cechDeRhamBicomplex sX U).totSingle rfl
          (familyCechPullback hg V U.open_ id hU p q x)) := by
  funext r b hr p' a hp α β
  cases b with
  | zero =>
    have hrq : r = p+q := by have := hr.down; omega
    subst r
    by_cases he : p' = p
    · subst p'
      have haq : a=q := by have := hp.down; omega
      subst a
      simp only [doubleRealize, ↓reduceDIte]
      erw [pureCol_self, doubleIncl_self]
      erw [KBicomplex.totSingle_self]
      change deRhamMap (secPullback hg _) p (deRhamSecRes sY inf_le_left p (x α)) =
        deRhamSecRes sX inf_le_left p (deRhamMap (secPullback hg _) p (x (id ∘ α)))
      exact (deRhamSecRes_secPullback hg _ _ _ _ _ _).symm
    · simp only [doubleRealize, dite_eq_right he]
      change 0 = deRhamSecRes sX inf_le_left p'
        ((cechDeRhamBicomplex sX U).totSingle rfl
          (familyCechPullback hg V U.open_ id hU p q x) p' a hp α)
      erw [KBicomplex.totSingle_ne_p _ _ _ _ he]
      exact (map_zero _).symm
  | succ b =>
    by_cases he : p'=p
    · subst p'
      simp only [doubleRealize, ↓reduceDIte]
      change deRhamMap (secPullback hg _) p 0 = 0
      exact map_zero _
    · simp only [doubleRealize, dite_eq_right he]
      rfl

omit [X.IsSeparated] in
private theorem pureRow_self (p q : ℕ) (x : cechObj sY W p q)
    (α : Fin 1 → Fin U.m) (β : Fin (q+1) → Fin T.m) :
    (pureDoubleCechRowMap sY V W p).f (Int.ofNat q) x 0 q ⟨Nat.zero_add q⟩ α β =
      deRhamSecRes sY inf_le_right p (x β) := by
  change (-1 : ℤ)^(0*q) • deRhamSecRes sY inf_le_right p (x β) = _
  rw [Nat.zero_mul, pow_zero, one_zsmul]

omit [X.IsSeparated] in
private theorem pureRow_ne (p q a b : ℕ) (x : cechObj sY W p q)
    (h : PLift (a+1+b=q))
    (α : Fin (a+1+1) → Fin U.m) (β : Fin (b+1) → Fin T.m) :
    (pureDoubleCechRowMap sY V W p).f (Int.ofNat q) x (a+1) b h α β = 0 := by
  change (-1 : ℤ)^((a+1)*b) • (0 : deRhamSec sY _ p) = 0
  exact smul_zero _
omit [X.IsSeparated] in
private theorem swappedIncl_self (n p q : ℕ) (hn : p+q=n)
    (x : (cechDeRhamBicomplex sX T).totObj n)
    (α : Fin 1 → Fin U.m) (β : Fin (q+1) → Fin T.m) :
    (doubleCechSwap sX T U).f (Int.ofNat n)
        ((doubleCechIncl sX T U).f (Int.ofNat n) x)
        p q ⟨hn⟩ p 0 ⟨Nat.add_zero p⟩ α β =
      deRhamSecRes sX inf_le_right p (x p q ⟨hn⟩ β) := by
  subst n
  change (-1 : ℤ)^(q*0) • deRhamSecRes sX (le_of_eq (inf_comm _ _)) p
    (deRhamSecRes sX inf_le_left p (x p q ⟨rfl⟩ β)) = _
  rw [Nat.mul_zero, pow_zero, one_zsmul, deRhamSecRes_comp_apply]

omit [X.IsSeparated] in
private theorem swappedIncl_ne (n r b p a : ℕ)
    (x : (cechDeRhamBicomplex sX T).totObj n)
    (hr : PLift (r+b=n)) (hp : PLift (p+(a+1)=r))
    (α : Fin (a+1+1) → Fin U.m) (β : Fin (b+1) → Fin T.m) :
    (doubleCechSwap sX T U).f (Int.ofNat n)
        ((doubleCechIncl sX T U).f (Int.ofNat n) x)
        r b hr p (a+1) hp α β = 0 := by
  change (-1 : ℤ)^(b*(a+1)) • deRhamSecRes sX (le_of_eq (inf_comm _ _)) p 0 = 0
  rw [map_zero, smul_zero]

omit [X.IsSeparated] in
private theorem doubleRealize_row (p q : ℕ) (x : cechObj sY W p q) :
    doubleRealize hg U T V W hU hT p q
        ((pureDoubleCechRowMap sY V W p).f (Int.ofNat q) x) =
      (doubleCechSwap sX T U).f (Int.ofNat (p+q))
        ((doubleCechIncl sX T U).f (Int.ofNat (p+q))
          ((cechDeRhamBicomplex sX T).totSingle rfl
            (familyCechPullback hg W T.open_ id hT p q x))) := by
  funext r b hr p' a hp α β
  cases a with
  | zero =>
    have hrp : r=p' := by have := hp.down; omega
    subst r
    by_cases he : p'=p
    · subst p'
      have hbq : b=q := by have := hr.down; omega
      subst b
      simp only [doubleRealize, ↓reduceDIte]
      erw [pureRow_self, swappedIncl_self (hn := rfl), KBicomplex.totSingle_self]
      change deRhamMap (secPullback hg _) p (deRhamSecRes sY inf_le_right p (x β)) =
        deRhamSecRes sX inf_le_right p (deRhamMap (secPullback hg _) p (x (id ∘ β)))
      exact (deRhamSecRes_secPullback hg _ _ _ _ _ _).symm
    · simp only [doubleRealize, dite_eq_right he]
      erw [swappedIncl_self (hn := hr.down)]
      erw [KBicomplex.totSingle_ne_p _ _ _ _ he]
      exact (map_zero _).symm
  | succ a =>
    erw [swappedIncl_ne]
    by_cases he : p'=p
    · subst p'
      simp only [doubleRealize, ↓reduceDIte]
      erw [pureRow_ne]
      exact map_zero _
    · simp only [doubleRealize, dite_eq_right he]
private theorem canonical_double_eq (hX : Nonempty (FinAffineCover X)) (n : ℤ)
    (u : (cechDeRhamComplex sX U).H n) (v : (cechDeRhamComplex sX T).H n)
    (h : (doubleCechIncl sX U T).mapH n u =
      (doubleCechSwap sX T U).mapH n ((doubleCechIncl sX T U).mapH n v)) :
    H_dR_equiv sX hX U n u = H_dR_equiv sX hX T n v := by
  have hh := congrArg ((doubleCechSwap sX U T).mapH n) h
  have hi := LinearMap.congr_fun
    (KChainMap.mapH_comp (doubleCechSwap sX U T) (doubleCechSwap sX T U) n)
    ((doubleCechIncl sX T U).mapH n v)
  rw [doubleCechSwap_comp_self, KChainMap.mapH_id] at hi
  have hswap : (doubleCechSwap sX U T).mapH n ((doubleCechIncl sX U T).mapH n u) =
      (doubleCechIncl sX T U).mapH n v := hh.trans hi.symm
  have he : coverIso sX U T n u = v := by
    apply (doubleCechIncl_isQuasiIso sX T U n).injective
    change ((doubleCechIncl_isQuasiIso sX T U).equiv n)
      (((doubleCechIncl_isQuasiIso sX T U).equiv n).symm
        ((doubleCechSwap sX U T).mapH n ((doubleCechIncl sX U T).mapH n u))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hswap
  have hc := congrArg (fun E : (cechDeRhamComplex sX U).H n ≃ₗ[K] H_dR sX hX n ↦ E u)
    (H_dR_equiv_comp_coverIso sX hX U T n)
  exact hc.symm.trans (congrArg (H_dR_equiv sX hX T n) he)

private def pullClosed (p q : ℕ)
    (hZero : ∀ O : X.Opens, IsAffineOpen O → Subsingleton (deRhamSec sX O (p+1)))
    (x : (cechCohomComplex sY V p).cycles (Int.ofNat q)) : ClosedCech sX U p q where
  val := familyCechPullback hg V U.open_ id hU p q x.val
  cech_closed := (familyCechPullback_diff hg V U.open_ id hU p q x.val).trans
    ((congrArg (familyCechPullback hg V U.open_ id hU p (q+1)) x.property).trans (map_zero _))
  deRham_closed := funext fun α ↦ (hZero _ (U.inter_isAffine α)).elim _ _

private theorem commonBoundary_total (hX : Nonempty (FinAffineCover X)) (p n : ℕ)
    (hZero : ∀ O : X.Opens, IsAffineOpen O → Subsingleton (deRhamSec sX O (p+1)))
    (x : (cechCohomComplex sY V p).cycles (Int.ofNat (n+1)))
    (y : (cechCohomComplex sY W p).cycles (Int.ofNat (n+1)))
    (h : (pureDoubleCechColMap sY V W p).mapH (Int.ofNat (n+1))
        ((cechCohomComplex sY V p).mkH _ x.val x.property) =
      (pureDoubleCechRowMap sY V W p).mapH (Int.ofNat (n+1))
        ((cechCohomComplex sY W p).mkH _ y.val y.property)) :
    H_dR_equiv sX hX U (Int.ofNat (p+(n+1)))
        (pullClosed hg U V hU p (n+1) hZero x).toTotalClass =
      H_dR_equiv sX hX T (Int.ofNat (p+(n+1)))
        (pullClosed hg T W hT p (n+1) hZero y).toTotalClass := by
  erw [KChainMap.mapH_mkH, KChainMap.mapH_mkH] at h
  have hb := ((pureDoubleCech sY V W p).tot.mkH_eq_mkH_iff _ _ _ _ _).mp h
  obtain ⟨b, hb⟩ := ((pureDoubleCech sY V W p).tot.mem_boundaries_succ_iff
    (Int.ofNat n) _).mp hb
  have hs : (-1 : ℤ)^p * (-1)^p = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hd : (doubleCechBicomplex sX U T).totD (p+n)
      ((-1 : ℤ)^p • doubleRealize hg U T V W hU hT p n b) =
      (doubleCechIncl sX U T).f (Int.ofNat (p+(n+1)))
        (pullClosed hg U V hU p (n+1) hZero x).toTotal -
      (doubleCechSwap sX T U).f (Int.ofNat (p+(n+1)))
        ((doubleCechIncl sX T U).f (Int.ofNat (p+(n+1)))
          (pullClosed hg T W hT p (n+1) hZero y).toTotal) := by
    rw [map_zsmul, doubleRealize_diff hg U T V W hU hT p n hZero b,
      smul_smul, hs, one_zsmul]
    change (pureDoubleCech sY V W p).totD n b = _ at hb
    rw [hb]
    erw [doubleRealize_sub, doubleRealize_col, doubleRealize_row]
    rfl
  apply canonical_double_eq U T hX (Int.ofNat (p+(n+1)))
  unfold ClosedCech.toTotalClass
  erw [KChainMap.mapH_mkH, KChainMap.mapH_mkH]
  apply ((doubleCechBicomplex sX U T).tot.mkH_eq_mkH_iff _ _ _ _ _).mpr
  exact ((doubleCechBicomplex sX U T).tot.mem_boundaries_succ_iff (Int.ofNat (p+n)) _).mpr
    ⟨(-1 : ℤ)^p • doubleRealize hg U T V W hU hT p n b, hd⟩

private theorem coefficientCover_total [Y.IsSeparated]
    (hX : Nonempty (FinAffineCover X))
    (hV : ∀ i, IsAffineOpen (V i)) (hW : ∀ i, IsAffineOpen (W i))
    (hcov : ⨆ i, V i = ⨆ i, W i) (p n : ℕ)
    (hZero : ∀ O : X.Opens, IsAffineOpen O → Subsingleton (deRhamSec sX O (p+1)))
    (x : (cechCohomComplex sY V p).cycles (Int.ofNat (n+1)))
    (y : (cechCohomComplex sY W p).cycles (Int.ofNat (n+1)))
    (h : coefficientCoverEquiv sY V W hV hW hcov p (Int.ofNat (n+1))
        ((cechCohomComplex sY V p).mkH _ x.val x.property) =
      (cechCohomComplex sY W p).mkH _ y.val y.property) :
    H_dR_equiv sX hX U (Int.ofNat (p+(n+1)))
        (pullClosed hg U V hU p (n+1) hZero x).toTotalClass =
      H_dR_equiv sX hX T (Int.ofNat (p+(n+1)))
        (pullClosed hg T W hT p (n+1) hZero y).toTotalClass := by
  apply commonBoundary_total hg U T V W hU hT hX p n hZero x y
  exact (coefficientCoverEquiv_common sY V W hV hW hcov p (Int.ofNat (n+1))
    ((cechCohomComplex sY V p).mkH _ x.val x.property)).symm.trans
      (congrArg ((pureDoubleCechRowMap sY V W p).mapH (Int.ofNat (n+1))) h)
end CoverTotal

open QcrGysinBTCurveCoverMV QcrGysinBTCurveMVSign

private abbrev eOff := QcrGysinBTCoherentEnlarge.vertexOffIso
private abbrev eOff_fac := QcrGysinBTCoherentEnlarge.vertexOffIso_fac
private abbrev offCover := QcrGysinBTCoherentEnlarge.normalOffCover
private abbrev offStructure := QcrGysinBTCoherentEnlarge.normalOffStructure
private abbrev offMap := QcrGysinBTCoherentEnlarge.normalOffMap
private abbrev offColumn := QcrGysinBTCoherentEnlarge.normalOffColumnPullback
private abbrev offCover_le := QcrGysinBTCoherentEnlarge.normalOffCover_le
private abbrev boundaryFamily := QcrGysinBTCoherentEnlargeFinal.normalBoundaryFamily
private abbrev boundaryFamily_affine := QcrGysinBTCoherentEnlargeFinal.normalBoundaryFamily_affine
private abbrev sourceFamily_union := QcrGysinBTCoherentEnlargeFinal.normalFamily_union
private abbrev imageColumn := @QcrGysinBTCoherentEnlargeFinal.imageColumnPullback

private def sourceComparisonCover := regularImmersionCoverPullbackIso eOff offCover

private theorem sourceComparisonCover_le (k : Fin sourceComparisonCover.m) :
    sourceComparisonCover.open_ k ≤
      (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).ι ⁻¹ᵁ
        (fixedFamily CW.toAmbient X₀₁ k) := by
  intro x hx
  have h := offCover_le k hx
  change offMap (eOff.hom x) ∈ fixedFamily CW.toAmbient X₀₁ k at h
  rw [← Scheme.Hom.comp_apply, eOff_fac] at h
  exact h

private theorem divisor_all_topZero (O :
    (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).toScheme.Opens)
    (hO : IsAffineOpen O) : Subsingleton (deRhamSec sZ O 7) := by
  have hle : (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)) ≤ X₀₁ := by
    change ambientToProjective ⁻¹ᵁ (monicOverlapOpen ⊓ projectiveCurveComplement) ≤ X₀₁
    rw [overlap_hypersurface_complement]
    exact inf_le_left
  exact openPullback_topZero (ambientXL.homOfLE hle)
    (by change (ambientXL.homOfLE hle ≫ X₀₁.ι) ≫ sAmbientXL = _
        rw [Scheme.homOfLE_ι]) 7 overlap_seven_subsingleton O hO

private theorem topCechToDeRham_mkH {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K)) (C : FinAffineCover X)
    (hZero : ∀ O : X.Opens, IsAffineOpen O → Subsingleton (deRhamSec s O 7))
    (c : ClosedCech s C 6 2) :
    topCechToDeRham s C hZero ((cechFormComplex s C 6).mkH 2 c.val c.cech_closed) =
      c.toTotalClass := rfl

private theorem eOff_structure : eOff.hom ≫ offStructure = sZ := by
  simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sAmbientXL) eOff_fac

private theorem curveOverlapSupportEquiv_positiveConnecting
    (b : H_dR offStructure hOff 8) :
    curveOverlapSupportEquiv (positiveConnecting rfl overlapAmbientCover hOff 8 b) =
      positiveConnecting (openHypersurface_structure inf_le_left)
        ⟨(divisorMVData 3).covZ⟩ ⟨D.covZ⟩ 8
        (H_dR_pullback eOff_structure ⟨D.covZ⟩ hOff 8 b) := by
  unfold curveOverlapSupportEquiv
  exact H_dR_support_iso_connecting _ _ _ _ _ _ _ _ _ _ _ 9 b

private theorem appLE_eq_of_eq {X Y : Scheme} (f g : X ⟶ Y) (h : f=g)
    (A : Y.Opens) (B : X.Opens) (hf : B ≤ f ⁻¹ᵁ A) (hg : B ≤ g ⁻¹ᵁ A) :
    (f.appLE A B hf).hom = (g.appLE A B hg).hom := by
  subst g
  rfl

private theorem source_pullback_comp
    (x : cechObj sAmbientXL (fixedFamily CW.toAmbient X₀₁) 6 2) :
    familyCechPullback eOff_structure offCover.open_ sourceComparisonCover.open_ id
        (fun _ ↦ le_rfl) 6 2
        (familyCechPullback (Category.assoc _ _ _) (fixedFamily CW.toAmbient X₀₁)
          offCover.open_ id offCover_le 6 2 x) =
      familyCechPullback rfl (fixedFamily CW.toAmbient X₀₁) sourceComparisonCover.open_ id
        sourceComparisonCover_le 6 2 x := by
  funext α
  change deRhamMap (secPullback eOff_structure _) 6
      (deRhamMap (secPullback (Category.assoc _ _ _) _) 6 (x (id ∘ (id ∘ α)))) =
    deRhamMap (secPullback rfl _) 6 (x (id ∘ α))
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun φ ↦ deRhamMap φ 6 (x (id ∘ α)))
  apply AlgHom.ext
  intro a
  unfold Sec at a
  unfold secPullback
  unfold Sec
  change (offMap.appLE (opensInter (fixedFamily CW.toAmbient X₀₁) α) (offCover.inter α) _ ≫
      eOff.hom.appLE (offCover.inter α) (sourceComparisonCover.inter α) _).hom a =
    ((ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).ι.appLE
      (opensInter (fixedFamily CW.toAmbient X₀₁) α) (sourceComparisonCover.inter α) _).hom a
  rw [Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ ↦ φ a) (appLE_eq_of_eq (eOff.hom ≫ offMap)
    (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).ι eOff_fac
    (opensInter (fixedFamily CW.toAmbient X₀₁) α) (sourceComparisonCover.inter α) _ _)

private theorem canonical_pullback_class {K : Type} [Field K]
    {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    (n : ℤ) (z : (cechDeRhamComplex sY V).H n) :
    H_dR_pullback hf hX hY n (H_dR_equiv sY hY V n z) =
      H_dR_equiv sX hX U n ((pullbackChainMap hf U V ρ hρ).mapH n z) := by
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ hρ n]
  change H_dR_equiv sX hX U n ((pullbackChainMap hf U V ρ hρ).mapH n
    ((H_dR_equiv sY hY V n).symm (H_dR_equiv sY hY V n z))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem off_all_topZero (O : curveOverlapOff.toScheme.Opens) (hO : IsAffineOpen O) :
    Subsingleton (deRhamSec offStructure O 7) :=
  openPullback_topZero curveOverlapOff.ι rfl 7 overlap_seven_subsingleton O hO

private theorem off_total_pullback
    (x : (cechCohomComplex sAmbientXL (fixedFamily CW.toAmbient X₀₁) 6).cycles 2) :
    H_dR_pullback eOff_structure ⟨D.covZ⟩ hOff 8
      (H_dR_equiv offStructure hOff offCover 8
        (topCechToDeRham offStructure offCover off_all_topZero
          (offColumn.mapH 2
            ((cechCohomComplex sAmbientXL (fixedFamily CW.toAmbient X₀₁) 6).mkH
              2 x.val x.property)))) =
      H_dR_equiv sZ ⟨D.covZ⟩ sourceComparisonCover 8
        (pullClosed rfl sourceComparisonCover (fixedFamily CW.toAmbient X₀₁)
          sourceComparisonCover_le 6 2 divisor_all_topZero x).toTotalClass := by
  let cOff := pullClosed (Category.assoc _ _ _) offCover
    (fixedFamily CW.toAmbient X₀₁) offCover_le 6 2 off_all_topZero x
  let cActual := pullClosed rfl sourceComparisonCover (fixedFamily CW.toAmbient X₀₁)
    sourceComparisonCover_le 6 2 divisor_all_topZero x
  have hc : offColumn.mapH 2
      ((cechCohomComplex sAmbientXL (fixedFamily CW.toAmbient X₀₁) 6).mkH 2 x.val x.property) =
      (cechFormComplex offStructure offCover 6).mkH 2 cOff.val cOff.cech_closed := by
    erw [KChainMap.mapH_mkH]
    rfl
  rw [hc, topCechToDeRham_mkH,
    canonical_pullback_class eOff_structure ⟨D.covZ⟩ hOff sourceComparisonCover offCover
      id (fun _ ↦ le_rfl) 8]
  exact congrArg (H_dR_equiv sZ ⟨D.covZ⟩ sourceComparisonCover 8)
    (closedCech_toTotalClass_pullback eOff_structure sourceComparisonCover offCover
      id (fun _ ↦ le_rfl) cOff cActual (source_pullback_comp x.val))

attribute [local implicit_reducible] divisorMVOpen
attribute [local irreducible] coefficientCoverEquiv normalToSupport curveOverlapSupportEquiv
attribute [local irreducible] normalToDivisorColumn positiveCycleClass topCechToDeRham ClosedCech.toTotalClass

/-- The coherent normal representative realizes the positive divisor support class. -/
theorem normalToSupport_eq_positiveCycleClass (x : OverlapNormalRow)
    (z : (cechFormComplex sZ D.covZ 6).cycles 2)
    (hx : normalToDivisorColumn x = (cechFormComplex sZ D.covZ 6).mkH 2 z.val z.property) :
    curveOverlapSupportEquiv (normalToSupport x) =
      positiveCycleClass (openHypersurface_structure (inf_le_left :
        divisorMVOpen 3 ⊓ projectiveCurveComplement ≤ divisorMVOpen 3))
        ⟨(divisorMVData 3).covZ⟩ ⟨D.covZ⟩ D.covZ 8 (divisorCycle z) := by
  let V := fixedFamily CW.toAmbient X₀₁
  let W := boundaryFamily
  let hV := fun i ↦ X₀₁_isAffine.inf (CW.toAmbient_isAffine i)
  let E := coefficientCoverEquiv sAmbientXL V W hV boundaryFamily_affine sourceFamily_union 6 2
  obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective
    ((cechCohomComplex sAmbientXL V 6).boundariesInCycles 2) x
  obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective
    ((cechCohomComplex sAmbientXL W 6).boundariesInCycles 2) (E x)
  have hxy : E ((cechCohomComplex sAmbientXL V 6).mkH 2 x₀.val x₀.property) =
      (cechCohomComplex sAmbientXL W 6).mkH 2 y₀.val y₀.property :=
    (congrArg E hx₀).trans hy₀.symm
  have hT : ∀ i, D.covZ.open_ i ≤
      (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).ι ⁻¹ᵁ W i := by
    intro i
    exact ((ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).ι.preimage_image_eq
      (D.covZ.open_ i)).ge
  have hTotal := coefficientCover_total rfl sourceComparisonCover D.covZ V W
    sourceComparisonCover_le hT ⟨D.covZ⟩ hV boundaryFamily_affine sourceFamily_union
    6 1 divisor_all_topZero x₀ y₀ hxy
  let cY := pullClosed rfl D.covZ W hT 6 2 divisor_all_topZero y₀
  unfold normalToDivisorColumn at hx
  have hycol : (imageColumn
      (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).ι
      rfl D.covZ.open_ 6).mapH 2
      ((cechCohomComplex sAmbientXL W 6).mkH 2 y₀.val y₀.property) =
      (cechFormComplex sZ D.covZ 6).mkH 2 z.val z.property :=
    (congrArg ((imageColumn
      (ambientToProjective ⁻¹ᵁ (divisorMVOpen 3 ⊓ projectiveCurveComplement)).ι
      rfl D.covZ.open_ 6).mapH 2) hy₀).trans hx
  have hyTotal : cY.toTotalClass =
      (cechDeRhamComplex sZ D.covZ).mkH 8 (divisorCycle z).val (divisorCycle z).property := by
    have h := congrArg (topCechToDeRham sZ D.covZ divisor_all_topZero) hycol
    erw [KChainMap.mapH_mkH] at h
    have hleft := topCechToDeRham_mkH sZ D.covZ divisor_all_topZero cY
    have hright : topCechToDeRham sZ D.covZ divisor_all_topZero
        ((cechFormComplex sZ D.covZ 6).mkH 2 z.val z.property) =
        (cechDeRhamComplex sZ D.covZ).mkH 8 (divisorCycle z).val (divisorCycle z).property := by
      unfold topCechToDeRham
      rfl
    exact hleft.symm.trans (h.trans hright)
  have hcanonical := hTotal.trans (congrArg (H_dR_equiv sZ ⟨D.covZ⟩ D.covZ 8) hyTotal)
  have hsource : curveOverlapSupportEquiv (normalToSupport x) =
      positiveConnecting (openHypersurface_structure (inf_le_left :
        divisorMVOpen 3 ⊓ projectiveCurveComplement ≤ divisorMVOpen 3))
        ⟨(divisorMVData 3).covZ⟩ ⟨D.covZ⟩ 8
        (H_dR_equiv sZ ⟨D.covZ⟩ sourceComparisonCover 8
          (pullClosed rfl sourceComparisonCover V sourceComparisonCover_le 6 2
            divisor_all_topZero x₀).toTotalClass) := by
    unfold normalToSupport
    change curveOverlapSupportEquiv
      (positiveConnecting rfl overlapAmbientCover hOff 8
        (H_dR_equiv offStructure hOff offCover 8
          (topCechToDeRham offStructure offCover off_all_topZero (offColumn.mapH 2 x)))) = _
    rw [curveOverlapSupportEquiv_positiveConnecting]
    apply congrArg (positiveConnecting (openHypersurface_structure (inf_le_left :
        divisorMVOpen 3 ⊓ projectiveCurveComplement ≤ divisorMVOpen 3))
      ⟨(divisorMVData 3).covZ⟩ ⟨D.covZ⟩ 8)
    rw [← hx₀]
    exact off_total_pullback x₀
  unfold positiveCycleClass
  exact hsource.trans (congrArg (positiveConnecting (openHypersurface_structure (inf_le_left :
        divisorMVOpen 3 ⊓ projectiveCurveComplement ≤ divisorMVOpen 3))
    ⟨(divisorMVData 3).covZ⟩ ⟨D.covZ⟩ 8) hcanonical)

end QcrGysinBTCoherentDivisorRepEnd

end CoherentDivisorRepEnd

section CoherentDivisorRepSeal

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrSymbols QcrHypersurfaceResidue QcrGysinClass QcrGysinBT
open QcrGysinBTGlobalBridge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTMonicFractions
open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTMonicCover
open QcrGysinBTOverlapDivisorBridge QcrGysinBTDivisorRoof
open QcrGysinBTCoherentEnlarge QcrGysinBTCoherentEnlargeClose
open QcrGysinBTCoherentEnlargeFinal hiding
  ambientBoundaryFamily ambientBoundaryFamily_affine curveAmbientInclusion
  curveAmbientInclusion_structure fractionCoordinates imageColumnPullback
  imageColumnPullback_isQuasiIso overlapCoordinates overlapMonics_affine
  overlapMonics_le_curve overlapStructure restrictedFamily restrictedFamily_union
open QcrGysinBTCoherentDivisorRep
open QcrGysinBTCoherentDivisorRepClose hiding
  coherentFractionToSupport_apply_cycle monicBasicCover monicBasicOpen overlapStructure
open QcrGysinBTCoherentDivisorRepEnd hiding
  D ambientCycle canonical_pullback_class coefficientCover_total divisorCycle
  imageColumn pullClosed sM sZ signed_on_divisor_cover
open QcrGysinBTDivisorNorm QcrGysinBTDivisorNormClose
open QcrGysinBTMVSource QcrGysinBTMVSourceGlue
open QcrGysinBTRegularNumerator QcrGysinBTMVImage QcrGysinBTFinal
open QcrGysinBTCoherentRow QcrGysinBTCoherentRowSeal
open QcrGysinBTGlobalCurveGysinBridge QcrGysinBTGlobalCurveGysinQuasiIso
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinClose

attribute [local irreducible] Sec Sec.commRing Sec.algebra sAmbientP5L ambientToProjective
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] supportedDivisorGysinNine supportEnlargeAlong deRhamMap
attribute [local implicit_reducible] cechCohomComplex cechDeRhamComplex cechDeRhamBicomplex
attribute [local implicit_reducible] divisorMVOpen monicOverlapOpen

namespace QcrGysinBTCoherentDivisorRepSeal

private abbrev D := divisorMVComplementData 3
private abbrev sM := (divisorMVOpen 3 ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L
private abbrev ambientCycle := QcrGysinBTCoherentDivisorRepEnd.ambientCycle
private abbrev divisorCycle := QcrGysinBTCoherentDivisorRepEnd.divisorCycle
private abbrev signed_on_divisor_cover := QcrGysinBTCoherentDivisorRepEnd.signed_on_divisor_cover
private abbrev pullClosed := @QcrGysinBTCoherentDivisorRepEnd.pullClosed

private theorem cycle_representative {K : Type} [CommRing K] (C : KComplex K)
    (n : ℤ) (z : C.H n) : ∃ x : C.cycles n, C.mkH n x.val x.property = z := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (C.boundariesInCycles n) z
  exact ⟨x, hx⟩

private theorem closed_total_eq {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K)) (C : FinAffineCover X)
    (hZero : ∀ O : X.Opens, IsAffineOpen O → Subsingleton (deRhamSec s O 8))
    (c d : ClosedCech s C 7 3)
    (h : (cechFormComplex s C 7).mkH 3 c.val c.cech_closed =
      (cechFormComplex s C 7).mkH 3 d.val d.cech_closed) :
    c.toTotalClass = d.toTotalClass := by
  obtain ⟨b, hb⟩ := ((cechFormComplex s C 7).mem_boundaries_succ_iff 2 _).mp
    (((cechFormComplex s C 7).mkH_eq_mkH_iff _ _ _ _ _).mp h)
  exact ClosedCech.toTotalClass_eq_of_closed_boundary c d b
    (funext fun α ↦ (hZero _ (C.inter_isAffine α)).elim _ _) hb

private theorem family_pullback_restrict {K : Type} [CommRing K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX) {a b d p q : ℕ}
    (A : Fin a → Y.Opens) (B : Fin b → Y.Opens) (C : Fin d → X.Opens)
    (τ : Fin b → Fin a) (hτ : ∀ i, B i ≤ A (τ i))
    (ρ : Fin d → Fin b) (hρ : ∀ i, C i ≤ f ⁻¹ᵁ B (ρ i)) (c : cechObj sY A p q) :
    familyCechPullback hf B C ρ hρ p q (familyCechRestriction sY A B τ hτ p q c) =
      familyCechPullback hf A C (τ ∘ ρ)
        (fun i _x hx ↦ hτ (ρ i) (hρ i hx)) p q c := by
  funext α
  change deRhamMap _ p (deRhamMap _ p (c ((τ ∘ ρ) ∘ α))) =
    deRhamMap _ p (c ((τ ∘ ρ) ∘ α))
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun φ ↦ deRhamMap φ p (c ((τ ∘ ρ) ∘ α)))
  ext x
  unfold Sec at x
  unfold secPullback secRes
  unfold Sec
  change (Y.presheaf.map _ ≫ f.appLE _ _ _).hom x = (f.appLE _ _ _).hom x
  rw [Scheme.Hom.map_appLE]
  rfl

private theorem family_pullback_comp {K : Type} [CommRing K] {X Y Z : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY) {a b d p q : ℕ}
    (A : Fin a → Z.Opens) (B : Fin b → Y.Opens) (C : Fin d → X.Opens)
    (τ : Fin b → Fin a) (hτ : ∀ i, B i ≤ g ⁻¹ᵁ A (τ i))
    (ρ : Fin d → Fin b) (hρ : ∀ i, C i ≤ f ⁻¹ᵁ B (ρ i)) (c : cechObj sZ A p q) :
    familyCechPullback hf B C ρ hρ p q (familyCechPullback hg A B τ hτ p q c) =
      familyCechPullback (g := f ≫ g) (by rw [Category.assoc, hg, hf]) A C (τ ∘ ρ)
        (fun i _x hx ↦ hτ (ρ i) (hρ i hx)) p q c := by
  funext α
  change deRhamMap _ p (deRhamMap _ p (c ((τ ∘ ρ) ∘ α))) =
    deRhamMap _ p (c ((τ ∘ ρ) ∘ α))
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun φ ↦ deRhamMap φ p (c ((τ ∘ ρ) ∘ α)))
  ext x
  unfold Sec at x
  unfold secPullback
  unfold Sec
  change (g.appLE _ _ _ ≫ f.appLE _ _ _).hom x = ((f ≫ g).appLE _ _ _).hom x
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem family_pullback_congr {K : Type} [CommRing K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f g : X ⟶ Y} (he : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    {m k p q : ℕ} (V : Fin m → Y.Opens) (W : Fin k → X.Opens)
    (r : Fin k → Fin m) (hr : ∀ i, W i ≤ f ⁻¹ᵁ V (r i))
    (hr' : ∀ i, W i ≤ g ⁻¹ᵁ V (r i)) (x : cechObj sY V p q) :
    familyCechPullback hf V W r hr p q x = familyCechPullback hg V W r hr' p q x := by
  subst g
  rfl

private theorem enlarge_openEq {K : Type} [Field K] [CharZero K]
    {X V : Scheme} [X.IsSeparated] [V.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sV : V ⟶ Spec (CommRingCat.of K)}
    {jV : V ⟶ X} [IsOpenImmersion jV] (hjV : jV ≫ sX = sV)
    {W W' : X.Opens} (h : W = W')
    (jU : W.toScheme ⟶ V) (jU' : W'.toScheme ⟶ V)
    (hc : jU ≫ jV = W.ι) (hc' : jU' ≫ jV = W'.ι)
    (hX : Nonempty (FinAffineCover X)) (hV : Nonempty (FinAffineCover V))
    (hW : Nonempty (FinAffineCover W.toScheme))
    (hW' : Nonempty (FinAffineCover W'.toScheme)) (n : ℤ)
    (b : H_dR_support hjV hX hV n) :
    H_dR_support_openEq sX h hX hW hW' n
        (supportEnlargeAlong hjV
          (by rw [← hjV, ← Category.assoc, hc]) hX hV hW rfl hc n b) =
      supportEnlargeAlong hjV
        (by rw [← hjV, ← Category.assoc, hc']) hX hV hW' rfl hc' n b := by
  subst W'
  have he : jU = jU' := (cancel_mono jV).mp (hc.trans hc'.symm)
  subst jU'
  rfl

private abbrev overlapStructure := monicOverlapOpen.ι ≫ sAmbientP5L
private abbrev coordinates := QcrGysinBTOverlapChartInst.overlapCoordinates
private abbrev monics := coordinates.toAlgHom ∘ mPoly m_R
private abbrev monicBasicOpen := basicOpenSup overlapStructure monics
private abbrev monicBasicCover := basicOpenCover overlapStructure
  QcrGysinBTMVImageClose.monicOverlap_top_isAffine monics
private abbrev curveInclusion := QcrGysinBTCoherentEnlargeFinal.curveAmbientInclusion
private abbrev curveInclusion_structure :=
  QcrGysinBTCoherentEnlargeFinal.curveAmbientInclusion_structure
private abbrev ambientFamily := QcrGysinBTCoherentEnlargeFinal.ambientBoundaryFamily
private abbrev ambientFamily_affine :=
  QcrGysinBTCoherentEnlargeFinal.ambientBoundaryFamily_affine
private abbrev monics_le_curve := QcrGysinBTCoherentEnlargeFinal.overlapMonics_le_curve
private abbrev imageColumn := @QcrGysinBTCoherentEnlargeFinal.imageColumnPullback
private abbrev imageColumn_quasiIso :=
  @QcrGysinBTCoherentEnlargeFinal.imageColumnPullback_isQuasiIso
private abbrev intersectionFamily :=
  QcrGysinBTCoherentEnlargeFinal.restrictedFamily
    ambientFamily (basicOpenFam overlapStructure monics)

private theorem monicBasicOpen_eq :
    monicBasicOpen = QcrGysinBTMVImageClose.monicOverlapComplement :=
  QcrGysinBTMVImageClose.basicOpenSup_mappedOverlapMonics

private def basicToCurve :
    monicBasicOpen.toScheme ⟶ (divisorMVOpen 3 ⊓ projectiveCurveComplement).toScheme :=
  monicOverlapOpen.ι.resLE (monicOverlapOpen ⊓ projectiveCurveComplement) monicBasicOpen
    (by
      rw [monicBasicOpen_eq]
      exact fun x hx ↦ ⟨x.property, monicComplementUnion_le_curveComplement hx⟩)

private theorem basicToCurve_comp : basicToCurve ≫ curveInclusion = monicBasicOpen.ι := by
  apply (cancel_mono monicOverlapOpen.ι).mp
  have hc : curveInclusion ≫ monicOverlapOpen.ι =
      (divisorMVOpen 3 ⊓ projectiveCurveComplement).ι :=
    Scheme.homOfLE_ι ambientP5L
      (inf_le_left : divisorMVOpen 3 ⊓ projectiveCurveComplement ≤ monicOverlapOpen)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f ↦ basicToCurve ≫ f) hc).trans
      (Scheme.Hom.resLE_comp_ι _ _))

private theorem basicToCurve_structure :
    basicToCurve ≫ sM = monicBasicOpen.ι ≫ overlapStructure := by
  change basicToCurve ≫ ((divisorMVOpen 3 ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L) = _
  rw [← curveInclusion_structure, ← Category.assoc, basicToCurve_comp]

private theorem intersectionFamily_union : ⨆ i, intersectionFamily i = monicBasicOpen :=
  QcrGysinBTCoherentEnlargeFinal.restrictedFamily_union
    ambientFamily (basicOpenFam overlapStructure monics) monics_le_curve

private def intersectionCover : FinAffineCover monicBasicOpen.toScheme :=
  FinAffineCover.ofOpensFamily intersectionFamily
    (fun _i ↦ inf_le_right.trans (le_iSup (basicOpenFam overlapStructure monics) _))
    (fun _i ↦ (ambientFamily_affine _).inf
      (QcrGysinBTMVImageClose.monicOverlap_top_isAffine.basicOpen _))
    intersectionFamily_union

private abbrev intersectionIndex (i : Fin intersectionCover.m) : Fin D.covM.m :=
  (finProdFinEquiv.symm i).1

private theorem intersectionCover_le_curve (i : Fin intersectionCover.m) :
    intersectionCover.open_ i ≤ basicToCurve ⁻¹ᵁ D.covM.open_ (intersectionIndex i) := by
  intro x hx
  change monicBasicOpen.ι x ∈ intersectionFamily i at hx
  obtain ⟨y, hy, he⟩ := hx.1
  have hc : curveInclusion y = curveInclusion (basicToCurve x) :=
    he.trans (congrArg (fun f ↦ f x) basicToCurve_comp).symm
  change basicToCurve x ∈ D.covM.open_ (intersectionIndex i)
  exact curveInclusion.isOpenEmbedding.injective hc ▸ hy

private theorem divisorCover_le_image (i : Fin D.covM.m) :
    D.covM.open_ i ≤ curveInclusion ⁻¹ᵁ ambientFamily i :=
  (curveInclusion.preimage_image_eq (D.covM.open_ i)).ge

private abbrev restrictionColumn := familyCechRestrictionMap overlapStructure
  ambientFamily intersectionFamily intersectionIndex (fun _ ↦ inf_le_left) 7

private def restrictedCycle
    (x : (cechCohomComplex overlapStructure ambientFamily 7).cycles 3) :
    (cechCohomComplex overlapStructure intersectionFamily 7).cycles 3 :=
  ⟨restrictionColumn.f 3 x.val,
    (restrictionColumn.comm_apply 3 x.val).trans
      ((congrArg (restrictionColumn.f 4) x.property).trans (map_zero _))⟩

private theorem intersection_pullback
    (x : cechObj overlapStructure ambientFamily 7 3) :
    familyCechPullback basicToCurve_structure D.covM.open_ intersectionCover.open_
        intersectionIndex intersectionCover_le_curve 7 3
        (familyCechPullback curveInclusion_structure ambientFamily D.covM.open_ id
          divisorCover_le_image 7 3 x) =
      familyCechPullback rfl intersectionFamily intersectionCover.open_ id
        (fun _ ↦ le_rfl) 7 3 (restrictionColumn.f 3 x) := by
  have hc := family_pullback_comp
    basicToCurve_structure curveInclusion_structure ambientFamily D.covM.open_
    intersectionCover.open_ id divisorCover_le_image intersectionIndex
    intersectionCover_le_curve x
  have hr := family_pullback_restrict
    (f := monicBasicOpen.ι) rfl ambientFamily intersectionFamily intersectionCover.open_
    intersectionIndex (fun _ ↦ inf_le_left) id (fun _ ↦ le_rfl) x
  exact hc.trans ((family_pullback_congr basicToCurve_comp _ rfl
    ambientFamily intersectionCover.open_ intersectionIndex _ _ x).trans hr.symm)

private theorem monic_topZero (O : monicBasicOpen.toScheme.Opens) (hO : IsAffineOpen O) :
    Subsingleton (deRhamSec (monicBasicOpen.ι ≫ overlapStructure) O 8) :=
  openPullback_topZero monicBasicOpen.ι rfl 8
    (ambientChart_topZero monicOverlapOpen) O hO

private def ambientClosed (a : (cechFormComplex sM D.covM 7).cycles 3) :
    ClosedCech sM D.covM 7 3 where
  val := a.val
  cech_closed := a.property
  deRham_closed := funext fun α ↦
    (ambientChart_topZero (divisorMVOpen 3 ⊓ projectiveCurveComplement)
      _ (D.covM.inter_isAffine α)).elim _ _

private theorem image_restriction_total
    (a : (cechFormComplex sM D.covM 7).cycles 3)
    (x : (cechCohomComplex overlapStructure ambientFamily 7).cycles 3)
    (hx : (imageColumn curveInclusion curveInclusion_structure D.covM.open_ 7).mapH 3
      ((cechCohomComplex overlapStructure ambientFamily 7).mkH 3 x.val x.property) =
      (cechFormComplex sM D.covM 7).mkH 3 a.val a.property) :
    H_dR_pullback basicToCurve_structure ⟨monicBasicCover⟩ ⟨D.covM⟩ 10
        (H_dR_equiv sM ⟨D.covM⟩ D.covM 10
          ((cechDeRhamComplex sM D.covM).mkH
            10 (ambientCycle a).val (ambientCycle a).property)) =
      H_dR_equiv (monicBasicOpen.ι ≫ overlapStructure) ⟨monicBasicCover⟩ intersectionCover 10
        (pullClosed rfl intersectionCover intersectionFamily (fun _ ↦ le_rfl)
          7 3 monic_topZero (restrictedCycle x)).toTotalClass := by
  let c := pullClosed curveInclusion_structure D.covM ambientFamily divisorCover_le_image
    7 3 (ambientChart_topZero (divisorMVOpen 3 ⊓ projectiveCurveComplement)) x
  have hclass : (cechFormComplex sM D.covM 7).mkH 3 c.val c.cech_closed =
      (cechFormComplex sM D.covM 7).mkH 3 (ambientClosed a).val
        (ambientClosed a).cech_closed := by
    erw [KChainMap.mapH_mkH] at hx
    exact hx
  have ht := closed_total_eq sM D.covM
    (ambientChart_topZero (divisorMVOpen 3 ⊓ projectiveCurveComplement)) c (ambientClosed a) hclass
  change H_dR_pullback basicToCurve_structure ⟨monicBasicCover⟩ ⟨D.covM⟩ 10
    (H_dR_equiv sM ⟨D.covM⟩ D.covM 10 (ambientClosed a).toTotalClass) = _
  rw [← ht, QcrGysinBTCoherentDivisorRepEnd.canonical_pullback_class
    basicToCurve_structure ⟨monicBasicCover⟩ ⟨D.covM⟩ intersectionCover D.covM
    intersectionIndex intersectionCover_le_curve 10]
  exact congrArg
    (H_dR_equiv (monicBasicOpen.ι ≫ overlapStructure) ⟨monicBasicCover⟩ intersectionCover 10)
    (closedCech_toTotalClass_pullback basicToCurve_structure intersectionCover D.covM
      intersectionIndex intersectionCover_le_curve c
      (pullClosed rfl intersectionCover intersectionFamily (fun _ ↦ le_rfl)
        7 3 monic_topZero (restrictedCycle x)) (intersection_pullback x.val))

private theorem basic_enlarge_positiveConnecting (b : H_dR sM ⟨D.covM⟩ 10) :
    QcrGysinBTMVImageClose.overlapSupportPresentationEquiv
        (positiveConnecting rfl ⟨(divisorMVData 3).covM⟩ ⟨monicBasicCover⟩ 10
          (H_dR_pullback basicToCurve_structure ⟨monicBasicCover⟩ ⟨D.covM⟩ 10 b)) =
      QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge
        (positiveConnecting (openAmbient_structure inf_le_left)
          ⟨(divisorMVData 3).covM⟩ ⟨D.covM⟩ 10 b) := by
  have hn := supportEnlargeAlong_positiveConnecting
    (openAmbient_structure inf_le_left) basicToCurve_structure
    ⟨(divisorMVData 3).covM⟩ ⟨D.covM⟩ ⟨monicBasicCover⟩ rfl basicToCurve_comp 10 b
  refine (congrArg QcrGysinBTMVImageClose.overlapSupportPresentationEquiv hn.symm).trans ?_
  unfold QcrGysinBTMVImageClose.overlapSupportPresentationEquiv
    QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge
  apply congrArg QcrGysinBTMVImageClose.monicOverlapSupportEquiv
  exact enlarge_openEq (openAmbient_structure inf_le_left) monicBasicOpen_eq
    basicToCurve QcrGysinBTCoherentEnlarge.monicToCurveOff
    basicToCurve_comp QcrGysinBTCoherentEnlarge.monicToCurveOff_comp
    _ _ _ _ 11 (positiveConnecting (openAmbient_structure inf_le_left)
      ⟨(divisorMVData 3).covM⟩ ⟨D.covM⟩ 10 b)

private abbrev fractionCoordinates := QcrGysinBTCoherentEnlargeFinal.fractionCoordinates

private theorem fraction_realization_cycle
    (b : (cechCohomComplex overlapStructure (basicOpenFam overlapStructure monics) 7).cycles 3) :
    coherentFractionToSupport
        (fractionCoordinates (principalCechToFraction overlapStructure
          QcrGysinBTMVImageClose.monicOverlap_top_isAffine monics 7
          ((cechCohomComplex overlapStructure (basicOpenFam overlapStructure monics) 7).mkH
            3 b.val b.property))) =
      QcrGysinBTMVImageClose.overlapSupportPresentationEquiv
        (positiveConnecting rfl ⟨(divisorMVData 3).covM⟩ ⟨monicBasicCover⟩ 10
          (H_dR_equiv _ ⟨monicBasicCover⟩ monicBasicCover 10
            (pullClosed rfl monicBasicCover (basicOpenFam overlapStructure monics)
              (fun _ ↦ le_rfl) 7 3
              (openPullback_topZero _ rfl 8 (ambientChart_topZero monicOverlapOpen))
              b).toTotalClass)) :=
  QcrGysinBTCoherentDivisorRepClose.coherentFractionToSupport_apply_cycle b

private abbrev overlapTopAffine := QcrGysinBTMVImageClose.monicOverlap_top_isAffine
private abbrev monics_affine := QcrGysinBTCoherentEnlargeFinal.overlapMonics_affine
private abbrev imageQuasiIso :=
  imageColumn_quasiIso curveInclusion curveInclusion_structure D.covM.open_ 7
private abbrev monicRestriction :=
  coherentOpenRestriction overlapStructure ambientFamily (basicOpenFam overlapStructure monics)
    ambientFamily_affine monics_affine monics_le_curve 7 3
private abbrev intersectionEquiv :=
  coefficientCoverEquiv overlapStructure intersectionFamily (basicOpenFam overlapStructure monics)
    (fun i ↦ (ambientFamily_affine (intersectionIndex i)).inf
      (monics_affine (finProdFinEquiv.symm i).2))
    monics_affine intersectionFamily_union 7 3
private abbrev monicFraction :=
  principalCechToFraction overlapStructure overlapTopAffine monics 7

/-- A cycle representing the quasi-isomorphism preimage of a class, with both
descriptions of its class. -/
private theorem quasiIso_representative {K : Type} [CommRing K] {A B : KComplex K}
    {φ : KChainMap A B} (h : φ.IsQuasiIso) (n : ℤ) (z : B.H n) :
    ∃ x : A.cycles n, A.mkH n x.val x.property = (h.equiv n).symm z ∧
      φ.mapH n (A.mkH n x.val x.property) = z := by
  obtain ⟨x, hx⟩ := cycle_representative A n ((h.equiv n).symm z)
  exact ⟨x, hx, (congrArg (h.equiv n) hx).trans ((h.equiv n).apply_symm_apply z)⟩

/-- The fraction map unfolded one composition at a time; every factor is obtained
by unification, so no factor is re-elaborated. -/
private theorem divisorColumnToFractions_apply (z) :
    divisorColumnToFractions z =
      fractionCoordinates (monicFraction (monicRestriction ((imageQuasiIso.equiv 3).symm z))) :=
  (LinearMap.comp_apply _ _ z).trans (congrArg fractionCoordinates
    ((LinearMap.comp_apply _ _ z).trans (congrArg monicFraction (LinearMap.comp_apply _ _ z))))

/-- Restriction to the four monic opens on a cycle representative. -/
private theorem monicRestriction_mkH
    (x : (cechCohomComplex overlapStructure ambientFamily 7).cycles 3) :
    monicRestriction
        ((cechCohomComplex overlapStructure ambientFamily 7).mkH 3 x.val x.property) =
      intersectionEquiv ((cechCohomComplex overlapStructure intersectionFamily 7).mkH
        3 (restrictedCycle x).val (restrictedCycle x).property) :=
  (LinearMap.comp_apply _ _ _).trans
    (congrArg intersectionEquiv (KChainMap.mapH_mkH restrictionColumn 3 x.val x.property))

attribute [local irreducible] coherentOpenRestriction
attribute [local irreducible] coefficientCoverEquiv
attribute [local irreducible] QcrGysinBTMVImageClose.overlapSupportPresentationEquiv
attribute [local irreducible] QcrGysinBTMVImageClose.monicOverlapSupportEquiv
attribute [local irreducible] QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge
attribute [local irreducible] coherentFractionToSupport divisorColumnToFractions positiveCycleClass
attribute [local irreducible] positiveConnecting H_dR_pullback

/-- The comparison for fixed cycle representatives. It is stated before
`cechCohomComplex` is frozen: its last step unifies through the Čech cochains. -/
private theorem enlarge_of_representatives
    (a : (cechFormComplex sM D.covM 7).cycles 3)
    (x : (cechCohomComplex overlapStructure ambientFamily 7).cycles 3)
    (y : (cechCohomComplex overlapStructure (basicOpenFam overlapStructure monics) 7).cycles 3)
    (hcol : (imageColumn curveInclusion curveInclusion_structure D.covM.open_ 7).mapH 3
      ((cechCohomComplex overlapStructure ambientFamily 7).mkH 3 x.val x.property) =
      (cechFormComplex sM D.covM 7).mkH 3 a.val a.property)
    (hxy : intersectionEquiv ((cechCohomComplex overlapStructure intersectionFamily 7).mkH
        3 (restrictedCycle x).val (restrictedCycle x).property) =
      (cechCohomComplex overlapStructure (basicOpenFam overlapStructure monics) 7).mkH
        3 y.val y.property)
    (hfrac : divisorColumnToFractions
        ((cechFormComplex sM D.covM 7).mkH 3 a.val a.property) =
      fractionCoordinates (monicFraction
        ((cechCohomComplex overlapStructure (basicOpenFam overlapStructure monics) 7).mkH
          3 y.val y.property))) :
    QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge
        (positiveCycleClass (openAmbient_structure inf_le_left)
          ⟨(divisorMVData 3).covM⟩ ⟨D.covM⟩ D.covM 10 (ambientCycle a)) =
      coherentFractionToSupport (divisorColumnToFractions
        ((cechFormComplex sM D.covM 7).mkH 3 a.val a.property)) := by
  unfold positiveCycleClass
  have ht := QcrGysinBTCoherentDivisorRepEnd.coefficientCover_total
    rfl intersectionCover monicBasicCover intersectionFamily
    (basicOpenFam overlapStructure monics) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    ⟨monicBasicCover⟩ (fun i ↦ (ambientFamily_affine (intersectionIndex i)).inf
      (monics_affine (finProdFinEquiv.symm i).2)) monics_affine
    intersectionFamily_union 7 2 monic_topZero (restrictedCycle x) y hxy
  have hc := (image_restriction_total a x hcol).trans ht
  exact (basic_enlarge_positiveConnecting
    (H_dR_equiv sM ⟨D.covM⟩ D.covM 10
      ((cechDeRhamComplex sM D.covM).mkH 10 (ambientCycle a).val
        (ambientCycle a).property))).symm.trans
    ((congrArg _ (congrArg _ hc)).trans ((fraction_realization_cycle y).symm.trans
      (congrArg coherentFractionToSupport hfrac.symm)))

attribute [local irreducible] cechCohomComplex

/-- Enlarging the positive divisor-cover class agrees with coherent fraction realization.
The restriction passes through the intersection cover and the four principal opens. -/
theorem enlarge_positiveCycleClass_eq_coherentFractionToSupport
    (a : (cechFormComplex sM D.covM 7).cycles 3) :
    QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge
        (positiveCycleClass (openAmbient_structure inf_le_left)
          ⟨(divisorMVData 3).covM⟩ ⟨D.covM⟩ D.covM 10 (ambientCycle a)) =
      coherentFractionToSupport (divisorColumnToFractions
        ((cechFormComplex sM D.covM 7).mkH 3 a.val a.property)) :=
  (quasiIso_representative imageQuasiIso 3
    ((cechFormComplex sM D.covM 7).mkH 3 a.val a.property)).elim
    fun (x : (cechCohomComplex overlapStructure ambientFamily 7).cycles 3) hx ↦
      (cycle_representative
        (cechCohomComplex overlapStructure (basicOpenFam overlapStructure monics) 7) 3
        (monicRestriction
          ((cechCohomComplex overlapStructure ambientFamily 7).mkH 3 x.val x.property))).elim
        fun y hy ↦ enlarge_of_representatives a x y hx.2
          ((monicRestriction_mkH x).symm.trans hy.symm)
          ((divisorColumnToFractions_apply _).trans
            (congrArg (fun w ↦ fractionCoordinates (monicFraction w))
              ((congrArg monicRestriction hx.1.symm).trans hy.symm)))

/-! ### Kernel-friendly application wrappers

`DFunLike.coe` and `Neg.neg` are projections, so the kernel unfolds them before it
compares arguments; on the bundled maps below that evaluates whole cohomology maps.
The ordinary definitions `ap` and `negOf` make it compare arguments first. -/

private def ap {F α β : Type} [FunLike F α β] (f : F) (x : α) : β := f x
private def negOf {M : Type} [Neg M] (x : M) : M := -x
private theorem ap_of_coe_eq {F α β : Type} [FunLike F α β] {f : F} {x : α} {b : β}
    (h : f x = b) : ap f x = b := h
private theorem coe_of_ap_eq {F α β : Type} [FunLike F α β] {f : F} {x : α} {b : β}
    (h : ap f x = b) : f x = b := h
private theorem eq_negOf_of_eq_neg {M : Type} [Neg M] {a x : M} (h : a = -x) : a = negOf x := h
private theorem eq_neg_of_eq_negOf {M : Type} [Neg M] {a x : M} (h : a = negOf x) : a = -x := h
private theorem eq_of_ap_arg {F α β δ : Type} [FunLike F α β] {lhs : δ} (g : β → δ) {f : F}
    {m m' : α} {b : β} (h : lhs = g (f m)) (hm : m = m') (hb : ap f m' = b) : lhs = g b := by
  subst hm hb; exact h
/-- A signed three-step composite. The middle map is read off from `hP`, and the
composite is compared with `d` only as a map. -/
private theorem comp_chain_neg {K : Type} [Semiring K] {M₁ M₂ M₃ M₄ : Type}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup M₃] [Module K M₃] [AddCommGroup M₄] [Module K M₄]
    (e : M₃ →ₗ[K] M₄) (c : M₁ ≃ₗ[K] M₂) {P : M₂ →ₗ[K] M₃} {y : M₁} {w : M₂} {v v' : M₃} {r : M₄}
    (hc : ap c y = w) (hP : ap P w = negOf v) (hv : v = v') (he : ap e v' = r)
    (d : M₁ →ₗ[K] M₄) (hd : d = e.comp (P.comp c.toLinearMap)) :
    ap d y = negOf r := by
  subst hc hv he hd
  exact (congrArg e hP).trans (map_neg e v)

attribute [local irreducible] ap negOf
attribute [local irreducible] normalToSupport curveOverlapSupportEquiv
attribute [local irreducible] normalToDivisorColumn coherentEnlarge
attribute [local irreducible] SmoothDivisorData.logBicomplex SmoothDivisorData.incl1
attribute [local irreducible] SmoothDivisorData.resObj regularLogColumn openDivisorData

/-- The coherent overlap divisor representative has totalization sign `-1`. -/
theorem divisor_representative_coherent (x : OverlapNormalRow) :
    QcrGysinBTCoherentEnlarge.divisorAndEnlarge
        (QcrGysinBTCoherentEnlarge.normalToSupport x) =
      -QcrGysinBTCoherentDivisorRepClose.coherentFractionToSupport
        (QcrGysinBTCoherentEnlargeFinal.coherentEnlarge x) := by
  obtain ⟨z, l, a, hx, hl, ha, he⟩ := logarithmic_representative_exists x
  exact eq_neg_of_eq_negOf (coe_of_ap_eq (comp_chain_neg
    QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge curveOverlapSupportEquiv
    (ap_of_coe_eq (normalToSupport_eq_positiveCycleClass x z hx))
    (eq_negOf_of_eq_neg (ap_of_coe_eq (signed_on_divisor_cover z l a hl ha))) rfl
    (ap_of_coe_eq (eq_of_ap_arg coherentFractionToSupport
      (enlarge_positiveCycleClass_eq_coherentFractionToSupport a) rfl (ap_of_coe_eq he.symm)))
    QcrGysinBTCoherentEnlarge.divisorAndEnlarge rfl))

/-- Equality with the regular overlap fraction gives the sealed supported realization. -/
theorem divisor_representative_of_eq_overlapTopFraction
    (x : OverlapNormalRow) (θ : OverlapSource)
    (h : QcrGysinBTCoherentEnlargeFinal.coherentEnlarge x =
      QcrGysinBTMVSource.overlapTopFraction θ) :
    QcrGysinBTCoherentEnlarge.divisorAndEnlarge
        (QcrGysinBTCoherentEnlarge.normalToSupport x) =
      -QcrGysinBTMVSourceGlue.overlapFractionToSupport
        (QcrGysinBTCoherentEnlargeFinal.coherentEnlarge x) := by
  exact (divisor_representative_coherent x).trans (congrArg Neg.neg
    (coherentFractionToSupport_eq_of_eq_overlapTopFraction (coherentEnlarge x) θ h))

end QcrGysinBTCoherentDivisorRepSeal

end CoherentDivisorRepSeal

end

end
