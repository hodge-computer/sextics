import Proposal.QcrGysinBTGlobalSupportEnlarge
import Proposal.QcrGysinBTRegularNumerator
import Proposal.QcrGysinBTMVImage

/-!
# QcrGysinBTMVSource

Consolidated module combining: `QcrGysinBTMVSource`, `QcrGysinBTMVSourceClose`.
-/

set_option autoImplicit false

section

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

end

end

section

/-!
# Concrete principal presentation on the projection overlap

The inverse coordinate transport gives an algebra map from the regular Laurent
polynomial ring to sections of the actual affine projection overlap. Transporting
`overlapVolume` along this map gives a positive first-power supported fraction,
independent of its polynomial representative.

The coordinate construction follows the parallel `QcrGysinBTMVImageClose`
development. This module imports only the two frozen source and image modules.

The identification of the principal complement with the coherent
`MonicOverlapSupport` presentation, the comparison with the actual restricted
divisor Gysin, and the transport of the two-open primitives through that
comparison remain unproved. In particular, this module does not export
`ambientIncidenceClass_eq_δ_MV`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrTraceForm QcrTraceFormInstance
open QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTMonicCover QcrGysinBTRegularNumerator QcrGysinBTNumeratorBridge
open QcrGysinBTMonicProjectiveTrace QcrGysinBTMonicProjectiveTraceSeal
open QcrGysinBTMonicProjectiveTraceFinal QcrGysinBTMonicProjectiveTraceComplete
open QcrGysinBTMonicTraceEval QcrGysinBTProductEval
open QcrHypersurfaceResidue

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement

open QcrGysinBTRegularNumeratorEnd QcrGysinBTRegularNumeratorSeal
open QcrGysinBTMVImage QcrGysinBTMVSource

attribute [local irreducible] m_R regularNumerator
attribute [local irreducible] QcrGysinBTMVSource.regularNormalForm

namespace QcrGysinBTMVSourceClose

open QcrGysinBTMVImageClose hiding overlapRingHom

section OverlapRing

attribute [local irreducible] Sec.commRing Sec.algebra

/-- The exact affine presentation map on the projection overlap: the Laurent
parameter is `ℓ₁/ℓ₀` and the four variables are the remaining chart-zero ratios. -/
def overlapRingHom : S →ₐ[GenericField]
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ where
  toRingHom := MvPolynomial.eval₂Hom overlapParameterHom.toRingHom
    (fun k ↦ overlapChartPolynomial (MvPolynomial.X k.succ))
  commutes' a :=
    (MvPolynomial.eval₂_C _ _ _).trans (overlapParameterHom.commutes a)

@[simp] theorem overlapRingHom_C (r : R) :
    overlapRingHom (MvPolynomial.C r) = overlapParameterHom r :=
  MvPolynomial.eval₂_C _ _ _

@[simp] theorem overlapRingHom_X (k : Fin 4) :
    overlapRingHom (MvPolynomial.X k) = overlapChartPolynomial (MvPolynomial.X k.succ) :=
  MvPolynomial.eval₂_X _ _ _

@[simp] theorem overlapParameterHom_algebraMap (p : Polynomial PfaffianField) :
    overlapParameterHom (algebraMap (Polynomial PfaffianField) R p) =
      overlapPolynomialParameterHom p := by
  rw [overlapParameterHom, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

@[simp] theorem overlapRingHom_parameter :
    overlapRingHom (MvPolynomial.C (regularParameterUnit : R)) =
      overlapChartPolynomial (MvPolynomial.X 0) := by
  rw [overlapRingHom_C, regularParameterUnit_val, overlapParameterHom_algebraMap]
  simp only [overlapPolynomialParameterHom, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X]

end OverlapRing

section PrincipalOverlap

/-- Structure map on the actual projection overlap. -/
abbrev overlapStructure := monicOverlapOpen.ι ≫ sAmbientP5L

/-- Affineness of the top open of the overlap scheme. -/
theorem overlapTop_isAffine : IsAffineOpen (⊤ : monicOverlapOpen.toScheme.Opens) := by
  let : IsAffine monicOverlapOpen.toScheme := monicOverlapOpen_isAffine
  exact isAffineOpen_top _

/-- The ordered seven-form transported from the regular polynomial presentation. -/
def overlapVolumeSection : deRhamSec overlapStructure ⊤ 7 :=
  deRhamMap overlapRingHom 7 QcrGysinBTMVSource.overlapVolume

/-- The principal complement defined by the four mapped regular monic equations. -/
abbrev overlapPrincipalComplement : monicOverlapOpen.toScheme.Opens :=
  basicOpenSup overlapStructure (mappedOverlapMonics overlapStructure overlapRingHom)

/-- The supported group of the concrete principal presentation. -/
abbrev OverlapPrincipalSupport :=
  H_dR_support (j := overlapPrincipalComplement.ι) (sX := overlapStructure) rfl
    ⟨singleOpenCover overlapTop_isAffine⟩
    ⟨basicOpenCover overlapStructure overlapTop_isAffine
      (mappedOverlapMonics overlapStructure overlapRingHom)⟩ 11

/-- The first-power supported fraction on the actual affine overlap.
Transport to the coherent `MonicOverlapSupport` presentation is separate. -/
def overlapPrincipalClass (u : B) : OverlapPrincipalSupport :=
  mappedMonicFractionClass overlapStructure overlapRingHom overlapTop_isAffine
    (ambientChart_topZero monicOverlapOpen) _ _ overlapVolumeSection u

/-- Every polynomial representative gives the same principal supported fraction. -/
theorem overlapPrincipalClass_eq_of_mk (u : B) (p : S)
    (hp : monicQuotient m_R p = u) :
    firstPowerSupportClass overlapStructure (ambientChart_topZero monicOverlapOpen)
      overlapTop_isAffine (mappedOverlapMonics overlapStructure overlapRingHom) _ _
      (overlapRingHom p • overlapVolumeSection) = overlapPrincipalClass u := by
  exact mappedMonicFractionClass_eq_of_mk overlapStructure overlapRingHom
    overlapTop_isAffine (ambientChart_topZero monicOverlapOpen) _ _ overlapVolumeSection u p hp

/-- The source module's normal form gives the identical supported fraction. -/
theorem overlapPrincipalClass_eq_regularNormalForm (u : B) :
    firstPowerSupportClass overlapStructure (ambientChart_topZero monicOverlapOpen)
      overlapTop_isAffine (mappedOverlapMonics overlapStructure overlapRingHom) _ _
      (overlapRingHom (QcrGysinBTMVSource.regularNormalForm u) • overlapVolumeSection) =
        overlapPrincipalClass u :=
  overlapPrincipalClass_eq_of_mk u (QcrGysinBTMVSource.regularNormalForm u)
    (QcrGysinBTMVSource.monicQuotient_regularNormalForm u)

end PrincipalOverlap

section CurveComplement

attribute [local irreducible] Sec.commRing Sec.algebra overlapCurveIdeal

/-- An annihilating scalar times the bounded lift lies in the monic ideal. -/
theorem regularNormalForm_mul_mem_span (g : S) (u : B)
    (hu : monicQuotient m_R g * u = 0) :
    g * QcrGysinBTMVSource.regularNormalForm u ∈
      Ideal.span (Set.range (mPoly m_R)) := by
  apply (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span (Set.range (mPoly m_R)))).mp
  change monicQuotient m_R (g * QcrGysinBTMVSource.regularNormalForm u) = 0
  rw [map_mul, QcrGysinBTMVSource.monicQuotient_regularNormalForm, hu]

/-- Where an annihilator becomes a unit, the mapped numerator lies in the monic ideal. -/
theorem regularNormalForm_map_mem_span_of_isUnit {A : Type} [CommRing A]
    (φ : S →+* A) (g : S) (u : B) (hu : monicQuotient m_R g * u = 0)
    (hg : IsUnit (φ g)) :
    φ (QcrGysinBTMVSource.regularNormalForm u) ∈
      Ideal.span (Set.range (fun k : Fin 4 ↦ φ (mPoly m_R k))) := by
  have h := Ideal.mem_map_of_mem φ (regularNormalForm_mul_mem_span g u hu)
  rw [Ideal.map_span, ← Set.range_comp, map_mul] at h
  exact (Ideal.unit_mul_mem_iff_mem _ hg).mp h

/-- A principal presentation has zero fraction class wherever an annihilator is a unit. -/
theorem mappedMonicFractionClass_zero_of_isUnit {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of GenericField)) (φ : S →ₐ[GenericField] Sec s ⊤)
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U 8))
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s (mappedOverlapMonics s φ)).toScheme))
    (ω : deRhamSec s ⊤ 7) (g : S) (u : B)
    (hu : monicQuotient m_R g * u = 0) (hg : IsUnit (φ g)) :
    mappedMonicFractionClass s φ hTop hTopZero hX hF ω u = 0 := by
  exact (mappedMonicFractionClass_eq_of_mk s φ hTop hTopZero hX hF ω u
    (QcrGysinBTMVSource.regularNormalForm u)
    (QcrGysinBTMVSource.monicQuotient_regularNormalForm u)).symm.trans
      (firstPowerSupportClass_smul_mem_span s hTop hTopZero (mappedOverlapMonics s φ)
        hX hF _ (regularNormalForm_map_mem_span_of_isUnit φ.toRingHom g u hu hg) ω)

/-- The regular numerator's fraction vanishes on every affine presentation of a curve-complement open. -/
theorem mappedRegularNumeratorClass_zero_of_isUnit {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of GenericField)) (φ : S →ₐ[GenericField] Sec s ⊤)
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U 8))
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s (mappedOverlapMonics s φ)).toScheme))
    (ω : deRhamSec s ⊤ 7) (g : S) (hg : g ∈ overlapCurveIdeal) (hunit : IsUnit (φ g))
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    mappedMonicFractionClass s φ hTop hTopZero hX hF ω (regularNumerator θ) = 0 :=
  mappedMonicFractionClass_zero_of_isUnit s φ hTop hTopZero hX hF ω g (regularNumerator θ)
    (regularNumerator_annihilated g hg θ) hunit

end CurveComplement

end QcrGysinBTMVSourceClose

end

end
