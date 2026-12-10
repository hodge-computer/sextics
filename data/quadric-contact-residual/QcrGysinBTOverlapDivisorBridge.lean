import Proposal.QcrGysinBTDivisorNormClose
import Proposal.QcrGysinBTCurveCoverMV
import Proposal.QcrGysinBTCoherentOverlapLift

/-!
# The ordered divisor comparison and coherent overlap representatives

The coherent-lift boundary follows Astra's final-seal blueprint, §§4 and 6B.
The construction is parameterized by a degree-three overlap curve Gysin and
its coherent lift. The lift retains the normal row, coherent support enlargement,
and their restriction comparisons before passing to de Rham cohomology.
In particular, no inverse of `overlapFractionToSupport` is used.

The local instantiation retains the chosen principal geometric realization of
the specified smooth-chart algebra. The local divisor comparison has multiplier
`+1`; the subsequent passage from the four-normal cup to a positive fraction
has multiplier `localCupUnit = -1`. The coherent lift must retain the global
representative comparison in this convention.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham QcrHypersurfaceResidue
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinClass QcrGysinBT QcrGysinBTFinal QcrGysinBTDivisorNorm QcrGysinBTDivisorNormClose
open QcrGysinBTGlobalBridge QcrGysinBTGlobalEnlargeDet QcrGysinBTGlobalSupportEnlarge
open QcrGysinBTMonicFractions QcrGysinBTCoherentGysin QcrGysinBTCoherentGysinClose
open QcrGysinBTRegularNumerator QcrGysinBTRegularNumeratorSeal
open QcrGysinBTGlobalCurveGysin QcrGysinBTCurveCoverMV QcrGysinBTMVSourceGlue
open QcrGysinBTMVSource QcrGysinBTNumeratorBridge

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] supportedDivisorGysinNine localThreeNormalCupSupportClass
attribute [local irreducible] localFourNormalCupSupportClass
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] overlapFractionToSupport chartDenominator overlapCurveIdeal
attribute [local irreducible] overlapTopFraction chartNormals chartMonics chartCurveRestriction
attribute [local irreducible] chartMatrix chartTopCoord chartMonicLocalizationMap

namespace QcrGysinBTOverlapDivisorBridge

/-- The last three equations, retaining the order after the hypersurface equation. -/
def chartAmbientThree (a : SmoothIncidenceChart) : Fin 3 → SmoothIncidenceRing a :=
  fun k ↦ chartNormals a k.succ

theorem chartNormals_cons (a : SmoothIncidenceChart) :
    chartNormals a = Fin.cons (chartNormals a 0) (chartAmbientThree a) := by
  funext k
  exact Fin.cases rfl (fun _ ↦ rfl) k

/-- These are exactly the three equations used by the fixed hypersurface cover. -/
theorem chartAmbientThree_on_hypersurface (a : SmoothIncidenceChart)
    {T : ambientXL.Opens} (hT : T ≤ W (chartDenominator a)) :
    chartToSections a hT ∘ chartNormals a = Fin.cons 0 (chartThree a hT) :=
  chartToSections_normals a hT

section SmoothChart
variable {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable (sM : M ⟶ Spec (CommRingCat.of GenericField))
variable {sU : U ⟶ Spec (CommRingCat.of GenericField)}
variable {sZ : Z ⟶ Spec (CommRingCat.of GenericField)}
variable (j : U ⟶ M) (i : Z ⟶ M) [IsOpenImmersion j] [IsClosedImmersion i]
variable (hj : j ≫ sM = sU) (hi : i ≫ sM = sZ)
variable (hTop : IsAffineOpen (⊤ : M.Opens)) (hTopZ : IsAffineOpen (⊤ : Z.Opens))
variable (a : SmoothIncidenceChart) (coordinates : SmoothIncidenceRing a →ₐ[GenericField] Sec sM ⊤)

abbrev smoothChartEquation : Sec sM ⊤ := coordinates (chartNormals a 0)
abbrev smoothChartThree : Fin 3 → Sec sM ⊤ := coordinates ∘ chartAmbientThree a

variable (hf : IsSmoothPrincipal GenericField (smoothChartEquation sM a coordinates))
variable (hideal : i.ker.ideal ⟨⊤, hTop⟩ = Ideal.span {secToΓ sM ⊤ (smoothChartEquation sM a coordinates)})
variable (hopen : M.basicOpen (secToΓ sM ⊤ (smoothChartEquation sM a coordinates)) = j.opensRange)

/-- The canonical divisor data for the four smooth-chart equations in their fixed order. -/
abbrev smoothChartDivisorData :=
  principalFourOpenDivisorData sM j i hj hi hTop (smoothChartEquation sM a coordinates) hf hideal hopen (smoothChartThree sM a coordinates)

/-- Restriction to the four-open complement has unit `+1`. -/
abbrev smoothChartDivisorHom :=
  principalFourOpenDivisorHom sM j i hj hi hTop (smoothChartEquation sM a coordinates) hf hideal hopen (smoothChartThree sM a coordinates)

variable (hTopZeroM : ∀ T : M.Opens, IsAffineOpen T → Subsingleton (deRhamSec sM T 8))
variable (hM : Nonempty (FinAffineCover M))
variable (hMfour : Nonempty (FinAffineCover (basicOpenSup sM (Fin.cons (smoothChartEquation sM a coordinates) (smoothChartThree sM a coordinates))).toScheme))
variable (hZ : Nonempty (FinAffineCover Z))
variable (hZthree : Nonempty (FinAffineCover
  (basicOpenSup sZ (regularImmersionPulledGenerators hi (smoothChartThree sM a coordinates))).toScheme))

/-- Local transitivity for every smooth chart, with exact multiplier `κ = +1`.
The coordinate map realizes its four equations on the chosen principal divisor chart. -/
theorem smoothChartDivisorGysinNine_eq_fourNormalCup
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :
    supportedDivisorGysinNine
      (smoothChartDivisorHom sM j i hj hi hTop a coordinates hf hideal hopen)
      hM hMfour hZ hZthree
      (localThreeNormalCupSupportClass sZ hTopZ (regularImmersionPulledGenerators hi (smoothChartThree sM a coordinates))
        (principalHypersurface_topZero7 sM i hi hTop
          (smoothChartEquation sM a coordinates) hf hideal hTopZ hTopZeroM) hZ hZthree (formPullback (secPullback hi (le_preimage_top i ⊤)) 3
          (deRhamMap coordinates 3 η))) =
      localFourNormalCupSupportClass sM hTop (Fin.cons (smoothChartEquation sM a coordinates) (smoothChartThree sM a coordinates)) hTopZeroM hM hMfour
        (deRhamMap coordinates 3 η) := by
  exact localSupportedDivisorGysinNine_eq_fourNormalCup sM j i hj hi hTop (smoothChartEquation sM a coordinates) hf hideal hopen (smoothChartThree sM a coordinates)
    hTopZ hTopZeroM hM hMfour hZ hZthree (deRhamMap coordinates 3 η)

end SmoothChart

/-- Three-forms on the actual affine curve overlap. -/
abbrev OverlapSource := deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3

/-- The degree-six coherent normal row, before applying the divisor map. -/
abbrev OverlapNormalRow := coherentTwo sAmbientXL CW.toAmbient 6 X₀₁

abbrev ChartNormalFractions (a : SmoothIncidenceChart) :=
  GenFrac (deRhamModule GenericField (SmoothIncidenceRing a) 7) (chartNormals a)

abbrev LocalizedOverlapFractions (g : S) :=
  LocalizedModule (Submonoid.powers g) OverlapFractions

/-- The curve complement in the affine hypersurface overlap. -/
abbrev curveOverlapOff : X₀₁.toScheme.Opens := X₀₁.ι ⁻¹ᵁ U_C

abbrev overlapAmbientCover : Nonempty (FinAffineCover X₀₁.toScheme) :=
  ⟨FinAffineCover.ofIsAffineOpen X₀₁_isAffine⟩

abbrev CurveOverlapSupport (hOff : Nonempty (FinAffineCover curveOverlapOff.toScheme)) :=
  H_dR_support (j := curveOverlapOff.ι) (sX := X₀₁.ι ≫ sAmbientXL) rfl
    overlapAmbientCover hOff 9

private def curveRepresentativeCondition
    {hOff : Nonempty (FinAffineCover curveOverlapOff.toScheme)}
    (G : OverlapSource →ₗ[GenericField] CurveOverlapSupport hOff)
    (N : OverlapSource →ₗ[GenericField] OverlapNormalRow)
    (R : OverlapNormalRow →ₗ[GenericField] CurveOverlapSupport hOff) : Prop :=
  ∀ θ, G θ = R (N θ)

private def divisorRepresentativeCondition
    {hOff : Nonempty (FinAffineCover curveOverlapOff.toScheme)}
    (P : CurveOverlapSupport hOff →ₗ[GenericField] MonicOverlapSupport)
    (R : OverlapNormalRow →ₗ[GenericField] CurveOverlapSupport hOff)
    (E : OverlapNormalRow →ₗ[GenericField] OverlapFractions) : Prop :=
  ∀ x, P (R x) = -overlapFractionToSupport (E x)

private def chartNormalCondition
    (N : OverlapSource →ₗ[GenericField] OverlapNormalRow)
    (L : ∀ a, OverlapNormalRow →+ ChartNormalFractions a) : Prop :=
  ∀ θ a, L a (N θ) =
    coherentLocalGysinOnQuotient (chartNormals a) (deRhamMap (chartCurveRestriction a) 3 θ)

private def chartRestrictionCondition
    (E : OverlapNormalRow →ₗ[GenericField] OverlapFractions)
    (L : ∀ a, OverlapNormalRow →+ ChartNormalFractions a)
    (T : ∀ a, ChartNormalFractions a →+ LocalizedOverlapFractions (chartDenominator a)) : Prop :=
  ∀ a x, overlapFractionLocalization (chartDenominator a) (E x) = T a (L a x)

private def chartFirstFractionCondition
    (T : ∀ a, ChartNormalFractions a →+ LocalizedOverlapFractions (chartDenominator a)) : Prop :=
  ∀ a (η : deRhamModule GenericField (SmoothIncidenceRing a) 3),
    T a (genFrac
      (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η (normalWedge (chartNormals a)))
      (chartNormals a)) =
    chartFirstTopFraction a (chartMonicLocalizationMap a ((chartMatrix a).det * chartTopCoord a
      (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η (normalWedge (chartNormals a)))))

private def complementRestrictionCondition
    (E : OverlapNormalRow →ₗ[GenericField] OverlapFractions)
    (T : ∀ g : S, coherentTwo sAmbientXL CW.toAmbient 6 (W g) →+
      LocalizedOverlapFractions g) : Prop :=
  ∀ g x, overlapFractionLocalization g (E x) =
    T g (coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap g) x)

set_option genInjectivity false in
set_option genSizeOf false in
/-- An independently specified curve Gysin and its coherent divisor lift.

The row realization and divisor comparison retain the global representative
identity. The chart fields are coherent restriction/enlargement laws, including
the ordered determinant rule on first fractions. The complement field factors
restriction through the actual coherent normal row on `W g`.

These are geometric input data, not a construction of the global curve Gysin.
In particular, none of the fields compares with `overlapTopFraction`.
-/
structure CoherentOverlapLiftData where
  hOff : Nonempty (FinAffineCover curveOverlapOff.toScheme)
  curveOverlapGysin3 : OverlapSource →ₗ[GenericField] CurveOverlapSupport hOff
  normalImage : OverlapSource →ₗ[GenericField] OverlapNormalRow
  normalToSupport : OverlapNormalRow →ₗ[GenericField] CurveOverlapSupport hOff
  curve_representative : curveRepresentativeCondition curveOverlapGysin3 normalImage normalToSupport
  divisorAndEnlarge : CurveOverlapSupport hOff →ₗ[GenericField] MonicOverlapSupport
  coherentEnlarge : OverlapNormalRow →ₗ[GenericField] OverlapFractions
  divisor_representative : divisorRepresentativeCondition divisorAndEnlarge normalToSupport coherentEnlarge
  chartNormal : ∀ a, OverlapNormalRow →+ ChartNormalFractions a
  chart_normal : chartNormalCondition normalImage chartNormal
  chartEnlarge : ∀ a, ChartNormalFractions a →+ LocalizedOverlapFractions (chartDenominator a)
  chart_restriction : chartRestrictionCondition coherentEnlarge chartNormal chartEnlarge
  chart_first_fraction : chartFirstFractionCondition chartEnlarge
  complementEnlarge : ∀ g : S,
    coherentTwo sAmbientXL CW.toAmbient 6 (W g) →+ LocalizedOverlapFractions g
  complement_restriction : complementRestrictionCondition coherentEnlarge complementEnlarge

/-- Coherent normal image followed by coherent divisor/enlargement descent. -/
def overlapCoherentImage (D : CoherentOverlapLiftData) :
    OverlapSource →ₗ[GenericField] OverlapFractions :=
  D.coherentEnlarge.comp D.normalImage

/-- The independent degree `3 → 9 → 11` geometric pushforward. -/
def overlapPushforward (D : CoherentOverlapLiftData) :
    OverlapSource →ₗ[GenericField] MonicOverlapSupport :=
  D.divisorAndEnlarge.comp D.curveOverlapGysin3

/-- Global representative comparison, retaining the negative four-normal cup unit. -/
theorem overlapPushforward_coherent (D : CoherentOverlapLiftData) (θ : OverlapSource) :
    overlapPushforward D θ =
      (localCupUnit : GenericField) • overlapFractionToSupport (overlapCoherentImage D θ) := by
  simpa only [overlapPushforward, overlapCoherentImage, LinearMap.comp_apply,
    D.curve_representative θ, localCupUnit_val, neg_one_smul] using
    D.divisor_representative (D.normalImage θ)

/-- The coherent chart restriction is the ordered four-normal determinant fraction. -/
theorem overlapCoherentImage_chart (D : CoherentOverlapLiftData) (θ : OverlapSource)
    (a : SmoothIncidenceChart) :
    overlapFractionLocalization (chartDenominator a) (overlapCoherentImage D θ) =
      overlapFractionLocalization (chartDenominator a) (overlapTopFraction θ) := by
  exact QcrGysinBTCoherentOverlapLift.overlapCoherentImage_chart_of_local_fourNormal
    (overlapCoherentImage D) θ a (fun η hη ↦
      (D.chart_restriction a (D.normalImage θ)).trans
        ((congrArg (D.chartEnlarge a)
          ((D.chart_normal θ a).trans (chart_coherent_transition a θ η hη).1)).trans
          (D.chart_first_fraction a η)))

/-- Off the actual curve the coherent normal row vanishes before de Rham quotienting. -/
theorem overlapCoherentImage_complement (D : CoherentOverlapLiftData) (θ : OverlapSource)
    (g : S) (hg : g ∈ overlapCurveIdeal) :
    overlapFractionLocalization g (overlapCoherentImage D θ) = 0 := by
  exact QcrGysinBTCoherentOverlapLift.overlapCoherentImage_complement_of_zero_off_curve
    (overlapCoherentImage D) θ g hg (AddMonoidHom.id _) Function.injective_id
    (fun h ↦ (D.complement_restriction g (D.normalImage θ)).trans
      ((congrArg (D.complementEnlarge g)
        (W_coherentTwo_eq_zero g h 6
          (coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap g) (D.normalImage θ)))).trans
        (map_zero (D.complementEnlarge g))))

/-- The independently constructed coherent image is forced by its restrictions. -/
theorem overlapCoherentImage_eq (D : CoherentOverlapLiftData) (θ : OverlapSource) :
    overlapCoherentImage D θ = overlapTopFraction θ := by
  exact (master_coherent_overlap_gluing θ (overlapCoherentImage D θ)
    (overlapCoherentImage_chart D θ) (overlapCoherentImage_complement D θ)).1

/-- The unit used by the coherent representative comparison is exactly negative one.
The supported normalization is `localFourNormalCupSupportClass_eq` in the frozen import. -/
theorem localCupUnit_eq_neg_one : (localCupUnit : GenericField) = -1 := localCupUnit_val

end QcrGysinBTOverlapDivisorBridge
