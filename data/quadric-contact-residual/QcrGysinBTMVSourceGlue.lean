import Proposal.QcrGysinBTMVImageClose
import Proposal.QcrGysinBTMVSourceClose

/-!
# Coherent fractions on the projection overlap

The two coordinate presentations and their ordered volumes agree. The full
module of top Čech fractions maps naturally to supported de Rham cohomology:
localization-face boundaries are killed before the positive connecting map.
The regular fraction is determined by principal restrictions on the smooth
charts and the curve complement, and its chart formula retains the ordered
four-normal determinant transition.

The module gluing argument is Astra's verified blueprint, Section 5. The
ordered-to-alternating comparison follows the construction in `PurityLocal`.
-/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinBT QcrGysinBTFinal QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTMVSource QcrGysinBTMVSourceClose QcrGysinBTNormalCup
open QcrGysinBTCoherentGysin QcrGysinBTCoherentGysinClose
open QcrGysinBTMonicFractions QcrGysinBTRegularNumerator QcrGysinBTRegularNumeratorEnd
open QcrGysinBinding QcrGysinBTFourNormal
open QcrHypersurfaceBridge (sX hX)
open QcrGysinClass (hAmbient hUC)
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement
attribute [local irreducible] supportedDivisorGysin incidenceSupportedCup ambientIncidenceClass
attribute [local irreducible] projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] curveToMonicSupportEnlarge monicMayerVietorisConnecting δ_MV
attribute [local irreducible] incidenceMonicSource forgetSupport_monicComplementEquiv
open QcrGysinBTRegularNumeratorSeal QcrGysinBTNumeratorBridge
open QcrGysinClassClosing QcrGysinBTMonicCover QcrGysinBTMVImage
namespace QcrGysinBTMVSourceGlue

/-- Both constructions use the same original-coordinate algebra map. -/
theorem overlapRingHom_eq :
    QcrGysinBTMVSourceClose.overlapRingHom =
      QcrGysinBTMVImageClose.overlapRingHom := by
  rfl

/-- Compatibility on the coefficient field. -/
theorem overlapRingHom_field (c : PfaffianField) :
    QcrGysinBTMVSourceClose.overlapRingHom
      (MvPolynomial.C (algebraMap PfaffianField R c)) =
    QcrGysinBTMVImageClose.overlapRingHom
      (MvPolynomial.C (algebraMap PfaffianField R c)) :=
  congrArg (fun f => f (MvPolynomial.C (algebraMap PfaffianField R c))) overlapRingHom_eq

/-- Compatibility on the invertible projection parameter. -/
theorem overlapRingHom_parameter :
    QcrGysinBTMVSourceClose.overlapRingHom
      (MvPolynomial.C (regularParameterUnit : R)) =
    QcrGysinBTMVImageClose.overlapRingHom
      (MvPolynomial.C (regularParameterUnit : R)) :=
  congrArg (fun f => f (MvPolynomial.C (regularParameterUnit : R))) overlapRingHom_eq

/-- Compatibility on each of the four spatial coordinates. -/
theorem overlapRingHom_X (k : Fin 4) :
    QcrGysinBTMVSourceClose.overlapRingHom (MvPolynomial.X k) =
    QcrGysinBTMVImageClose.overlapRingHom (MvPolynomial.X k) :=
  congrArg (fun f => f (MvPolynomial.X k)) overlapRingHom_eq

private theorem overlapKaehlerBasis_base (i : Fin 3) :
    overlapKaehlerBasis (Fin.castAdd 4 i) =
      KaehlerDifferential.map GenericField GenericField R S
        (KaehlerDifferential.map GenericField GenericField (Polynomial PfaffianField) R
          (polyKaehlerBasis i)) := by
  simp only [overlapKaehlerBasis, Module.Basis.reindex_apply,
    polynomialCotangentBasis_apply, polynomialCotangentVectors,
    regularKaehlerBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]
  rw [show (finSumFinEquiv.symm (Fin.castAdd 4 i) : Fin 3 ⊕ Fin 4) =
    Sum.inl i from finSumFinEquiv_symm_apply_castAdd i]
  rfl

private theorem overlapKaehlerBasis_spatial (i : Fin 4) :
    overlapKaehlerBasis (Fin.natAdd 3 i) =
      KaehlerDifferential.D GenericField S (MvPolynomial.X i) := by
  simp only [overlapKaehlerBasis, Module.Basis.reindex_apply,
    polynomialCotangentBasis_apply, polynomialCotangentVectors,
    ]
  rw [show (finSumFinEquiv.symm (Fin.natAdd 3 i) : Fin 3 ⊕ Fin 4) =
    Sum.inr i from finSumFinEquiv_symm_apply_natAdd i]
  rfl

private theorem overlapBasis_field (i : Fin 2) :
    kaehlerMap QcrGysinBTMVImageClose.overlapRingHom
      (overlapKaehlerBasis (Fin.castAdd 5 i)) =
    kaehlerMap QcrGysinBTMVImageClose.overlapFieldHom (pfaffianKaehlerBasis i) := by
  rw [show Fin.castAdd 5 i = Fin.castAdd 4 (Fin.castAdd 1 i) from rfl,
    overlapKaehlerBasis_base]
  simp only [polyKaehlerBasis, Module.Basis.coe_mk, polyKaehlerGens, Fin.append_left]
  rw [pfaffianKaehlerBasis_apply, KaehlerDifferential.map_D,
    KaehlerDifferential.map_D, KaehlerDifferential.map_D, kaehlerMap_D, kaehlerMap_D]
  congr 1
  exact QcrGysinBTMVImageClose.overlapRingHom_field _

private theorem overlapBasis_parameter :
    kaehlerMap QcrGysinBTMVImageClose.overlapRingHom (overlapKaehlerBasis 2) =
      KaehlerDifferential.D GenericField _
        (QcrGysinBTMVImageClose.overlapChartPolynomial (MvPolynomial.X 0)) := by
  rw [show (2 : Fin 7) = Fin.castAdd 4 (2 : Fin 3) from rfl,
    overlapKaehlerBasis_base]
  have hb : polyKaehlerBasis (Fin.natAdd 2 (0 : Fin 1)) =
      KaehlerDifferential.D GenericField (Polynomial PfaffianField) Polynomial.X := by
    simp only [polyKaehlerBasis, Module.Basis.coe_mk, polyKaehlerGens, Fin.append_right]
  rw [show polyKaehlerBasis (2 : Fin 3) = _ from hb]
  rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, kaehlerMap_D]
  congr 1
  exact QcrGysinBTMVImageClose.overlapRingHom_parameter

attribute [local irreducible] Sec Sec.commRing Sec.algebra overlapKaehlerBasis
attribute [local irreducible] QcrGysinBTMVSourceClose.overlapRingHom
attribute [local irreducible] QcrGysinBTMVImageClose.overlapRingHom
attribute [local irreducible] QcrGysinBTMVImageClose.overlapFieldHom
attribute [local irreducible] QcrGysinBTMVImageClose.overlapChartPolynomial

private theorem overlapBasis_spatial (i : Fin 4) :
    kaehlerMap QcrGysinBTMVImageClose.overlapRingHom
      (overlapKaehlerBasis (Fin.natAdd 3 i)) =
      KaehlerDifferential.D GenericField _
        (QcrGysinBTMVImageClose.overlapChartPolynomial (MvPolynomial.X i.succ)) := by
  rw [overlapKaehlerBasis_spatial, kaehlerMap_D,
    QcrGysinBTMVImageClose.overlapRingHom_X]

private theorem overlapBasis_chart (i : Fin 5) :
    kaehlerMap QcrGysinBTMVImageClose.overlapRingHom
      (overlapKaehlerBasis (Fin.natAdd 2 i)) =
      KaehlerDifferential.D GenericField _
        (QcrGysinBTMVImageClose.overlapChartPolynomial (MvPolynomial.X i)) := by
  refine Fin.cases overlapBasis_parameter (fun k => ?_) i
  have hk : Fin.natAdd 2 k.succ = Fin.natAdd 3 k := by
    apply Fin.ext
    simp only [Fin.val_natAdd, Fin.val_succ]
    omega
  rw [hk]
  exact overlapBasis_spatial k

/-- The two explicit seven-forms have exactly the same orientation. -/
theorem overlapVolumeSection_eq :
    QcrGysinBTMVSourceClose.overlapVolumeSection =
      QcrGysinBTMVImageClose.overlapBaseVolume := by
  unfold QcrGysinBTMVSourceClose.overlapVolumeSection overlapVolume
  rw [overlapRingHom_eq, deRhamMap_iota]
  unfold QcrGysinBTMVImageClose.overlapBaseVolume
  rw [show canonicalPfaffianTwoForm =
    exteriorPower.ιMulti PfaffianField 2 pfaffianKaehlerBasis from by
      simp only [canonicalPfaffianTwoForm, pfaffianTopForm_eq, ← pfaffianKaehlerBasis_apply],
    deRhamMap_iota, deRhamWedge_ιMulti]
  congr 1
  funext i
  refine Fin.addCases (m := 2) (n := 5) ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    exact overlapBasis_field j
  · intro j
    rw [Fin.append_right]
    exact overlapBasis_chart j

attribute [local irreducible] deRhamWedge normalWedge
attribute [local irreducible] QcrGysinBTMVImageClose.overlapBaseVolume
attribute [local irreducible] QcrGysinBTMVSourceClose.overlapVolumeSection

/-- The orientation comparison unit, computed from the ordered bases. -/
def volumeOrientationUnit : GenericFieldˣ := 1

/-- Orientation compatibility, with the explicitly computed unit. -/
theorem overlapVolumeSection_orientation :
    QcrGysinBTMVSourceClose.overlapVolumeSection =
      (volumeOrientationUnit : GenericField) • QcrGysinBTMVImageClose.overlapBaseVolume := by
  simpa only [volumeOrientationUnit, Units.val_one, one_smul] using overlapVolumeSection_eq

theorem module_eq_of_power_local (A M : Type*) [CommRing A]
    [AddCommGroup M] [Module A M] (s : Set A) (hs : Ideal.span s = ⊤)
    (x y : M) (hloc : ∀ a ∈ s, ∃ n : ℕ, a ^ n • x = a ^ n • y) :
    x = y := by
  let I : Ideal A := Module.eqIdeal A x y
  have hle : Ideal.span s ≤ I.radical :=
    Ideal.span_le.mpr (fun a ha ↦ Ideal.mem_radical_iff.mpr (hloc a ha))
  have h1 : (1 : A) ∈ I.radical := hle (hs ▸ Submodule.mem_top)
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1
  change (1 : A) ^ n • x = (1 : A) ^ n • y at hn
  simpa only [one_pow, one_smul] using hn
theorem module_eq_of_principal_localizations (A M : Type*) [CommRing A]
    [AddCommGroup M] [Module A M] (s : Set A) (hs : Ideal.span s = ⊤)
    (x y : M)
    (hloc : ∀ a : s,
      LocalizedModule.mkLinearMap (Submonoid.powers a.val) M x =
      LocalizedModule.mkLinearMap (Submonoid.powers a.val) M y) : x = y := by
  apply module_eq_of_power_local A M s hs x y
  intro a ha
  obtain ⟨b, hb⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers a) M)).mp (hloc ⟨a, ha⟩)
  obtain ⟨n, hn⟩ := b.property
  exact ⟨n, by simpa only [Submonoid.smul_def, ← hn] using hb⟩

theorem overlap_chart_cover_span :
    Ideal.span (Set.range chartDenominator ∪ (overlapCurveIdeal : Set S)) = ⊤ := by
  simpa only [Ideal.span_union, Ideal.span_eq] using overlapChartDenominators_cover

attribute [local irreducible] m_R regularNumerator chartDenominator overlapCurveIdeal
attribute [local irreducible] QcrGysinBTMVImageClose.monicOverlapFractionClass
attribute [local irreducible] fractionBoundaries overlapVolume overlapVolumeMap
attribute [local irreducible] overlapTopFraction overlapScalarFraction
attribute [local irreducible] QcrGysinBTMVSource.regularNormalForm

/-- The coherent overlap module, before quotienting by de Rham boundaries. -/
abbrev OverlapFractions := GenFrac (deRhamModule GenericField S 7) (mPoly m_R)

/-- Principal restriction of coherent overlap fractions. -/
def overlapFractionLocalization (g : S) :
    OverlapFractions →ₗ[S] LocalizedModule (Submonoid.powers g) OverlapFractions :=
  LocalizedModule.mkLinearMap (Submonoid.powers g) OverlapFractions

/-- The entire curve ideal annihilates the coherent top-form fraction. -/
theorem overlapTopFraction_annihilated (g : S) (hg : g ∈ overlapCurveIdeal)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    g • overlapTopFraction θ = 0 := by
  unfold overlapTopFraction
  exact ((mapNumerator (mPoly m_R) overlapVolumeMap).map_smul g
    (overlapScalarFraction θ)).symm.trans
      ((congrArg (mapNumerator (mPoly m_R) overlapVolumeMap)
        (overlapScalarFraction_annihilated g hg θ)).trans (map_zero _))

private theorem module_localization_zero_of_smul_zero
    (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]
    (g : A) (x : M) (hx : g • x = 0) :
    LocalizedModule.mkLinearMap (Submonoid.powers g) M x = 0 := by
  have h : LocalizedModule.mkLinearMap (Submonoid.powers g) M x =
      LocalizedModule.mkLinearMap (Submonoid.powers g) M 0 :=
    (IsLocalizedModule.eq_iff_exists (Submonoid.powers g)
      (LocalizedModule.mkLinearMap (Submonoid.powers g) M)).mpr
        ⟨⟨g, Submonoid.mem_powers g⟩, by simpa only [Submonoid.smul_def, smul_zero] using hx⟩
  exact h.trans (map_zero _)

/-- Coherent vanishing on every principal open in the curve complement. -/
theorem overlapTopFraction_localization_zero (g : S) (hg : g ∈ overlapCurveIdeal)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    overlapFractionLocalization g (overlapTopFraction θ) = 0 :=
  module_localization_zero_of_smul_zero S OverlapFractions g _
    (overlapTopFraction_annihilated g hg θ)

/-- Smooth-chart agreement and coherent zero on the curve complement determine
an arbitrary coherent fraction, including fractions with higher poles. -/
theorem coherent_overlap_gluing
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (x : OverlapFractions)
    (hchart : ∀ a : SmoothIncidenceChart,
      overlapFractionLocalization (chartDenominator a) x =
        overlapFractionLocalization (chartDenominator a) (overlapTopFraction θ))
    (hcomp : ∀ g : S, g ∈ overlapCurveIdeal → overlapFractionLocalization g x = 0) :
    x = overlapTopFraction θ := by
  apply module_eq_of_principal_localizations S OverlapFractions
    (Set.range chartDenominator ∪ (overlapCurveIdeal : Set S)) overlap_chart_cover_span
  rintro ⟨g, (⟨a, rfl⟩ | hg)⟩
  · exact hchart a
  · exact (hcomp g hg).trans (overlapTopFraction_localization_zero g hg θ).symm

section OrderedComparison

attribute [local semireducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] deRhamMap

open scoped TensorProduct
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
variable (φ : A →ₐ[K] Sec s ⊤) {c : ℕ} (f : Fin c → A)

private theorem principal_section_unit {U : X.Opens} (a : Sec s ⊤)
    (hU : U ≤ X.basicOpen (secToΓ s ⊤ a)) :
    IsUnit (secRes s (le_top : U ≤ ⊤) a) := by
  have hu : IsUnit (secRes s (X.basicOpen_le (secToΓ s ⊤ a)) a) :=
    X.toRingedSpace.isUnit_res_basicOpen (secToΓ s ⊤ a)
  have h := hu.map (secRes s hU).toRingHom
  change IsUnit (secRes s hU (secRes s (X.basicOpen_le _) a)) at h
  rw [← AlgHom.comp_apply, secRes_comp] at h
  exact h

attribute [local irreducible] Sec Sec.commRing Sec.algebra opensInter

/-- Evaluate a principal localization on its corresponding geometric intersection. -/
private def orderedSectionMap {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    LocSub A f (ordFinset α) →ₐ[K]
      Sec s (opensInter (basicOpenFam s (φ ∘ f)) α) :=
  IsLocalization.Away.liftAlgHom (prodSub f (ordFinset α))
    (f := (secRes s le_top).comp φ) (by
      change IsUnit (((secRes s le_top).comp φ) (∏ j ∈ ordFinset α, f j))
      rw [map_prod]
      apply IsUnit.prod_iff.mpr
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact principal_section_unit s (φ (f (α i)))
        (opensInter_le (basicOpenFam s (φ ∘ f)) α i))

private theorem orderedSectionMap_algebraMap {q : ℕ}
    (α : Fin (q + 1) ↪o Fin c) (a : A) :
    orderedSectionMap s φ f α (algebraMap A _ a) = secRes s le_top (φ a) :=
  by
    simp only [orderedSectionMap, IsLocalization.Away.coe_liftAlgHom,
      IsLocalization.Away.lift_eq]
    rfl

private theorem orderedSectionMap_face {q : ℕ} (α : Fin (q + 2) ↪o Fin c)
    (i : Fin (q + 2)) :
    (secRes s (opensInter_le_face (basicOpenFam s (φ ∘ f)) α i)).comp
      (orderedSectionMap s φ f (ordFace i α)) =
    (orderedSectionMap s φ f α).comp
      (locSubMapK (K := K) f (ordFinset_ordFace_subset i α)) := by
  apply AlgHom.ext
  apply RingHom.congr_fun
  apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub f (ordFinset (ordFace i α))))
  ext a
  change secRes s (opensInter_le_face (basicOpenFam s (φ ∘ f)) α i)
      (orderedSectionMap s φ f (ordFace i α) (algebraMap A _ a)) =
    orderedSectionMap s φ f α
      (locSubMap f (ordFinset_ordFace_subset i α) (algebraMap A _ a))
  rw [orderedSectionMap_algebraMap, locSubMap_algebraMap, orderedSectionMap_algebraMap]
  change secRes s (opensInter_le_face (basicOpenFam s (φ ∘ f)) α i)
    (secRes s le_top (φ a)) = secRes s le_top (φ a)
  rw [← AlgHom.comp_apply, secRes_comp]

attribute [local irreducible] orderedSectionMap

private def rawOrderedCechLinear (p q : ℕ) :
    algCechDeRhamObj K f p (q + 1) →ₗ[K] cechObj s (basicOpenFam s (φ ∘ f)) p q :=
  LinearMap.pi fun γ =>
    if hγ : StrictMono γ then
      (deRhamMap (orderedSectionMap s φ f (OrderEmbedding.ofStrictMono γ hγ)) p).comp
        (LinearMap.proj (OrderEmbedding.ofStrictMono γ hγ))
    else 0

private theorem rawOrderedCech_ord {p q : ℕ}
    (g : algCechDeRhamObj K f p (q + 1)) (α : Fin (q + 1) ↪o Fin c) :
    rawOrderedCechLinear s φ f p q g α =
      deRhamMap (orderedSectionMap s φ f α) p (g α) := by
  change ((if hγ : StrictMono (α : Fin (q + 1) → Fin c) then
    (deRhamMap (orderedSectionMap s φ f (OrderEmbedding.ofStrictMono α hγ)) p).comp
      (LinearMap.proj (OrderEmbedding.ofStrictMono α hγ)) else 0) :
      algCechDeRhamObj K f p (q + 1) →ₗ[K]
        deRhamSec s (opensInter (basicOpenFam s (φ ∘ f)) α) p) g = _
  exact congrArg
    (fun L : algCechDeRhamObj K f p (q + 1) →ₗ[K]
      deRhamSec s (opensInter (basicOpenFam s (φ ∘ f)) α) p => L g)
    (dite_eq_left α.strictMono)

private theorem rawOrderedCech_nonmono {p q : ℕ}
    (g : algCechDeRhamObj K f p (q + 1)) (γ : Fin (q + 1) → Fin c)
    (hγ : ¬ StrictMono γ) : rawOrderedCechLinear s φ f p q g γ = 0 := by
  change ((if h : StrictMono γ then
    (deRhamMap (orderedSectionMap s φ f (OrderEmbedding.ofStrictMono γ h)) p).comp
      (LinearMap.proj (OrderEmbedding.ofStrictMono γ h)) else 0) :
      algCechDeRhamObj K f p (q + 1) →ₗ[K]
        deRhamSec s (opensInter (basicOpenFam s (φ ∘ f)) γ) p) g = 0
  exact congrArg
    (fun L : algCechDeRhamObj K f p (q + 1) →ₗ[K]
      deRhamSec s (opensInter (basicOpenFam s (φ ∘ f)) γ) p => L g)
    (dite_eq_right hγ)

variable [CharZero K]

private def orderedCechRawLinear (p q : ℕ) :
    algCechDeRhamObj K f p (q + 1) →ₗ[K] cechObj s (basicOpenFam s (φ ∘ f)) p q :=
  ((q + 1).factorial : K) •
    (cechAltProj s (basicOpenFam s (φ ∘ f)) p q).comp (rawOrderedCechLinear s φ f p q)

private def orderedCech (p q : ℕ) (g : algCechDeRhamObj K f p (q + 1)) :
    cechObj s (basicOpenFam s (φ ∘ f)) p q := orderedCechRawLinear s φ f p q g

private def orderedCechLinear (p q : ℕ) :
    algCechDeRhamObj K f p (q + 1) →ₗ[K] cechObj s (basicOpenFam s (φ ∘ f)) p q where
  toFun := orderedCech s φ f p q
  map_add' := (orderedCechRawLinear s φ f p q).map_add
  map_smul' := (orderedCechRawLinear s φ f p q).map_smul

attribute [local irreducible] orderedCech

private theorem orderedCech_isAlt (p q : ℕ) (g : algCechDeRhamObj K f p (q + 1)) :
    IsAltCech s (basicOpenFam s (φ ∘ f)) (orderedCech s φ f p q g) := by
  unfold orderedCech orderedCechRawLinear
  exact (cechAltSubmodule s _ p q).smul_mem _ (cechAltProj_isAlt s _ p q _)

private theorem orderedCech_ord {p q : ℕ} (g : algCechDeRhamObj K f p (q + 1))
    (α : Fin (q + 1) ↪o Fin c) :
    orderedCech s φ f p q g α = deRhamMap (orderedSectionMap s φ f α) p (g α) := by
  unfold orderedCech orderedCechRawLinear
  change ((q + 1).factorial : K) • (((q + 1).factorial : K)⁻¹ •
    ∑ τ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign τ : ℤ) •
      deRhamSecRes s (le_of_eq (opensInter_comp_perm (basicOpenFam s (φ ∘ f)) α τ).symm) p
        (rawOrderedCechLinear s φ f p q g (α ∘ τ))) = _
  rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (q + 1)))]
  · simp only [map_one, Units.val_one, one_zsmul]
    change deRhamSecRes s (le_refl (opensInter (basicOpenFam s (φ ∘ f)) α)) p
      (rawOrderedCechLinear s φ f p q g α) = _
    exact (LinearMap.congr_fun
      (deRhamSecRes_id s (opensInter (basicOpenFam s (φ ∘ f)) α) p)
        (rawOrderedCechLinear s φ f p q g α)).trans (rawOrderedCech_ord s φ f g α)
  · intro τ _ hτ
    have hn : ¬ StrictMono ((α : Fin (q + 1) → Fin c) ∘ τ) := by
      intro h
      have hm : StrictMono (τ : Fin (q + 1) → Fin (q + 1)) :=
        fun _ _ hij => α.lt_iff_lt.mp (h hij)
      have he := ordEmb_fin_self_eq_refl (OrderEmbedding.ofStrictMono τ hm)
      apply hτ
      exact Equiv.ext fun i => congrArg (fun e : Fin (q + 1) ↪o Fin (q + 1) => e i) he
    have hz := rawOrderedCech_nonmono s φ f (p := p) (q := q) g (α ∘ τ) hn
    exact (congrArg
      (fun η : deRhamSec s (opensInter (basicOpenFam s (φ ∘ f)) (α ∘ τ)) p =>
        (Equiv.Perm.sign τ : ℤ) • deRhamSecRes s
          (le_of_eq (opensInter_comp_perm (basicOpenFam s (φ ∘ f)) α τ).symm) p η)
      hz).trans (by simp only [map_zero, smul_zero])
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem cechDiff_isAlt {p q : ℕ} {a : cechObj s (basicOpenFam s (φ ∘ f)) p q}
    (ha : IsAltCech s _ a) :
    IsAltCech s _ (cechDiff s (basicOpenFam s (φ ∘ f)) p q a) := by
  have h := LinearMap.congr_fun
    (cechAltProj_comm_cechDiff s (basicOpenFam s (φ ∘ f)) p q) a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cechAltProj_of_isAlt s _ p q a ha] at h
  exact h ▸ cechAltProj_isAlt s _ p (q + 1) _

private theorem orderedCech_diff_at (p q : ℕ) (g : algCechDeRhamObj K f p (q + 1))
    (α : Fin (q + 2) ↪o Fin c) :
    orderedCech s φ f p (q + 1) (algCechDeRhamDV (K := K) f p (q + 1) g) α =
      cechDiff s (basicOpenFam s (φ ∘ f)) p q (orderedCech s φ f p q g) α := by
  refine (orderedCech_ord s φ f (p := p) (q := q + 1)
    (algCechDeRhamDV (K := K) f p (q + 1) g) α).trans ?_
  change deRhamMap (orderedSectionMap s φ f α) p
    (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
      deRhamMap (locSubMapK (K := K) f (ordFinset_ordFace_subset i α)) p
        (g (ordFace i α))) =
    ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
      deRhamSecRes s (opensInter_le_face (basicOpenFam s (φ ∘ f)) α i) p
        (orderedCech s φ f p q g (ordFace i α))
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl (fun i _ => ?_))
  rw [map_zsmul, orderedCech_ord (p := p) (q := q)]
  apply congrArg (fun ω => (-1 : ℤ) ^ i.val • ω)
  change deRhamMap (orderedSectionMap s φ f α) p
      (deRhamMap (locSubMapK (K := K) f (ordFinset_ordFace_subset i α)) p
        (g (ordFace i α))) =
    deRhamMap (secRes s (opensInter_le_face (basicOpenFam s (φ ∘ f)) α i)) p
      (deRhamMap (orderedSectionMap s φ f (ordFace i α)) p (g (ordFace i α)))
  exact (deRhamMap_comp_apply _ _ p _).symm.trans
    ((congrArg (fun ψ => deRhamMap ψ p (g (ordFace i α)))
      (orderedSectionMap_face s φ f α i).symm).trans (deRhamMap_comp_apply _ _ p _))

private theorem orderedCech_diff (t : Fin 4 → A) (p : ℕ)
    (g : algCechDeRhamObj K t p 3) :
    orderedCech s φ t p 3 (algCechDeRhamDV (K := K) t p 3 g) =
      cechDiff s (basicOpenFam s (φ ∘ t)) p 2 (orderedCech s φ t p 2 g) := by
  apply IsAltCech.ext_top s (basicOpenFam s (φ ∘ t))
    (orderedCech_isAlt s φ t p 3 _)
    (cechDiff_isAlt s φ t (orderedCech_isAlt s φ t p 2 g))
  exact orderedCech_diff_at s φ t p 2 g (ordRefl 4)

end OrderedComparison

attribute [local irreducible] deRhamMap familyCechPullback
attribute [local irreducible] orderedSectionMap orderedCech
section FirstPowerComparison

attribute [local irreducible] opensInter

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K))

private theorem firstPower_isAlt {p q : ℕ} (f : Fin (q + 1) → Sec s ⊤)
    (ω : deRhamSec s ⊤ p) : IsAltCech s (basicOpenFam s f) (firstPowerCechCochain s f ω) := by
  classical
  refine ⟨?_, ?_⟩
  · intro α hα
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hα
    have hd : ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)).submatrix α id).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext k; exact congrArg (fun a => (1 :
        Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)) a k) hij)
    change (secRes s le_top _ * ∏ i, Ring.inverse (secRes s le_top (f (α i)))) •
      deRhamSecRes s le_top p ω = 0
    rw [hd, map_zero, zero_mul, zero_smul]
  · intro α τ
    have hd : ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)).submatrix
        (α ∘ τ) id).det =
      (Equiv.Perm.sign τ : ℤ) *
        ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)).submatrix α id).det :=
      Matrix.det_permute τ
        ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)).submatrix α id)
    change (secRes s le_top _ * ∏ i, Ring.inverse (secRes s le_top (f (α (τ i))))) •
        deRhamSecRes s le_top p ω =
      (Equiv.Perm.sign τ : ℤ) • deRhamSecRes s
        (le_of_eq (opensInter_comp_perm (basicOpenFam s f) α τ)) p
        ((secRes s le_top _ * ∏ i, Ring.inverse (secRes s le_top (f (α i)))) •
          deRhamSecRes s le_top p ω)
    rw [deRhamSecRes_smul, deRhamSecRes_comp_apply]
    rw [← Int.cast_smul_eq_zsmul (Sec s (opensInter (basicOpenFam s f) (α ∘ τ))),
      ← mul_smul]
    apply congrArg (fun a : Sec s (opensInter (basicOpenFam s f) (α ∘ τ)) =>
      a • deRhamSecRes s le_top p ω)
    rw [map_mul, map_prod]
    simp_rw [(principal_section_unit s (f (α _))
      (opensInter_le (basicOpenFam s f) α _)).map_ringInverse (secRes s _),
      ← AlgHom.comp_apply, secRes_comp]
    rw [hd, map_mul, map_intCast]
    have hp := Equiv.prod_comp τ (fun i : Fin (q + 1) =>
      Ring.inverse (secRes s
        (le_top : opensInter (basicOpenFam s f) (α ∘ τ) ≤ ⊤) (f (α i))))
    rw [hp]
    rw [mul_assoc]

private theorem firstPower_id {p q : ℕ} (f : Fin (q + 1) → Sec s ⊤)
    (ω : deRhamSec s ⊤ p) :
    firstPowerCechCochain s f ω id =
      (∏ i, Ring.inverse (secRes s
        (le_top : opensInter (basicOpenFam s f) id ≤ ⊤) (f i))) •
          deRhamSecRes s le_top p ω := by
  have hd : ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)).submatrix id id).det = 1 := by
    rw [Matrix.submatrix_id_id, Matrix.det_one]
  change (secRes s le_top _ * ∏ i, Ring.inverse (secRes s le_top (f i))) •
    deRhamSecRes s le_top p ω = _
  apply congrArg (fun a : Sec s (opensInter (basicOpenFam s f) id) =>
    a • deRhamSecRes s le_top p ω)
  have h1 : secRes s (le_top : opensInter (basicOpenFam s f) id ≤ ⊤)
      (1 : Sec s ⊤) = 1 := map_one (secRes s _)
  rw [hd, h1, one_mul]

end FirstPowerComparison

section PureClasses

attribute [local semireducible] cechDeRhamComplex cechDeRhamBicomplex

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X) (p q : ℕ)

private def totalSingleLinear (B : KBicomplex K) (p q : ℕ) :
    B.obj p q →ₗ[K] B.totObj (p + q) where
  toFun := B.totSingle rfl
  map_add' a b := by
    funext i j h
    change B.totSingle rfl (a + b) i j h =
      B.totSingle rfl a i j h + B.totSingle rfl b i j h
    by_cases hi : i = p
    · subst i
      have hj : j = q := by have := h.down; omega
      subst j
      simp only [KBicomplex.totSingle, ↓reduceDIte]
    · simp only [KBicomplex.totSingle, hi, ↓reduceDIte, add_zero]
  map_smul' r a := by
    funext i j h
    change B.totSingle rfl (r • a) i j h = r • B.totSingle rfl a i j h
    by_cases hi : i = p
    · subst i
      have hj : j = q := by have := h.down; omega
      subst j
      simp only [KBicomplex.totSingle, ↓reduceDIte]
    · simp only [KBicomplex.totSingle, hi, ↓reduceDIte, smul_zero]

variable {P : Type} [AddCommGroup P] [Module K P]

private def pureCechClassLinear (u : P →ₗ[K] cechObj s V.open_ p q)
    (hδ : ∀ x, cechDiff s V.open_ p q (u x) = 0)
    (hd : ∀ x, cechDeRhamDH s V p q (u x) = 0) :
    P →ₗ[K] (cechDeRhamComplex s V).H (Int.ofNat (p + q)) :=
  ((cechDeRhamComplex s V).boundariesInCycles _).mkQ.comp
    (((totalSingleLinear (cechDeRhamBicomplex s V) p q).comp u).codRestrict
      ((cechDeRhamComplex s V).cycles _) (fun x =>
        (cechDeRhamBicomplex s V).totSingle_closed (p₀ := p) (q₀ := q)
          rfl (u x) (hd x) (hδ x)))

end PureClasses
private theorem tensor_addHom_ext {A M N P : Type} [CommSemiring A]
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [Module A M] [Module A N]
    (F G : TensorProduct A M N →+ P)
    (h : ∀ m n, F (m ⊗ₜ[A] n) = G (m ⊗ₜ[A] n)) : F = G := by
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul m n => exact h m n
  | add x y hx hy => rw [map_add, map_add, hx, hy]

section FractionForms

open scoped TensorProduct
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {c : ℕ} (f : Fin c → A)

private instance localization_formallyEtale (J : Finset (Fin c)) :
    Algebra.FormallyEtale A (LocSub A f J) :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (prodSub f J))

private def fractionForm (p : ℕ) :
    Localization.Away (∏ i, f i) ⊗[A] deRhamModule K A p →ₗ[K]
      deRhamModule K (LocFull A f) p :=
  (deRhamModuleBaseChange K A (LocFull A f) p).toLinearMap.restrictScalars K

private theorem fractionForm_face (p : ℕ) (i : Fin c)
    (y : Localization.Away (faceProduct f i) ⊗[A] deRhamModule K A p) :
    fractionForm f p (dropFace f i y) =
      deRhamMap (locSubMapK (K := K) f (Finset.subset_univ (Finset.univ.erase i))) p
        (deRhamModuleBaseChange K A (LocSub A f (Finset.univ.erase i)) p y) := by
  let F := ((fractionForm f p).comp ((dropFace (T := deRhamModule K A p) f i).restrictScalars K)).toAddMonoidHom
  let G := ((deRhamMap (locSubMapK (K := K) f
    (Finset.subset_univ (Finset.univ.erase i))) p).comp
      ((deRhamModuleBaseChange K A (LocSub A f (Finset.univ.erase i)) p).toLinearMap.restrictScalars K)).toAddMonoidHom
  apply DFunLike.congr_fun (tensor_addHom_ext F G ?_) y
  intro r ω
  change deRhamModuleBaseChange K A (LocFull A f) p
    ((faceLocalization f i r) ⊗ₜ[A] ω) =
      deRhamMap (locSubMapK (K := K) f
        (Finset.subset_univ (Finset.univ.erase i))) p
          (deRhamModuleBaseChange K A (LocSub A f (Finset.univ.erase i)) p (r ⊗ₜ[A] ω))
  erw [deRhamModuleBaseChange_tmul, deRhamModuleBaseChange_tmul]
  erw [deRhamMap_smul, ← deRhamMap_comp_apply]
  congr 1
  apply congrArg (fun ψ => deRhamMap ψ p ω)
  ext a
  exact ((locSubMap f (Finset.subset_univ (Finset.univ.erase i))).commutes a).symm

private theorem fractionForm_boundaries (p : ℕ) :
    (fractionBoundaries (deRhamModule K A p) f).restrictScalars K ≤
      (localDeRhamSub K A f p).comap (fractionForm f p) := by
  unfold fractionBoundaries
  rw [Submodule.restrictScalars_iSup]
  apply iSup_le
  intro i y hy
  obtain ⟨z, rfl⟩ := hy
  change fractionForm f p (dropFace f i z) ∈ localDeRhamSub K A f p
  rw [fractionForm_face]
  exact (le_iSup (fun j : Fin c => LinearMap.range
    (deRhamMap (locSubMapK (K := K) f
      (Finset.subset_univ (Finset.univ.erase j))) p)) i) ⟨_, rfl⟩

private theorem univ_subset_top_order (α : Fin c ↪o Fin c) :
    Finset.univ ⊆ ordFinset α := by
  rw [ordEmb_fin_self_eq_refl α, ordFinset_refl]

private def fullFormCechLift (p : ℕ) :
    deRhamModule K (LocFull A f) p →ₗ[K] algCechDeRhamObj K f p c where
  toFun ω α := deRhamMap (locSubMapK (K := K) f (univ_subset_top_order α)) p ω
  map_add' a b := by funext α; exact map_add _ _ _
  map_smul' r a := by funext α; exact map_smul _ _ _

private theorem fullFormCechLift_eval (p : ℕ) (ω : deRhamModule K (LocFull A f) p) :
    algCechDeRhamTopEval (K := K) f p (fullFormCechLift f p ω) = ω := by
  change deRhamMap (locSubMapK (K := K) f (Finset.subset_univ _)) p
    (deRhamMap (locSubMapK (K := K) f (univ_subset_top_order (ordRefl c))) p ω) = ω
  rw [← deRhamMap_comp_apply]
  have he : (locSubMapK (K := K) f (Finset.subset_univ _)).comp
      (locSubMapK (K := K) f (univ_subset_top_order (ordRefl c))) = AlgHom.id K _ := by
    apply IsLocalization.algHom_ext (Submonoid.powers (prodSub f Finset.univ))
    ext a
    change locSubMap f (Finset.subset_univ _)
      (locSubMap f (univ_subset_top_order (ordRefl c)) (algebraMap A _ a)) =
      algebraMap A _ a
    rw [locSubMap_algebraMap, locSubMap_algebraMap]
  rw [he, deRhamMap_id]
  rfl

end FractionForms

section SupportedComparison

attribute [local irreducible] opensInter

open scoped TensorProduct
variable {K A : Type} [Field K] [CharZero K] [CommRing A] [Algebra K A]
variable {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) (φ : A →ₐ[K] Sec s ⊤)
variable (f : Fin 4 → A) (hTop : IsAffineOpen (⊤ : X.Opens))
variable (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U 8))

omit [X.IsSeparated] in
private theorem orderedTop_closed (g : algCechDeRhamObj K f 7 4) :
    cechDiff s (basicOpenFam s (φ ∘ f)) 7 3 (orderedCech s φ f 7 3 g) = 0 := by
  have h := cechDiff_isAlt s φ f (orderedCech_isAlt s φ f 7 3 g)
  funext α
  apply h.1 α
  intro hinj
  have hcard := Fintype.card_le_of_injective α hinj
  norm_num at hcard

private def orderedTopClosed (g : algCechDeRhamObj K f 7 4) :
    ClosedCech ((basicOpenSup s (φ ∘ f)).ι ≫ s)
      (basicOpenCover s hTop (φ ∘ f)) 7 3 :=
  familyClosedCechPullback rfl (basicOpenFam s (φ ∘ f))
    (basicOpenCover s hTop (φ ∘ f)) id (fun _ => le_rfl)
    (orderedCech s φ f 7 3 g) (orderedTop_closed s φ f g)
    (affineFamily_deRham_closed s hTopZero (basicOpenFam s (φ ∘ f))
      (fun _i => hTop.basicOpen _) (orderedCech s φ f 7 3 g))

private def orderedTopClassLinear
    (hF : Nonempty (FinAffineCover (basicOpenSup s (φ ∘ f)).toScheme)) :
    algCechDeRhamObj K f 7 4 →ₗ[K]
      H_dR ((basicOpenSup s (φ ∘ f)).ι ≫ s) hF 10 :=
  (H_dR_equiv _ hF (basicOpenCover s hTop (φ ∘ f)) 10).toLinearMap.comp
    (pureCechClassLinear _ (basicOpenCover s hTop (φ ∘ f)) 7 3
      ((familyCechPullback rfl (basicOpenFam s (φ ∘ f))
        (basicOpenCover s hTop (φ ∘ f)).open_ id (fun _ => le_rfl) 7 3).comp
          (orderedCechLinear s φ f 7 3))
      (fun g => (orderedTopClosed s φ f hTop hTopZero g).cech_closed)
      (fun g => (orderedTopClosed s φ f hTop hTopZero g).deRham_closed))

private theorem orderedTopClassLinear_boundary
    (hF : Nonempty (FinAffineCover (basicOpenSup s (φ ∘ f)).toScheme))
    (g : algCechDeRhamObj K f 7 4)
    (hg : algCechDeRhamTopEval (K := K) f 7 g ∈ localDeRhamSub K A f 7) :
    orderedTopClassLinear s φ f hTop hTopZero hF g = 0 := by
  obtain ⟨b, hb⟩ := (algCechDeRhamTopEval_mem_localDeRhamSub_iff f 7 g).mp hg
  have hδ : cechDiff s (basicOpenFam s (φ ∘ f)) 7 2
      (orderedCech s φ f 7 2 b) = orderedCech s φ f 7 3 g :=
    (orderedCech_diff s φ f 7 b).symm.trans (congrArg (orderedCech s φ f 7 3) hb)
  let C := basicOpenCover s hTop (φ ∘ f)
  let pb := familyCechPullback (K := K) rfl (basicOpenFam s (φ ∘ f))
    C.open_ id (fun _ => le_rfl) 7 2 (orderedCech s φ f 7 2 b)
  have hd : cechDeRhamDH ((basicOpenSup s (φ ∘ f)).ι ≫ s) C 7 2 pb = 0 := by
    funext α
    unfold pb familyCechPullback
    change deRhamDiff K _ 7
      (deRhamMap (secPullback (K := K) (f := (basicOpenSup s (φ ∘ f)).ι) rfl _) 7
        (orderedCech s φ f 7 2 b (id ∘ α))) = 0
    exact (deRhamMap_diff _ 7 _).symm.trans
      ((congrArg (deRhamMap _ 8)
        (affineFamily_deRham_closed s hTopZero (basicOpenFam s (φ ∘ f))
          (fun _ => hTop.basicOpen _) (orderedCech s φ f 7 2 b) (id ∘ α))).trans
            (map_zero _))
  have hp : cechDiff ((basicOpenSup s (φ ∘ f)).ι ≫ s) C.open_ 7 2 pb =
      (orderedTopClosed s φ f hTop hTopZero g).val := by
    exact (familyCechPullback_diff rfl (basicOpenFam s (φ ∘ f))
      C.open_ id (fun _ => le_rfl) 7 2 (orderedCech s φ f 7 2 b)).trans
        (congrArg (familyCechPullback rfl (basicOpenFam s (φ ∘ f))
          C.open_ id (fun _ => le_rfl) 7 3) hδ)
  have hz : (orderedTopClosed s φ f hTop hTopZero 0).val = 0 :=
    map_zero ((familyCechPullback rfl (basicOpenFam s (φ ∘ f))
      C.open_ id (fun _ => le_rfl) 7 3).comp (orderedCechLinear s φ f 7 3))
  have he := ClosedCech.toTotalClass_eq_of_closed_boundary
    (orderedTopClosed s φ f hTop hTopZero g)
    (orderedTopClosed s φ f hTop hTopZero 0) pb hd
    (by rw [hz, sub_zero]; exact hp)
  have he' : orderedTopClassLinear s φ f hTop hTopZero hF g =
      orderedTopClassLinear s φ f hTop hTopZero hF 0 :=
    congrArg (H_dR_equiv _ hF C 10) he
  exact he'.trans (map_zero _)

private def principalFractionToDeRham
    (hF : Nonempty (FinAffineCover (basicOpenSup s (φ ∘ f)).toScheme)) :
    GenFrac (deRhamModule K A 7) f →ₗ[K]
      H_dR ((basicOpenSup s (φ ∘ f)).ι ≫ s) hF 10 :=
  (((fractionBoundaries (deRhamModule K A 7) f).restrictScalars K).liftQ
    ((orderedTopClassLinear s φ f hTop hTopZero hF).comp
      ((fullFormCechLift f 7).comp (fractionForm f 7))) (by
        intro y hy
        apply orderedTopClassLinear_boundary s φ f hTop hTopZero hF
        change algCechDeRhamTopEval (K := K) f 7
          (fullFormCechLift f 7 (fractionForm f 7 y)) ∈ localDeRhamSub K A f 7
        rw [fullFormCechLift_eval]
        exact fractionForm_boundaries f 7 hy)).comp
    (Submodule.Quotient.restrictScalarsEquiv K
      (fractionBoundaries (deRhamModule K A 7) f)).symm.toLinearMap

/-- The natural coherent Čech class followed by the positive support boundary. -/
private def principalFractionToSupport
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s (φ ∘ f)).toScheme)) :
    GenFrac (deRhamModule K A 7) f →ₗ[K]
      H_dR_support (j := (basicOpenSup s (φ ∘ f)).ι) (sX := s) rfl hX hF 11 :=
  (positiveConnecting rfl hX hF 10).comp
    (principalFractionToDeRham s φ f hTop hTopZero hF)

end SupportedComparison

section FirstPowerEvaluation

attribute [local irreducible] opensInter

open scoped TensorProduct
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
variable (φ : A →ₐ[K] Sec s ⊤) (f : Fin 4 → A)

private def fullSectionMap : LocFull A f →ₐ[K]
    Sec s (opensInter (basicOpenFam s (φ ∘ f)) (ordRefl 4)) :=
  (orderedSectionMap s φ f (ordRefl 4)).comp
    (locSubMapK (K := K) f (univ_subset_top_order (ordRefl 4)))

private theorem fullSectionMap_algebraMap (a : A) :
    fullSectionMap s φ f (algebraMap A _ a) = secRes s le_top (φ a) := by
  change orderedSectionMap s φ f (ordRefl 4)
    (locSubMap f (univ_subset_top_order (ordRefl 4)) (algebraMap A _ a)) = _
  exact (congrArg (orderedSectionMap s φ f (ordRefl 4))
    (locSubMap_algebraMap f (univ_subset_top_order (ordRefl 4)) a)).trans
      (orderedSectionMap_algebraMap s φ f (ordRefl 4) a)

private theorem fullProductLocalization : IsLocalization.Away (∏ i, f i) (LocFull A f) :=
  Localization.isLocalization (M := Submonoid.powers (prodSub f Finset.univ))

attribute [instance] fullProductLocalization

private theorem fullSectionMap_inverse :
    fullSectionMap s φ f (IsLocalization.Away.invSelf (∏ i, f i)) =
      ∏ i, Ring.inverse (secRes s le_top (φ (f i))) := by
  have hu : ∀ i : Fin 4, IsUnit (secRes s
      (le_top : opensInter (basicOpenFam s (φ ∘ f)) (ordRefl 4) ≤ ⊤) (φ (f i))) :=
    fun i => principal_section_unit s (φ (f i))
      (opensInter_le (basicOpenFam s (φ ∘ f)) (ordRefl 4) i)
  have hp : IsUnit (∏ i, secRes s
      (le_top : opensInter (basicOpenFam s (φ ∘ f)) (ordRefl 4) ≤ ⊤) (φ (f i))) :=
    IsUnit.prod_iff.mpr (fun i _ => hu i)
  apply hp.mul_left_cancel
  have he := congrArg (fullSectionMap s φ f)
    (IsLocalization.Away.mul_invSelf (∏ i, f i) (S := LocFull A f))
  rw [map_mul, map_one, fullSectionMap_algebraMap, map_prod, map_prod] at he
  rw [he, ← Finset.prod_mul_distrib]
  simp only [Ring.mul_inverse_cancel _ (hu _), Finset.prod_const_one]

variable [CharZero K]

private theorem orderedCech_firstPower (ω : deRhamModule K A 7) :
    orderedCech s φ f 7 3
      (fullFormCechLift f 7 (fractionForm f 7
        (IsLocalization.Away.invSelf (∏ i, f i) ⊗ₜ[A] ω))) =
      firstPowerCechCochain s (φ ∘ f) (deRhamMap φ 7 ω) := by
  apply IsAltCech.ext_top s (basicOpenFam s (φ ∘ f))
    (orderedCech_isAlt s φ f 7 3 _)
    (firstPower_isAlt s (φ ∘ f) (deRhamMap φ 7 ω))
  change orderedCech s φ f 7 3 _ (ordRefl 4) = _
  rw [orderedCech_ord (p := 7) (q := 3)]
  change deRhamMap (orderedSectionMap s φ f (ordRefl 4)) 7
    (deRhamMap (locSubMapK (K := K) f (univ_subset_top_order (ordRefl 4))) 7
      (fractionForm f 7 (IsLocalization.Away.invSelf (∏ i, f i) ⊗ₜ[A] ω))) = _
  rw [← deRhamMap_comp_apply]
  change deRhamMap (fullSectionMap s φ f) 7
    (deRhamModuleBaseChange K A (LocFull A f) 7
      (IsLocalization.Away.invSelf (∏ i, f i) ⊗ₜ[A] ω)) = _
  erw [deRhamModuleBaseChange_tmul, deRhamMap_smul]
  rw [fullSectionMap_inverse, ← deRhamMap_comp_apply]
  have he : (fullSectionMap s φ f).comp (IsScalarTower.toAlgHom K A (LocFull A f)) =
      (secRes s le_top).comp φ := by
    ext a
    exact fullSectionMap_algebraMap s φ f a
  rw [he, deRhamMap_comp_apply]
  exact (firstPower_id s (φ ∘ f) (deRhamMap φ 7 ω)).symm

end FirstPowerEvaluation

private theorem closedCech_eq_of_val {K : Type} [CommRing K] {X : Scheme}
    {s : X ⟶ Spec (CommRingCat.of K)} {V : FinAffineCover X} {p q : ℕ}
    (a b : ClosedCech s V p q) (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

section FirstPowerSupport

attribute [local irreducible] opensInter

variable {K A : Type} [Field K] [CharZero K] [CommRing A] [Algebra K A]
variable {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) (φ : A →ₐ[K] Sec s ⊤) (f : Fin 4 → A)
variable (hTop : IsAffineOpen (⊤ : X.Opens))
variable (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U 8))
variable (hX : Nonempty (FinAffineCover X))
variable (hF : Nonempty (FinAffineCover (basicOpenSup s (φ ∘ f)).toScheme))

private theorem principalFractionToSupport_genFrac (ω : deRhamModule K A 7) :
    principalFractionToSupport s φ f hTop hTopZero hX hF (genFrac ω f) =
      firstPowerSupportClass s hTopZero hTop (φ ∘ f) hX hF (deRhamMap φ 7 ω) := by
  apply congrArg (positiveConnecting rfl hX hF 10)
  rw [firstPowerDeRhamClass_eq]
  change H_dR_equiv _ hF (basicOpenCover s hTop (φ ∘ f)) 10
      (orderedTopClosed s φ f hTop hTopZero
        (fullFormCechLift f 7 (fractionForm f 7
          (IsLocalization.Away.invSelf (∏ i, f i) ⊗ₜ[A] ω)))).toTotalClass =
    H_dR_equiv _ hF (basicOpenCover s hTop (φ ∘ f)) 10
      (firstPowerClosedCech s hTopZero hTop (φ ∘ f) (deRhamMap φ 7 ω)).toTotalClass
  apply congrArg (H_dR_equiv _ hF (basicOpenCover s hTop (φ ∘ f)) 10)
  apply congrArg ClosedCech.toTotalClass
  apply closedCech_eq_of_val
  exact congrArg (familyCechPullback rfl (basicOpenFam s (φ ∘ f))
    (basicOpenCover s hTop (φ ∘ f)).open_ id (fun _ => le_rfl) 7 3)
      (orderedCech_firstPower s φ f ω)

/-- Seal the constructed map together with its first-pole computation. -/
private opaque principalSupportComparison :
    { F : GenFrac (deRhamModule K A 7) f →ₗ[K]
        H_dR_support (j := (basicOpenSup s (φ ∘ f)).ι) (sX := s) rfl hX hF 11 //
      ∀ ω : deRhamModule K A 7, F (genFrac ω f) =
        firstPowerSupportClass s hTopZero hTop (φ ∘ f) hX hF (deRhamMap φ 7 ω) } :=
  ⟨principalFractionToSupport s φ f hTop hTopZero hX hF,
    principalFractionToSupport_genFrac s φ f hTop hTopZero hX hF⟩

end FirstPowerSupport

attribute [local irreducible] principalFractionToSupport firstPowerSupportClass
attribute [local irreducible] QcrGysinBTMVImageClose.overlapSupportPresentationEquiv

/-- Natural comparison from the full coherent fraction module to the actual
supported overlap. The construction kills all localization-face boundaries. -/
def overlapFractionToSupport : OverlapFractions →ₗ[GenericField] MonicOverlapSupport :=
  QcrGysinBTMVImageClose.overlapSupportPresentationEquiv.toLinearMap.comp
    ((principalSupportComparison
      (monicOverlapOpen.ι ≫ sAmbientP5L) QcrGysinBTMVImageClose.overlapRingHom
      (mPoly m_R) QcrGysinBTMVImageClose.monicOverlap_top_isAffine
      (QcrGysinBTGlobalEnlargeDet.ambientChart_topZero monicOverlapOpen)
      ⟨singleOpenCover QcrGysinBTMVImageClose.monicOverlap_top_isAffine⟩
      ⟨basicOpenCover _ QcrGysinBTMVImageClose.monicOverlap_top_isAffine _⟩).val)

/-- On every first-power fraction the natural map is the positive supported
fraction of its transported differential form. -/
theorem overlapFractionToSupport_genFrac (ω : deRhamModule GenericField S 7) :
    overlapFractionToSupport (genFrac ω (mPoly m_R)) =
      QcrGysinBTMVImageClose.overlapSupportPresentationEquiv
        (firstPowerSupportClass (monicOverlapOpen.ι ≫ sAmbientP5L)
          (ambientChart_topZero monicOverlapOpen)
          QcrGysinBTMVImageClose.monicOverlap_top_isAffine
          (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L)
            QcrGysinBTMVImageClose.overlapRingHom) _ _
          (deRhamMap QcrGysinBTMVImageClose.overlapRingHom 7 ω)) :=
  congrArg QcrGysinBTMVImageClose.overlapSupportPresentationEquiv
    ((principalSupportComparison
      (monicOverlapOpen.ι ≫ sAmbientP5L) QcrGysinBTMVImageClose.overlapRingHom
      (mPoly m_R) QcrGysinBTMVImageClose.monicOverlap_top_isAffine
      (ambientChart_topZero monicOverlapOpen)
      ⟨singleOpenCover QcrGysinBTMVImageClose.monicOverlap_top_isAffine⟩
      ⟨basicOpenCover _ QcrGysinBTMVImageClose.monicOverlap_top_isAffine _⟩).property ω)

attribute [local irreducible] overlapFractionToSupport

/-- The computed orientation identifies the regular coherent fraction with
its fixed concrete supported overlap presentation. -/
theorem overlapFractionToSupport_overlapTopFraction
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    overlapFractionToSupport (overlapTopFraction θ) =
      (volumeOrientationUnit : GenericField) •
        QcrGysinBTMVImageClose.monicOverlapFractionClass (regularNumerator θ) := by
  have hv := overlapVolumeSection_eq
  unfold QcrGysinBTMVSourceClose.overlapVolumeSection at hv
  change deRhamMap QcrGysinBTMVSourceClose.overlapRingHom 7 overlapVolume =
    QcrGysinBTMVImageClose.overlapBaseVolume at hv
  rw [overlapRingHom_eq] at hv
  rw [overlapTopFraction_eq_genFrac, overlapFractionToSupport_genFrac,
    deRhamMap_smul, hv]
  simpa only [volumeOrientationUnit, Units.val_one, one_smul] using
    QcrGysinBTMVImageClose.monicOverlapFractionClass_eq_of_mk (regularNumerator θ)
      (QcrGysinBTMVSource.regularNormalForm (regularNumerator θ))
      (QcrGysinBTMVSource.monicQuotient_regularNormalForm (regularNumerator θ))

/-- Master coherent overlap gluing, followed by the natural supported comparison. -/
theorem master_coherent_overlap_gluing
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (x : OverlapFractions)
    (hchart : ∀ a : SmoothIncidenceChart,
      overlapFractionLocalization (chartDenominator a) x =
        overlapFractionLocalization (chartDenominator a) (overlapTopFraction θ))
    (hcomp : ∀ g : S, g ∈ overlapCurveIdeal → overlapFractionLocalization g x = 0) :
    x = overlapTopFraction θ ∧
      overlapFractionToSupport x = (volumeOrientationUnit : GenericField) •
        QcrGysinBTMVImageClose.monicOverlapFractionClass (regularNumerator θ) := by
  have hx := coherent_overlap_gluing θ x hchart hcomp
  exact ⟨hx, (congrArg overlapFractionToSupport hx).trans
    (overlapFractionToSupport_overlapTopFraction θ)⟩

attribute [local irreducible] chartNormals chartMonics chartCurveRestriction
attribute [local irreducible] chartLocalNumerator chartMatrix chartTopCoord chartMonicLocalizationMap
attribute [local irreducible] matrixNumeratorOnQuotient ambientMatrixNumerator chartMonicQuotientMap

/-- The first-denominator top-form map on the monic quotient. -/
def overlapFirstTop : B →ₗ[S] OverlapFractions :=
  (mapNumerator (mPoly m_R) overlapVolumeMap).comp regularFirstFraction

private def numeratorLocalization (a : SmoothIncidenceChart) :
    B →ₗ[S] ChartNumeratorRing a :=
  (Algebra.linearMap B (ChartNumeratorRing a)).restrictScalars S

private theorem numeratorLocalization_isLocalized (a : SmoothIncidenceChart) :
    IsLocalizedModule (Submonoid.powers (chartDenominator a)) (numeratorLocalization a) := by
  have : IsLocalizedModule (Submonoid.powers (algebraMap S B (chartDenominator a)))
      (Algebra.linearMap B (ChartNumeratorRing a)) := by
    change IsLocalizedModule (Submonoid.powers (monicQuotient m_R (chartDenominator a)))
      (Algebra.linearMap B (ChartNumeratorRing a))
    infer_instance
  exact IsLocalizedModule.restrictScalars_powers (chartDenominator a)
    (Algebra.linearMap B (ChartNumeratorRing a))

attribute [instance] numeratorLocalization_isLocalized

private theorem overlapFractionLocalization_isLocalized (g : S) :
    IsLocalizedModule (Submonoid.powers g) (overlapFractionLocalization g) :=
  localizedModuleIsLocalizedModule (Submonoid.powers g) (M := OverlapFractions)

attribute [instance] overlapFractionLocalization_isLocalized

/-- Localizing the first-denominator map gives a comparison on the actual
localized monic coefficient ring of each smooth chart. -/
def chartFirstTopFraction (a : SmoothIncidenceChart) :
    ChartNumeratorRing a →ₗ[S]
      LocalizedModule (Submonoid.powers (chartDenominator a)) OverlapFractions :=
  IsLocalizedModule.map (Submonoid.powers (chartDenominator a))
    (numeratorLocalization a) (overlapFractionLocalization (chartDenominator a)) overlapFirstTop

/-- The localized coherent top fraction has the smooth chart's determinant numerator. -/
theorem overlapTopFraction_chart (a : SmoothIncidenceChart)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    overlapFractionLocalization (chartDenominator a) (overlapTopFraction θ) =
      chartFirstTopFraction a (chartLocalNumerator a θ) := by
  have he := IsLocalizedModule.map_apply (Submonoid.powers (chartDenominator a))
    (numeratorLocalization a) (overlapFractionLocalization (chartDenominator a))
    overlapFirstTop (regularNumerator θ)
  change chartFirstTopFraction a
      (algebraMap B (ChartNumeratorRing a) (regularNumerator θ)) =
    overlapFractionLocalization (chartDenominator a) (overlapFirstTop (regularNumerator θ)) at he
  have ht : overlapFirstTop (regularNumerator θ) = overlapTopFraction θ := by
    unfold overlapFirstTop overlapTopFraction overlapScalarFraction
    rfl
  exact (congrArg (overlapFractionLocalization (chartDenominator a)) ht.symm).trans
    (he.symm.trans (congrArg (chartFirstTopFraction a) (regularNumerator_local_formula a θ)))

private theorem chartMonicQuotientMap_mk (a : SmoothIncidenceChart)
    (q : SmoothIncidenceRing a) :
    chartMonicQuotientMap a (Ideal.Quotient.mk (Ideal.span (Set.range (chartMonics a))) q) =
      chartMonicLocalizationMap a q := by
  unfold chartMonicQuotientMap
  rfl

/-- On every smooth chart an ambient lift computes both the quotient-form
coherent Gysin class and the determinant transition to the localized monic
fraction. The four normals retain their fixed order. -/
theorem chart_coherent_transition (a : SmoothIncidenceChart)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3)
    (hη : deRhamMap (Ideal.Quotient.mkₐ GenericField
        (Ideal.span (Set.range (chartNormals a)))) 3 η =
      deRhamMap (chartCurveRestriction a) 3 θ) :
    coherentLocalGysinOnQuotient (chartNormals a)
        (deRhamMap (chartCurveRestriction a) 3 θ) =
      genFrac (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η
        (normalWedge (chartNormals a))) (chartNormals a) ∧
    overlapFractionLocalization (chartDenominator a) (overlapTopFraction θ) =
      chartFirstTopFraction a
        (chartMonicLocalizationMap a ((chartMatrix a).det * chartTopCoord a
          (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η
            (normalWedge (chartNormals a))))) := by
  refine ⟨?_, (overlapTopFraction_chart a θ).trans ?_⟩
  · exact (congrArg (coherentLocalGysinOnQuotient (chartNormals a)) hη).symm.trans
      (coherentLocalGysinOnQuotient_map (chartNormals a) η)
  · apply congrArg (chartFirstTopFraction a)
    unfold chartLocalNumerator chartQuotientNumerator
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    have hm := matrixNumeratorOnQuotient_map (chartMatrix a) (chartMatrix_mulVec a)
      (chartTopCoord a) η
    have hform := congrArg
      (fun v : deRhamModule GenericField (ChartCurveRing a) 3 => chartMonicQuotientMap a
        (matrixNumeratorOnQuotient (chartMatrix a) (chartMatrix_mulVec a) (chartTopCoord a) v))
      hη.symm
    have ht := congrArg (chartMonicQuotientMap a) hm
    have he := congrArg (chartMonicQuotientMap a)
      (ambientMatrixNumerator_apply (chartNormals a) (chartMonics a)
        (chartMatrix a) (chartTopCoord a) η)
    exact hform.trans (ht.trans (he.trans (chartMonicQuotientMap_mk a _)))

/-- Such ambient lifts exist on every smooth chart. -/
theorem exists_chart_coherent_lift (a : SmoothIncidenceChart)
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    ∃ η : deRhamModule GenericField (SmoothIncidenceRing a) 3,
      deRhamMap (Ideal.Quotient.mkₐ GenericField
        (Ideal.span (Set.range (chartNormals a)))) 3 η =
      deRhamMap (chartCurveRestriction a) 3 θ :=
  deRhamMap_quotient_surjective (Ideal.span (Set.range (chartNormals a))) 3 _

/-- The chart-numerator version of the master theorem, in the actual localized
coherent fraction modules. -/
theorem master_coherent_overlap_gluing_of_local_numerators
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3)
    (x : OverlapFractions)
    (hchart : ∀ a : SmoothIncidenceChart,
      overlapFractionLocalization (chartDenominator a) x =
        chartFirstTopFraction a (chartLocalNumerator a θ))
    (hcomp : ∀ g : S, g ∈ overlapCurveIdeal → overlapFractionLocalization g x = 0) :
    x = overlapTopFraction θ ∧
      overlapFractionToSupport x = (volumeOrientationUnit : GenericField) •
        QcrGysinBTMVImageClose.monicOverlapFractionClass (regularNumerator θ) :=
  master_coherent_overlap_gluing θ x
    (fun a => (hchart a).trans (overlapTopFraction_chart a θ).symm) hcomp

end QcrGysinBTMVSourceGlue
