import Proposal.QcrGysinBTMVImageClose
import Proposal.QcrGysinBTMVSourceClose

/-!
# Curve presentation and reductions for the incidence Gysin source

The algebraic lift, curve representative, localization, and Mayer–Vietoris
reductions follow Astra's verified source audit of 2026-12-09.

`final_of_concrete_curve_map` is conditional on a fixed geometric curve map,
its projection formula for the actual incidence class, and its overlap formula.
The explicit two-open quotient presentation retains both overlap two-form
differentials and chart three-form boundaries. An ordered four-logarithm
calculation gives a local primitive for the differential relation.

The geometric supported map, its projection formula for `gammaSupported`, and
the comparison with the actual inverse-residue double fiber remain unproved.
In particular, this module does not construct `curveGysinToAmbient`, establish
`ambientIncidenceClass_eq_curveGysin`, or select `mvSourceUnit`.
-/

set_option autoImplicit false
set_option Elab.async false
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
namespace QcrGysinBTMVSourceFactor

attribute [local irreducible] QcrGysinBTMVImageClose.monicOverlapFractionClass regularNumerator

section Algebra
theorem coherentLocalGysin_lift_independent
    {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (f : Fin 4 → A) (a b : deRhamModule K A 3)
    (h : deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 a =
         deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 b) :
    coherentLocalGysin f a = coherentLocalGysin f b :=
  (coherentLocalGysinOnQuotient_map f a).symm.trans
    ((congrArg (coherentLocalGysinOnQuotient f) h).trans
      (coherentLocalGysinOnQuotient_map f b))

theorem lift_forms {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (q : A →ₐ[K] B)
    (hq : Function.Surjective q) (p : ℕ) (omega : deRhamModule K B p) :
    ∃ eta : deRhamModule K A p, deRhamMap q p eta = omega :=
  deRhamMap_surjective q hq p omega

theorem curve_top_boundary (v : CurveAlt.obj 3) :
    curveAltTopSlot (CurveAlt.d 3 v) =
      (cechAltBicomplex curveToK genericCurveAffineCover).dH 2 1 (v 2 1 ⟨rfl⟩) +
      (-1 : ℤ)^3 •
        (cechAltBicomplex curveToK genericCurveAffineCover).dV 3 0 (v 3 0 ⟨rfl⟩) := rfl

theorem closedImmersion_forms_surjective
    {K : Type} [CommRing K] {X Y : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)}
    (f : X ⟶ Y) [IsClosedImmersion f] (hf : f ≫ sY = sX)
    (U : Y.Opens) (hU : IsAffineOpen U) (p : ℕ) :
    Function.Surjective
      (deRhamMap (secPullback hf (le_refl (f ⁻¹ᵁ U))) p) := by
  apply deRhamMap_surjective
  intro omega
  obtain ⟨eta, heta⟩ := f.app_surjective U hU omega
  refine ⟨eta, ?_⟩
  change (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom eta = omega
  simpa only [Scheme.Hom.appLE_eq_app] using heta
end Algebra

section LocalDifferential
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

/-- The ordered four-logarithm cup commutes with the two-to-three differential. -/
theorem fourLogCup_diff (t : Fin 4 → Aˣ) (eta : deRhamModule K A 2) :
    deRhamDiff K A 6 (deRhamWedge K A 4 2 (regularImmersionTheta t) eta) =
      deRhamWedge K A 4 3 (regularImmersionTheta t) (deRhamDiff K A 2 eta) := by
  apply Subtype.ext
  simpa only [regularImmersionTheta_closed, map_zero, LinearMap.zero_apply,
    ZeroMemClass.coe_zero, zero_add, show (-1 : ℤ)^4 = 1 from by decide, one_zsmul]
    using deRhamDiff_wedge K A 4 2 (regularImmersionTheta t) eta

/-- An exact lifted three-form has an explicit six-form logarithmic primitive.
The conclusion is an equality before taking supported de Rham cohomology;
it does not assert that this coherent fraction itself vanishes. -/
theorem coherentLocalGysin_exact_log_primitive (f : Fin 4 → A)
    (eta : deRhamModule K A 2) :
    localizedTopFormToFraction f
      (deRhamDiff K (NormalLocalization f) 6
        (deRhamWedge K (NormalLocalization f) 4 2
          (regularImmersionTheta (localizedNormalUnit f))
          (deRhamMap (IsScalarTower.toAlgHom K A (NormalLocalization f)) 2 eta))) =
      coherentLocalGysin f (deRhamDiff K A 2 eta) := by
  rw [fourLogCup_diff, ← deRhamMap_diff]
  exact localized_log_cup_eq_coherentLocalGysin f _
end LocalDifferential

section CurveReduction

open QcrGysinBindingFinal
attribute [local semireducible] cechDeRhamComplex cechDeRhamBicomplex
theorem curveClass_eq_pure (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0) :
    curveClass z hz =
      curvePureThreeClassOn genericCurveAffineCover (curveAltTopSlot z).val
        (twoOpenAltOne_closed 3 (curveAltTopSlot z)) := by
  apply congrArg (H_dR_equiv curveToK hCurve genericCurveAffineCover 4)
  rw [KChainMap.mapH_mkH]
  apply congrArg ((cechDeRhamComplex curveToK genericCurveAffineCover).boundariesInCycles 4).mkQ
  apply Subtype.ext
  funext p q hpq
  cases q with
  | zero =>
    have hp : p = 4 := hpq.down
    subst p
    exact funext fun alpha ↦
      (curveAffine_deRham_four_eq_zero (genericCurveAffineCover.inter_isAffine alpha) _).trans
        (curveAffine_deRham_four_eq_zero (genericCurveAffineCover.inter_isAffine alpha) _).symm
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 3 := Nat.add_right_cancel (hpq.down : p + 1 = 3 + 1)
      subst p
      rfl
    | succ q =>
      exact congrArg Subtype.val
        ((cechAltSubmodule_subsingleton_of_ge curveToK genericCurveAffineCover.open_
          p (q + 2) (by change 2 ≤ q + 2; omega)).elim (z p (q + 2) hpq) 0)

/-- The actual pure de Rham class of an ordered overlap three-form. -/
def curveOverlapClass (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    H_dR curveToK hCurve 4 :=
  curvePureThreeClassOn genericCurveAffineCover (twoOpenCochain theta)
    (twoOpenAltOne_closed 3 (twoOpenAltCochain theta))

theorem curveClass_eq_overlap (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0)
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
      3 (curveAltTopSlot z).val) :
    curveClass z hz = curveOverlapClass L.θ₀inf :=
  (curveClass_eq_pure z hz).trans
    (curvePureThreeClassOn_eq_twoOpen
      (show Refinement genericCurveAffineCover genericCurveAffineCover from
        ⟨id, fun _ ↦ le_rfl⟩) _ _ L)

theorem pullback_eq_overlap (alpha : H_dR sX hX 4)
    (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0)
    (hrep : curveClass z hz = H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha)
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
      3 (curveAltTopSlot z).val) :
    H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha = curveOverlapClass L.θ₀inf :=
  hrep.symm.trans (curveClass_eq_overlap z hz L)

attribute [local irreducible] curveOverlapClass
theorem final_of_curve_map
    (u : GenericFieldˣ)
    (G : H_dR curveToK hCurve 4 →ₗ[GenericField] H_dR sAmbientP5L hAmbientP5L 12)
    (P : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 → MonicOverlapSupport)
    (hsource : ∀ alpha : H_dR sX hX 4,
      ambientIncidenceClass alpha = G (H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha))
    (hoverlap : ∀ theta, G (curveOverlapClass theta) =
      (u : GenericField) • δ_MV (P theta))
    (alpha : H_dR sX hX 4) (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0)
    (hrep : curveClass z hz = H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha)
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
      3 (curveAltTopSlot z).val) :
    ambientIncidenceClass alpha = (u : GenericField) • δ_MV (P L.θ₀inf) :=
  (hsource alpha).trans
    ((congrArg G (pullback_eq_overlap alpha z hz hrep L)).trans (hoverlap L.θ₀inf))

def regularOverlapClass (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    MonicOverlapSupport :=
  QcrGysinBTMVImageClose.monicOverlapFractionClass (regularNumerator theta)

attribute [local irreducible] regularOverlapClass

theorem final_of_concrete_curve_map
    (u : GenericFieldˣ)
    (G : H_dR curveToK hCurve 4 →ₗ[GenericField] H_dR sAmbientP5L hAmbientP5L 12)
    (hsource : ∀ alpha : H_dR sX hX 4,
      ambientIncidenceClass alpha = G (H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha))
    (hoverlap : ∀ theta, G (curveOverlapClass theta) =
      (u : GenericField) • δ_MV (regularOverlapClass theta))
    (alpha : H_dR sX hX 4) (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0)
    (hrep : curveClass z hz = H_dR_pullback curveToX_comp_sX hCurve hX 4 alpha)
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_
      3 (curveAltTopSlot z).val) :
    ambientIncidenceClass alpha = (u : GenericField) •
      δ_MV (regularOverlapClass L.θ₀inf) :=
  final_of_curve_map u G regularOverlapClass hsource hoverlap alpha z hz hrep L

end CurveReduction

section CurvePresentation
open QcrGysinBindingFinal

/-- Every fourth curve class has a global three-form on the two-open overlap. -/
theorem curveOverlapClass_surjective : Function.Surjective curveOverlapClass := by
  intro beta
  obtain ⟨z, hz, hrep⟩ := exists_curve_representative beta
  let L := Classical.choice (exists_twoOpen_overlap_form curveToK
    curveOpen0_isAffine curveOpen1_isAffine genericCurveAffineCover.open_
    genericCurveAffineCover.isAffine genericCurveAffineCover.covers 3
    (curveAltTopSlot z).val (twoOpenAltOne_closed 3 (curveAltTopSlot z)))
  exact ⟨L.θ₀inf, (curveClass_eq_overlap z hz L).symm.trans hrep⟩

/-- The top slot determines an alternating total four-cochain on the curve. -/
theorem curveAltTopSlot_injective : Function.Injective curveAltTopSlot := by
  intro z w h
  funext p q hpq
  cases q with
  | zero =>
    have hp : p = 4 := hpq.down
    subst p
    apply Subtype.ext
    funext alpha
    exact (curveAffine_deRham_four_eq_zero (genericCurveAffineCover.inter_isAffine alpha) _).trans
      (curveAffine_deRham_four_eq_zero (genericCurveAffineCover.inter_isAffine alpha) _).symm
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 3 := Nat.add_right_cancel (hpq.down : p + 1 = 3 + 1)
      subst p
      exact h
    | succ q =>
      exact (cechAltSubmodule_subsingleton_of_ge curveToK genericCurveAffineCover.open_
        p (q + 2) (by change 2 ≤ q + 2; omega)).elim _ _

/-- Four-form components vanish in every alternating Čech degree. -/
theorem curveAlt_four_eq_zero (q : ℕ)
    (c : (cechAltBicomplex curveToK genericCurveAffineCover).obj 4 q) : c = 0 := by
  apply Subtype.ext
  funext alpha
  exact curveAffine_deRham_four_eq_zero (genericCurveAffineCover.inter_isAffine alpha) _

/-- The normalized pure top cocycle, before taking either cohomology quotient. -/
def curveTopCocycle
    (c : (cechAltBicomplex curveToK genericCurveAffineCover).obj 3 1) :
    CurveAlt.cycles 4 :=
  ⟨(cechAltBicomplex curveToK genericCurveAffineCover).twoStep 3 c 0,
    (cechAltBicomplex curveToK genericCurveAffineCover).twoStep_closed 3 c 0
      (Subtype.ext (twoOpenAltOne_closed 3 c))
      ((curveAlt_four_eq_zero 1 _).trans (map_zero _).symm) (map_zero _)⟩

/-- The pure top cocycle depends linearly on its three-form cochain. -/
def curveTopCocycleLinear :
    (cechAltBicomplex curveToK genericCurveAffineCover).obj 3 1 →ₗ[GenericField]
      CurveAlt.cycles 4 where
  toFun := curveTopCocycle
  map_add' _ _ := Subtype.ext (curveAltTopSlot_injective rfl)
  map_smul' _ _ := Subtype.ext (curveAltTopSlot_injective rfl)

/-- The actual alternating-to-canonical cohomology comparison. -/
def curveAltCohomologyEquiv : CurveAlt.H 4 ≃ₗ[GenericField] H_dR curveToK hCurve 4 :=
  ((cechAltIncl_isQuasiIso curveToK genericCurveAffineCover).equiv 4).trans
    (H_dR_equiv curveToK hCurve genericCurveAffineCover 4)

/-- Taking the class of the pure top cocycle is linear. -/
def curveTopClass :
    (cechAltBicomplex curveToK genericCurveAffineCover).obj 3 1 →ₗ[GenericField]
      H_dR curveToK hCurve 4 :=
  curveAltCohomologyEquiv.toLinearMap.comp
    ((CurveAlt.boundariesInCycles 4).mkQ.comp curveTopCocycleLinear)

theorem curveTopClass_eq
    (c : (cechAltBicomplex curveToK genericCurveAffineCover).obj 3 1) :
    curveTopClass c = curvePureThreeClassOn genericCurveAffineCover c.val
      (twoOpenAltOne_closed 3 c) :=
  curveClass_eq_pure (curveTopCocycle c).val (curveTopCocycle c).property

theorem curveTopClass_topSlot (z : CurveAlt.obj 4) (hz : CurveAlt.d 4 z = 0) :
    curveTopClass (curveAltTopSlot z) = curveClass z hz :=
  (curveTopClass_eq (curveAltTopSlot z)).trans (curveClass_eq_pure z hz).symm

/-- Surjectivity uses the actual alternating de Rham representative theorem. -/
theorem curveTopClass_surjective : Function.Surjective curveTopClass := by
  intro beta
  obtain ⟨z, hz, hrep⟩ := exists_curve_representative beta
  exact ⟨curveAltTopSlot z, (curveTopClass_topSlot z hz).trans hrep⟩

/-- All top boundary relations, retaining both the horizontal and vertical terms. -/
def curveTopBoundary :
    ((cechAltBicomplex curveToK genericCurveAffineCover).obj 2 1 ×
      (cechAltBicomplex curveToK genericCurveAffineCover).obj 3 0) →ₗ[GenericField]
      (cechAltBicomplex curveToK genericCurveAffineCover).obj 3 1 :=
  ((cechAltBicomplex curveToK genericCurveAffineCover).dH 2 1).comp
      (LinearMap.fst GenericField _ _) -
    ((cechAltBicomplex curveToK genericCurveAffineCover).dV 3 0).comp
      (LinearMap.snd GenericField _ _)

theorem curveTopBoundary_top (v : CurveAlt.obj 3) :
    curveAltTopSlot (CurveAlt.d 3 v) = curveTopBoundary (v 2 1 ⟨rfl⟩, v 3 0 ⟨rfl⟩) := by
  change curveAltTopSlot (CurveAlt.d 3 v) =
    (cechAltBicomplex curveToK genericCurveAffineCover).dH 2 1 (v 2 1 ⟨rfl⟩) -
      (cechAltBicomplex curveToK genericCurveAffineCover).dV 3 0 (v 3 0 ⟨rfl⟩)
  simpa only [show (-1 : ℤ)^3 = -1 from by decide, neg_one_zsmul, sub_eq_add_neg]
    using curve_top_boundary v

theorem curveTopBoundary_lift
    (a : (cechAltBicomplex curveToK genericCurveAffineCover).obj 2 1)
    (b : (cechAltBicomplex curveToK genericCurveAffineCover).obj 3 0) :
    curveAltTopSlot (CurveAlt.d 3
      ((cechAltBicomplex curveToK genericCurveAffineCover).twoStep 2 a b)) =
        curveTopBoundary (a, b) := by
  simpa only [KBicomplex.twoStep_one, KBicomplex.twoStep_top,
    show (-1 : ℤ)^2 = 1 from by decide, one_zsmul]
    using curveTopBoundary_top
      ((cechAltBicomplex curveToK genericCurveAffineCover).twoStep 2 a b)

/-- The kernel consists of full de Rham total boundaries, not just Čech boundaries. -/
theorem curveTopClass_ker : LinearMap.ker curveTopClass = LinearMap.range curveTopBoundary := by
  ext c
  have hc : CurveAlt.d 4 (curveTopCocycle c).val = 0 := (curveTopCocycle c).property
  change curveAltCohomologyEquiv (CurveAlt.mkH 4 (curveTopCocycle c).val hc) = 0 ↔
    ∃ ab, curveTopBoundary ab = c
  rw [curveAltCohomologyEquiv.map_eq_zero_iff, CurveAlt.mkH_eq_zero_iff 4 _ hc]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (CurveAlt.mem_boundaries_succ_iff 3 _).mp h
    exact ⟨(v 2 1 ⟨rfl⟩, v 3 0 ⟨rfl⟩),
      (curveTopBoundary_top v).symm.trans (congrArg curveAltTopSlot hv)⟩
  · rintro ⟨⟨a, b⟩, hab⟩
    exact (CurveAlt.mem_boundaries_succ_iff 3 _).mpr
      ⟨(cechAltBicomplex curveToK genericCurveAffineCover).twoStep 2 a b,
        curveAltTopSlot_injective ((curveTopBoundary_lift a b).trans hab)⟩

/-- An explicit quotient presentation of fourth curve de Rham cohomology. -/
def curveTopQuotientEquiv :
    ((cechAltBicomplex curveToK genericCurveAffineCover).obj 3 1 ⧸
      LinearMap.range curveTopBoundary) ≃ₗ[GenericField] H_dR curveToK hCurve 4 :=
  (Submodule.quotEquivOfEq _ _ curveTopClass_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective curveTopClass curveTopClass_surjective)

/-- Exactness retains overlap two-form differentials and chart three-form boundaries. -/
theorem curveOverlapClass_eq_zero_iff
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    curveOverlapClass theta = 0 ↔
      ∃ ab, curveTopBoundary ab = twoOpenAltCochain theta := by
  rw [show curveOverlapClass theta = curveTopClass (twoOpenAltCochain theta) from
    (curveTopClass_eq (twoOpenAltCochain theta)).symm]
  change twoOpenAltCochain theta ∈ LinearMap.ker curveTopClass ↔ _
  rw [curveTopClass_ker]
  rfl

section Descent
variable {M : Type} [AddCommGroup M] [Module GenericField M]

/-- A top-cochain map descends only after it kills the entire total-boundary map.
This is a universal quotient construction; it supplies no geometric cochain map. -/
def curveTopDescend
    (F : (cechAltBicomplex curveToK genericCurveAffineCover).obj 3 1 →ₗ[GenericField] M)
    (hF : F.comp curveTopBoundary = 0) : H_dR curveToK hCurve 4 →ₗ[GenericField] M :=
  LinearMap.liftOfSurjective curveTopClass_surjective
    ⟨F, by rw [curveTopClass_ker]; exact LinearMap.range_le_ker_iff.mpr hF⟩

theorem curveTopDescend_topClass
    (F : (cechAltBicomplex curveToK genericCurveAffineCover).obj 3 1 →ₗ[GenericField] M)
    (hF : F.comp curveTopBoundary = 0)
    (c : (cechAltBicomplex curveToK genericCurveAffineCover).obj 3 1) :
    curveTopDescend F hF (curveTopClass c) = F c :=
  LinearMap.equivOfSurjective_apply curveTopClass_surjective _

theorem curveTopDescend_overlap
    (F : (cechAltBicomplex curveToK genericCurveAffineCover).obj 3 1 →ₗ[GenericField] M)
    (hF : F.comp curveTopBoundary = 0)
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    curveTopDescend F hF (curveOverlapClass theta) = F (twoOpenAltCochain theta) := by
  rw [show curveOverlapClass theta = curveTopClass (twoOpenAltCochain theta) from
    (curveTopClass_eq (twoOpenAltCochain theta)).symm]
  exact curveTopDescend_topClass F hF _

/-- The quotient descent is uniquely determined on all fourth curve classes. -/
theorem curveTopDescend_unique
    (F : (cechAltBicomplex curveToK genericCurveAffineCover).obj 3 1 →ₗ[GenericField] M)
    (hF : F.comp curveTopBoundary = 0) (G : H_dR curveToK hCurve 4 →ₗ[GenericField] M)
    (hG : G.comp curveTopClass = F) : G = curveTopDescend F hF := by
  ext beta
  obtain ⟨c, rfl⟩ := curveTopClass_surjective beta
  exact (LinearMap.congr_fun hG c).trans (curveTopDescend_topClass F hF c).symm
end Descent

end CurvePresentation

section Localization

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
end Localization

section MayerVietoris

theorem support12_vanish_of_fourCover
    {K : Type} [Field K] [CharZero K] {X U : Scheme} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (V : FinAffineCover U) (hm : V.m ≤ 4)
    (hforms : ∀ p, 7 < p → ∀ q (a : Fin (q + 1) → Fin V.m),
      Subsingleton (deRhamSec sU (V.inter a) p))
    [Subsingleton (H_dR sX hX 12)] :
    Subsingleton (H_dR_support hj hX hU 12) :=
  (forgetSupport_bijective_twelve_of_fourCover hj hX hU V hm hforms).injective.subsingleton
theorem mv_of_class {K : Type} [CommRing K]
    (T : KChainSquare K) (hT : T.comparison.IsQuasiIso) (n : ℤ)
    (x : T.D.H n) (z : (KComplex.fib T.f).H (n + 1))
    (hz : T.comparison.mapH (n + 1) z = KComplex.fibBoundary T.k n x) :
    mayerVietorisConnecting T hT n x = (KComplex.fibProj T.f).mapH (n + 1) z :=
  congrArg ((KComplex.fibProj T.f).mapH (n + 1))
    ((hT.equiv (n + 1)).symm_apply_eq.mpr hz.symm)
section
attribute [local semireducible] KComplex.fib KComplex.fibMap
theorem mv_primitive_difference {K : Type} [CommRing K] (T : KChainSquare K)
    (a : T.A.obj 12) (b : T.B.obj 11) (c : T.C.obj 11)
    (hc : T.g.f 12 a = T.C.dEq (by decide : (11 : ℤ) + 1 = 12) c) :
    T.comparison.f 12 (a, b) - (KComplex.fib T.k).dEq (by decide : (11 : ℤ) + 1 = 12) (c, 0) =
      (0, T.h.f 11 b - T.k.f 11 c) := by
  change (T.g.f 12 a, T.h.f 11 b) -
    (T.C.dEq (by decide : (11 : ℤ) + 1 = 12) c, T.k.f 11 c - T.D.dEq (by decide : (10 : ℤ) + 1 = 11) 0) =
      (0, T.h.f 11 b - T.k.f 11 c)
  simp only [map_zero, sub_zero, Prod.mk_sub_mk, hc, sub_self]
end

end MayerVietoris

end QcrGysinBTMVSourceFactor
