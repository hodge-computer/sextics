import Proposal.QcrGysinBTMVSourceFactor
import Proposal.QcrGysinBTMVImageComplete

/-! Concrete curve Mayer–Vietoris orientation and projection-chart vanishing. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinBT QcrGysinBTFinal QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose
open QcrGysinBTGlobalBridgeSeal QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTMVSource QcrGysinBTMVSourceFactor QcrGysinBTMVImageComplete
open QcrGysinBTNormalCup QcrGysinBinding QcrGysinBindingFinal
open QcrHypersurfaceBridge (sX hX)
open QcrGysinClass (hAmbient hUC)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] supportedDivisorGysin incidenceSupportedCup ambientIncidenceClass
attribute [local irreducible] incidenceMonicSource curveToMonicSupportEnlarge

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement
attribute [local irreducible] projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData

attribute [local implicit_reducible] genericCurveAffineCover projectiveProjectionCover
attribute [local implicit_reducible] ExcisionCoverQuad.toChainSquare
attribute [local implicit_reducible] FinAffineCover.ofIsAffineOpen FinAffineCover.ofOpensFamily Fin.succAbove
namespace QcrGysinBTCurveMVSign

private theorem monicForget_apply
    (z : H_dR_support (j := monicComplementUnion.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12) :
    forgetSupport_monicComplementEquiv z =
      H_dR_support_to_H_dR (j := monicComplementUnion.ι) (sX := sAmbientP5L)
        rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12 z := rfl

attribute [local irreducible] forgetSupport_monicComplementEquiv

/-- The inverse forget-support lift is the enlargement of the actual Gysin class. -/
theorem incidenceMonicSource_eq_enlarge (alpha : H_dR sX hX 4) :
    incidenceMonicSource alpha =
      curveToMonicSupportEnlarge
        (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
          (hProjectiveOpen projectiveCurveComplement) hAmbient hUC
          (incidenceSupportedCup alpha)) := by
  let z := supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
    (hProjectiveOpen projectiveCurveComplement) hAmbient hUC (incidenceSupportedCup alpha)
  have h : ambientIncidenceClass alpha =
      H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
        rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 z := by
    delta ambientIncidenceClass
    apply congrArg (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
      (sX := sAmbientP5L) rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12)
    apply LinearMap.congr_fun
    rfl
  exact forgetSupport_monicComplementEquiv.injective
    ((incidenceMonicSource_forget alpha).trans
      (h.trans ((monicForget_apply _).trans (curveToMonicSupportEnlarge_forget z)).symm))

/-- Both curve opens cover the generic curve. -/
theorem curveOpen_sup : curveOpen0 ⊔ curveOpen1 = ⊤ := by
  apply top_unique
  rw [← genericCurveOpen_cover]
  apply iSup_le
  intro a
  fin_cases a
  · exact le_sup_left
  · exact le_sup_right

private abbrev curveSecondCover : FinAffineCover curveOpen1.toScheme :=
  FinAffineCover.ofOpensFamily (fun a : Fin 2 ↦ genericCurveOpen a ⊓ curveOpen1)
    (fun _ ↦ inf_le_right)
    (fun a ↦ (genericCurveOpen_isAffine a).inf curveOpen1_isAffine)
    (by rw [← iSup_inf_eq, genericCurveOpen_cover, top_inf_eq])

private theorem curveSecondCover_le (a : Fin 2) :
    curveSecondCover.open_ a ≤ curveOpen1.ι ⁻¹ᵁ genericCurveAffineCover.open_ a :=
  fun _ hx ↦ hx.1

/-- The global vertex uses the ordered cover `(curveOpen0, curveOpen1)`.
The second vertex retains its overlap chart so that the square commutes strictly. -/
abbrev curveMVQuad : ExcisionCoverQuad curveOpen0 curveOpen1 where
  CovX := genericCurveAffineCover
  CovU := FinAffineCover.ofIsAffineOpen curveOpen0_isAffine
  CovV := curveSecondCover
  CovUV := FinAffineCover.ofIsAffineOpen (curveOpen0_isAffine.inf curveOpen1_isAffine)
  ρX := fun _ ↦ (0 : Fin 2)
  hρX := fun _ _ hx ↦ hx
  ρV := fun _ ↦ (0 : Fin 2)
  hρV := fun _ x _ ↦ by
    change curveOpen1.ι (genericCurveScheme.homOfLE _ x) ∈ genericCurveOpen 0 ⊓ curveOpen1
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    exact x.property
  πV := id
  hπV := curveSecondCover_le
  πUV := fun _ ↦ (0 : Fin 1)
  hπUV := fun _ x _ ↦ by
    change curveOpen0.ι (genericCurveScheme.homOfLE _ x) ∈ curveOpen0
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    exact x.property.1
  hidx := rfl

private theorem curveOpen_four_subsingleton (W : genericCurveScheme.Opens)
    {V : W.toScheme.Opens} (hV : IsAffineOpen V) :
    Subsingleton (deRhamSec (W.ι ≫ curveToK) V 4) := by
  have : Subsingleton (deRhamSec curveToK (W.ι ''ᵁ V) 4) :=
    ⟨fun x y ↦ (curveAffine_deRham_four_eq_zero (hV.image_of_isOpenImmersion W.ι) x).trans
      (curveAffine_deRham_four_eq_zero (hV.image_of_isOpenImmersion W.ι) y).symm⟩
  exact (deRhamFormEquiv (R := GenericField) _
    (KunnethPullbackAux.secOpenEquiv W.ι curveToK V) 4).symm.injective.subsingleton

/-- Restrict an overlap form to a Čech zero-cocycle on any affine cover. -/
def curveOverlapThreeCocycle (C : FinAffineCover (curveOpen0 ⊓ curveOpen1).toScheme)
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    ClosedCech ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) C 3 0 where
  val := cechAug _ C.open_ ⊤ (fun _ ↦ le_top) 3
    (deRhamMap (secPullback (f := (curveOpen0 ⊓ curveOpen1).ι) rfl
      (show (⊤ : (curveOpen0 ⊓ curveOpen1).toScheme.Opens) ≤
        (curveOpen0 ⊓ curveOpen1).ι ⁻¹ᵁ (curveOpen0 ⊓ curveOpen1) from fun x _ ↦ x.property)) 3 theta)
  cech_closed := LinearMap.congr_fun (cechDiff_comp_cechAug _ _ _ _ _) _
  deRham_closed := by
    funext alpha
    exact (curveOpen_four_subsingleton _ (C.inter_isAffine alpha)).elim _ _

/-- The overlap class in the cover used by the excision square. -/
def curveOverlapThreeClass_on (Q : ExcisionCoverQuad curveOpen0 curveOpen1)
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    (cechDeRhamComplex ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) Q.CovUV).H 3 :=
  (curveOverlapThreeCocycle Q.CovUV theta).toTotalClass

/-- The canonical degree-three de Rham class of an overlap three-form. -/
def curveOverlapThreeClass
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    H_dR ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) ⟨curveMVQuad.CovUV⟩ 3 :=
  H_dR_equiv _ _ _ 3 (curveOverlapThreeClass_on curveMVQuad theta)

private def curvePureCocycle
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    ClosedCech curveToK genericCurveAffineCover 3 1 :=
  ⟨twoOpenCochain theta, twoOpenAltOne_closed 3 (twoOpenAltCochain theta),
    curveThreeCochain_closed_on _ _⟩

private theorem curveSecond_inter_le (alpha : Fin 1 → Fin 2) (ha : alpha 0 = 0) :
    curveSecondCover.inter alpha ≤ curveOpen1.ι ⁻¹ᵁ (curveOpen0 ⊓ curveOpen1) := by
  intro x hx
  have h := opensInter_le curveSecondCover.open_ alpha 0 hx
  change x.val ∈ genericCurveOpen (alpha 0) ⊓ curveOpen1 at h
  change x.val ∈ curveOpen0 ⊓ curveOpen1
  simpa only [ha] using h

private def curveSecondPrimitive
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    cechObj (curveOpen1.ι ≫ curveToK) curveSecondCover.open_ 3 0 := by
  classical
  exact fun alpha ↦ if ha : alpha 0 = (0 : Fin 2) then
    deRhamMap (secPullback (f := curveOpen1.ι) rfl (curveSecond_inter_le alpha ha)) 3 theta
  else 0

private theorem curveRestrict_pull {U V : curveOpen1.toScheme.Opens}
    (hUV : U ≤ V) (hV : V ≤ curveOpen1.ι ⁻¹ᵁ (curveOpen0 ⊓ curveOpen1))
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    deRhamSecRes (curveOpen1.ι ≫ curveToK) hUV 3
      (deRhamMap (secPullback (f := curveOpen1.ι) rfl hV) 3 theta) =
      deRhamMap (secPullback (f := curveOpen1.ι) rfl (hUV.trans hV)) 3 theta := by
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using
    (deRhamSecRes_secPullback (f := curveOpen1.ι) rfl (le_refl _) hUV
      (hUV.trans hV) hV 3 theta)

private theorem curvePull_restrict {T : genericCurveScheme.Opens}
    {U : curveOpen1.toScheme.Opens} (hT : T ≤ curveOpen0 ⊓ curveOpen1)
    (hU : U ≤ curveOpen1.ι ⁻¹ᵁ T)
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    deRhamMap (secPullback (f := curveOpen1.ι) rfl hU) 3
      (deRhamSecRes curveToK hT 3 theta) =
      deRhamMap (secPullback (f := curveOpen1.ι) rfl
        (hU.trans (Scheme.Hom.preimage_mono _ hT))) 3 theta := by
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using
    (deRhamSecRes_secPullback (f := curveOpen1.ι) rfl hT (le_refl U)
      hU (hU.trans (Scheme.Hom.preimage_mono _ hT)) 3 theta).symm

private theorem curveFace_zero : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := rfl
private theorem curveFace_one : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := rfl

private theorem curveSecondInter_le (alpha : Fin 2 → Fin 2) :
    curveSecondCover.inter alpha ≤ curveOpen1.ι ⁻¹ᵁ genericCurveAffineCover.inter alpha := by
  intro x hx
  exact (mem_opensInter _ _ _).mpr (fun k ↦ curveSecondCover_le _ (opensInter_le _ _ k hx))

private theorem curveSecondPrimitive_diff
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    cechDiff (curveOpen1.ι ≫ curveToK) curveSecondCover.open_ 3 0
      (curveSecondPrimitive theta) =
      -familyCechPullback (g := curveOpen1.ι) rfl
        genericCurveAffineCover.open_ curveSecondCover.open_ id
        curveSecondCover_le 3 1 (twoOpenCochain theta) := by
  classical
  funext alpha
  change _ = -(deRhamMap (secPullback (f := curveOpen1.ι) rfl _) 3
    (twoOpenCochain theta (id ∘ alpha)))
  rw [cechDiff]
  change (∑ k : Fin 2, _) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul]
  change Fin 2 → Fin 2 at alpha
  dsimp only [curveSecondPrimitive, twoOpenCochain, Function.comp_def, id_eq]
  have h0 : alpha 0 = 0 ∨ alpha 0 = 1 := by omega
  have h1 : alpha 1 = 0 ∨ alpha 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    simp only [curveFace_zero,
      curveFace_one, h0, h1]
  all_goals simp only [Fin.zero_ne_one, show (1 : Fin 2) ≠ 0 from by decide, ↓reduceDIte, ↓reduceIte,
    map_zero, neg_zero, zero_add, add_zero]
  all_goals simp only [curveRestrict_pull, curvePull_restrict, add_neg_cancel]
  change _ = -((deRhamMap (secPullback (f := curveOpen1.ι) rfl
    (curveSecondInter_le alpha)) 3)
    (-(deRhamSecRes curveToK (twoOpen_inter_le alpha (by omega)) 3 theta)))
  rw [map_neg, neg_neg]
  exact (curvePull_restrict _ _ theta).symm

private theorem curveSecondPrimitive_overlap
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    familyCechPullback
      (g := genericCurveScheme.homOfLE (inf_le_right : curveOpen0 ⊓ curveOpen1 ≤ curveOpen1))
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      curveMVQuad.CovV.open_ curveMVQuad.CovUV.open_ curveMVQuad.ρV curveMVQuad.hρV
      3 0 (curveSecondPrimitive theta) = (curveOverlapThreeCocycle curveMVQuad.CovUV theta).val := by
  classical
  funext alpha
  change deRhamMap (secPullback _ _) 3 (curveSecondPrimitive theta _) = _
  dsimp only [curveSecondPrimitive, curveMVQuad, Function.comp_def]
  simp only [↓reduceDIte]
  change deRhamMap (secPullback _ _) 3 (deRhamMap (secPullback _ _) 3 theta) =
    deRhamSecRes _ _ 3 (deRhamMap (secPullback _ _) 3 theta)
  rw [← deRhamMap_comp_apply]
  change deRhamMap _ 3 theta =
    deRhamMap (secRes ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK)
      (le_top : curveMVQuad.CovUV.inter alpha ≤ ⊤)) 3
      (deRhamMap (secPullback (f := (curveOpen0 ⊓ curveOpen1).ι) rfl _) 3 theta)
  rw [← deRhamMap_comp_apply]
  apply congrArg (fun f ↦ deRhamMap f 3 theta)
  ext t
  change (curveOpen1.ι.appLE _ _ _ ≫ (genericCurveScheme.homOfLE _).appLE _ _ _).hom t =
    ((curveOpen0 ⊓ curveOpen1).ι.appLE _ _ _ ≫ _).hom t
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_map]
  have heq : ∀ (f g : (curveOpen0 ⊓ curveOpen1).toScheme ⟶ genericCurveScheme)
      (h : f = g)
      (hf : curveMVQuad.CovUV.inter alpha ≤ f ⁻¹ᵁ (curveOpen0 ⊓ curveOpen1))
      (hg : curveMVQuad.CovUV.inter alpha ≤ g ⁻¹ᵁ (curveOpen0 ⊓ curveOpen1)),
      (f.appLE _ _ hf).hom t = (g.appLE _ _ hg).hom t := by
    intro f g h hf hg
    subst g
    rfl
  exact heq _ _ (Scheme.homOfLE_ι _ _) _ _

private theorem curveMV_suspension
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    mayerVietorisConnecting (curveMVQuad.toChainSquare curveToK)
      (curveMVQuad.comparison_isQuasiIso curveToK curveOpen_sup) 3
      (curveOverlapThreeClass_on curveMVQuad theta) = -(curvePureCocycle theta).toTotalClass := by
  refine cech_mv_suspension curveToK curveMVQuad curveOpen_sup
    (curveOverlapThreeCocycle _ theta) (curvePureCocycle theta) ?_
    (curveSecondPrimitive theta) ?_ ?_ (curveSecondPrimitive_overlap theta)
  · exact familyCechPullback_zero_of_small_image rfl _ _ _ _
      (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ ↦ (0 : Fin 1)) rfl (by decide)
      (twoOpenCochain theta) (twoOpenCochain_isAlt theta).1
  · funext alpha
    exact (curveOpen_four_subsingleton _ (curveSecondCover.inter_isAffine alpha)).elim _ _
  · change cechDiff (curveOpen1.ι ≫ curveToK) curveSecondCover.open_ 3 0
      (curveSecondPrimitive theta) = (-1 : ℤ)^3 •
        familyCechPullback (g := curveOpen1.ι) rfl genericCurveAffineCover.open_
          curveSecondCover.open_ id curveSecondCover_le 3 1 (twoOpenCochain theta)
    rw [show (-1 : ℤ)^3 = -1 from by decide, neg_one_zsmul]
    exact curveSecondPrimitive_diff theta

attribute [local semireducible] cechDeRhamComplex cechDeRhamBicomplex
attribute [local implicit_reducible] cechDeRhamComplex cechDeRhamBicomplex

private theorem curvePureCocycle_class
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    H_dR_equiv curveToK hCurve genericCurveAffineCover 4
      (curvePureCocycle theta).toTotalClass = curveOverlapClass theta := by
  apply congrArg (H_dR_equiv curveToK hCurve genericCurveAffineCover 4)
  apply congrArg ((cechDeRhamComplex curveToK genericCurveAffineCover).boundariesInCycles 4).mkQ
  apply Subtype.ext
  change (cechDeRhamBicomplex curveToK genericCurveAffineCover).totSingle (p₀ := 3) (q₀ := 1) rfl
    (twoOpenCochain theta) =
    (cechDeRhamBicomplex curveToK genericCurveAffineCover).twoStep 3
      (twoOpenCochain theta) 0
  funext p q hpq
  cases q with
  | zero =>
    have hp : p = 4 := hpq.down
    subst p
    simp [KBicomplex.totSingle, KBicomplex.twoStep]
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 3 := by have := hpq.down; omega
      subst p
      rfl
    | succ q =>
      simp [KBicomplex.totSingle, KBicomplex.twoStep]

/-- The verified multiplier for the positive mapping-fiber boundary. -/
def curveMVSign : GenericFieldˣ := -1

theorem curveMVSign_eq_neg_one : curveMVSign = -1 := rfl

/-- Exact sign for the ordered two-open curve Mayer–Vietoris boundary. -/
theorem curveMV_overlapClass
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    H_dR_equiv curveToK hCurve curveMVQuad.CovX 4
      (mayerVietorisConnecting (curveMVQuad.toChainSquare curveToK)
        (curveMVQuad.comparison_isQuasiIso curveToK curveOpen_sup) 3
        (curveOverlapThreeClass_on curveMVQuad theta)) =
      (curveMVSign : GenericField) • curveOverlapClass theta := by
  rw [curveMV_suspension, map_neg, curvePureCocycle_class]
  simp only [curveMVSign, Units.val_neg, Units.val_one, neg_one_smul]

/-- The coherent intersection cover, transported from the top open to the curve. -/
def curveCoherentCover : FinAffineCover genericCurveScheme := by
  let D := affineIntersectionCoverSystem genericCurveAffineCover
  let e : genericCurveScheme ≅ (D.open_ ⊤).toScheme := by
    have h : D.open_ ⊤ = ⊤ := affineIntersection_open_top genericCurveAffineCover
    rw [h]
    exact (Scheme.topIso genericCurveScheme).symm
  exact regularImmersionCoverPullbackIso e (D.cover ⊤)

/-- The sign identity in the coherent cover presentation of the global class. -/
theorem curveMV_overlapClass_coherent
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    H_dR_equiv curveToK hCurve curveCoherentCover 4
      (coverIso curveToK curveMVQuad.CovX curveCoherentCover 4
        (mayerVietorisConnecting (curveMVQuad.toChainSquare curveToK)
          (curveMVQuad.comparison_isQuasiIso curveToK curveOpen_sup) 3
          (curveOverlapThreeClass_on curveMVQuad theta))) =
      (curveMVSign : GenericField) • curveOverlapClass theta := by
  exact (LinearEquiv.congr_fun
    (H_dR_equiv_comp_coverIso curveToK hCurve curveMVQuad.CovX curveCoherentCover 4)
    _).trans (curveMV_overlapClass theta)

/-- Any morphism of excision squares transports the same verified orientation. -/
theorem curveMV_overlapClass_natural (T : KChainSquare GenericField)
    (j : (curveMVQuad.toChainSquare curveToK).Map T)
    (hT : T.comparison.IsQuasiIso)
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    mayerVietorisConnecting T hT 3 (j.d.mapH 3 (curveOverlapThreeClass_on curveMVQuad theta)) =
      -j.a.mapH 4 (curvePureCocycle theta).toTotalClass := by
  exact (mayerVietorisConnecting_natural j
    (curveMVQuad.comparison_isQuasiIso curveToK curveOpen_sup) hT 3
      (curveOverlapThreeClass_on curveMVQuad theta)).symm.trans
    ((congrArg (j.a.mapH 4) (curveMV_suspension theta)).trans ((j.a.mapH 4).map_neg _))

/-- The actual projection chart in the projective ambient product. -/
abbrev projectionAmbientOpen (a : Fin 2) : ambientP5L.Opens :=
  projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a

theorem projectionAmbientOpen_isAffine (a : Fin 2) :
    IsAffineOpen (projectionAmbientOpen a) :=
  (Proj.isAffineOpen_basicOpen QcrGysinClass.projectiveGrading
    (projectionForms (R := GenericField) a)
    (QcrGysinClass.projectionForms_mem_grading a) Nat.zero_lt_one).preimage projectivePr5

/-- Four actual monic principal opens on an affine ambient open. -/
def ambientMonicComplementCover (W : ambientP5L.Opens) (hW : IsAffineOpen W) :
    FinAffineCover (W.ι ⁻¹ᵁ monicComplementUnion).toScheme :=
  FinAffineCover.ofOpensFamily (fun k : Fin 4 ↦ W.ι ⁻¹ᵁ monicComplementOpen k)
    (fun k ↦ Scheme.Hom.preimage_mono _ (le_iSup monicComplementOpen k))
    (fun k ↦ by
      apply W.ι.isAffineOpen_iff_of_isOpenImmersion.mp
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact hW.inf (monicComplementOpen_isAffine k))
    (by rw [← Scheme.Hom.preimage_iSup]; rfl)

theorem ambientOpen_deRham12_subsingleton (W : ambientP5L.Opens) (hW : IsAffineOpen W)
    (h : Nonempty (FinAffineCover W.toScheme)) :
    Subsingleton (H_dR (W.ι ≫ sAmbientP5L) h 12) := by
  let C := FinAffineCover.ofIsAffineOpen hW
  exact H_dR_subsingleton_above_of_forms (W.ι ≫ sAmbientP5L) C h 7 12 (by change 7 + 1 ≤ 12; decide)
    (fun p hp _ alpha ↦ ambientOpenAffine_forms_subsingleton W (C.inter_isAffine alpha) p hp)

theorem ambientOpen_monicSupport12_subsingleton (W : ambientP5L.Opens) (hW : IsAffineOpen W)
    (h : Nonempty (FinAffineCover W.toScheme))
    (hU : Nonempty (FinAffineCover (W.ι ⁻¹ᵁ monicComplementUnion).toScheme)) :
    Subsingleton (H_dR_support (j := (W.ι ⁻¹ᵁ monicComplementUnion).ι)
      (sX := W.ι ≫ sAmbientP5L) rfl h hU 12) := by
  let C := ambientMonicComplementCover W hW
  let := ambientOpen_deRham12_subsingleton W hW h
  refine support12_vanish_of_fourCover rfl h hU C (by change 4 ≤ 4; decide) ?_
  intro p hp q alpha
  let j := (W.ι ⁻¹ᵁ monicComplementUnion).ι
  have := ambientOpenAffine_forms_subsingleton W
    ((C.inter_isAffine alpha).image_of_isOpenImmersion j) p hp
  exact (deRhamFormEquiv (R := GenericField) _
    (KunnethPullbackAux.secOpenEquiv j (W.ι ≫ sAmbientP5L) (C.inter alpha)) p).symm.injective.subsingleton

/-- The same complement cover used in the frozen coherent projection system. -/
def projectionMonicComplementCover : FinAffineCover projectionMonicComplement.toScheme :=
  regularImmersionCoverPullbackIso
    (projectiveProjectionNeighbourhood.ι.isoImage projectionMonicComplement)
    (Classical.choice (hProjectiveOpen
      (projectiveProjectionNeighbourhood.ι ''ᵁ projectionMonicComplement)))

/-- The coherent inclusion for the actual monic complement. -/
abbrev projectionMonicInclusion :=
  finiteAffineSupportInclusion projectiveProjectionCover projectionMonicComplement
    projectionMonicComplementCover

private theorem projectionNested_forms_subsingleton
    (W : projectiveProjectionNeighbourhood.toScheme.Opens)
    {V : W.toScheme.Opens} (hV : IsAffineOpen V) (p : ℕ) (hp : 7 < p) :
    Subsingleton (deRhamSec (W.ι ≫ projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L) V p) := by
  let f := W.ι ≫ projectiveProjectionNeighbourhood.ι
  have := ambientAffine_forms_subsingleton (hV.image_of_isOpenImmersion f) p hp
  exact (deRhamFormEquiv (R := GenericField) _
    (KunnethPullbackAux.secOpenEquiv f sAmbientP5L V) p).symm.injective.subsingleton

/-- The degree-twelve vanishing at both coherent chart labels. -/
theorem projectionLabel_monicSupport12_subsingleton (a : Fin 2) :
    Subsingleton (projectionMonicInclusion.Support
      (projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
      (affineChartLabel projectiveProjectionCover a) 12) := by
  let D := affineIntersectionCoverSystem projectiveProjectionCover
  let L := affineChartLabel projectiveProjectionCover a
  let O := D.open_ L
  let E := projectionMonicComplement ⊓ O
  have hO : IsAffineOpen O := by
    change IsAffineOpen (finiteBasisOpen (affineIntersectionHom projectiveProjectionCover)
      (affineChartLabel projectiveProjectionCover a))
    rw [affineIntersection_open_chart]
    exact projectiveProjectionCover.isAffine a
  let C : FinAffineCover E.toScheme := FinAffineCover.ofOpensFamily
    (fun k : Fin 4 ↦ O ⊓ projectiveProjectionNeighbourhood.ι ⁻¹ᵁ monicComplementOpen k)
    (fun k ↦ le_inf
      (inf_le_right.trans (Scheme.Hom.preimage_mono _ (le_iSup monicComplementOpen k)))
      inf_le_left)
    (fun k ↦ by
      apply projectiveProjectionNeighbourhood.ι.isAffineOpen_iff_of_isOpenImmersion.mp
      have hi : projectiveProjectionNeighbourhood.ι ''ᵁ
          (O ⊓ projectiveProjectionNeighbourhood.ι ⁻¹ᵁ monicComplementOpen k) =
          (projectiveProjectionNeighbourhood.ι ''ᵁ O) ⊓ monicComplementOpen k := by
        apply Opens.ext
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
        · rintro ⟨⟨y, hy, rfl⟩, hm⟩
          exact ⟨y, ⟨hy, hm⟩, rfl⟩
      rw [hi]
      exact (hO.image_of_isOpenImmersion _).inf (monicComplementOpen_isAffine k))
    (by rw [← inf_iSup_eq, ← Scheme.Hom.preimage_iSup]; exact inf_comm _ _)
  let SC := FinAffineCover.ofIsAffineOpen hO
  have : Subsingleton (H_dR (O.ι ≫ projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
      ⟨D.cover L⟩ 12) :=
    H_dR_subsingleton_above_of_forms _ SC _ 7 12 (by change 7 + 1 ≤ 12; decide)
      (fun p hp _ alpha ↦ projectionNested_forms_subsingleton O (SC.inter_isAffine alpha) p hp)
  exact support12_vanish_of_fourCover _ _ _ C (by change 4 ≤ 4; decide)
    (fun p hp _ alpha ↦ projectionNested_forms_subsingleton E (C.inter_isAffine alpha) p hp)

/-- Ordinary degree twelve vanishes on either actual projection chart. -/
theorem projectionOpen_deRham12_subsingleton (a : Fin 2)
    (h : Nonempty (FinAffineCover (projectionAmbientOpen a).toScheme)) :
    Subsingleton (H_dR ((projectionAmbientOpen a).ι ≫ sAmbientP5L) h 12) :=
  ambientOpen_deRham12_subsingleton _ (projectionAmbientOpen_isAffine a) h

/-- Degree-twelve monic support vanishes on both actual projection charts. -/
theorem projectionOpen_monicSupport12_subsingleton (a : Fin 2)
    (h : Nonempty (FinAffineCover (projectionAmbientOpen a).toScheme))
    (hU : Nonempty (FinAffineCover
      ((projectionAmbientOpen a).ι ⁻¹ᵁ monicComplementUnion).toScheme)) :
    Subsingleton (H_dR_support
      (j := ((projectionAmbientOpen a).ι ⁻¹ᵁ monicComplementUnion).ι)
      (sX := (projectionAmbientOpen a).ι ≫ sAmbientP5L) rfl h hU 12) :=
  ambientOpen_monicSupport12_subsingleton _ (projectionAmbientOpen_isAffine a) h hU

end QcrGysinBTCurveMVSign
