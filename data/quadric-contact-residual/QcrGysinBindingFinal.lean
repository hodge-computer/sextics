import Proposal.QcrGysinBinding

/-!
# Curve trace evaluation and the final supported trace comparison

This module proves the direct curve-trace evaluation on the actual frame, by comparing
pure total curve classes across affine refinements. It also proves supported character
extraction from frame cup evaluations with any unit normalization.

The geometric comparison between Künneth pushforward and the curve trace remains the
explicit `FrameTraceBinding.eval_cup` input. No global Gysin trace comparison is asserted here.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrTraceForm QcrTraceFormInstance QcrCartierNonexact
open QcrGysinBinding QcrGriffithsBridge
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceBridge (sX hX jXOpen_comp_sX hXOpen H4XChi)

namespace QcrGysinBindingFinal

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_cup
attribute [local irreducible] H_dR.addCommGroup H_dR.module H_dR_cast

/-- A pure total curve cocycle is the two-component lift with zero four-form component. -/
def pureCurveCocycle (V : FinAffineCover genericCurveScheme)
    (c : cechObj curveToK V.open_ 3 1)
    (hc : cechDiff curveToK V.open_ 3 1 c = 0) :
    (cechDeRhamComplex curveToK V).cycles 4 :=
  cechDeRhamLift curveToK V 3 c 0 hc
    ((curveThreeCochain_closed_on V c).trans (map_zero _).symm) (map_zero _)

/-- Refinement preserves the pure total representative, including its zero top component. -/
theorem pureCurveCocycle_refinement {U V : FinAffineCover genericCurveScheme}
    (rho : Refinement U V) (c : cechObj curveToK U.open_ 3 1)
    (hc : cechDiff curveToK U.open_ 3 1 c = 0) :
    (refinementMap curveToK U V rho.index rho.le_open).f 4 (pureCurveCocycle U c hc).val =
      (pureCurveCocycle V (rho.cochainMap 3 1 c)
        (by rw [rho.cochainMap_diff, hc, map_zero])).val := by
  funext p q h alpha
  refine (refinementMap_apply curveToK U V rho.index rho.le_open
    4 p q h (pureCurveCocycle U c hc).val alpha).trans ?_
  have hd : p + q = 4 := h.down
  cases q with
  | zero =>
    have hp : p = 4 := by omega
    subst p
    exact (curveAffine_deRham_four_eq_zero
      (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _).trans
        (curveAffine_deRham_four_eq_zero
          (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _).symm
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 3 := by omega
      subst p
      rfl
    | succ q =>
      change deRhamSecRes curveToK _ p 0 = 0
      exact map_zero _

/-- Pure total classes are independent of an affine refinement. -/
theorem curvePureThreeClassOn_refinement {U V : FinAffineCover genericCurveScheme}
    (rho : Refinement U V) (c : cechObj curveToK U.open_ 3 1)
    (hc : cechDiff curveToK U.open_ 3 1 c = 0) :
    curvePureThreeClassOn V (rho.cochainMap 3 1 c)
      (by rw [rho.cochainMap_diff, hc, map_zero]) = curvePureThreeClassOn U c hc := by
  have hm := pureCurveCocycle_refinement rho c hc
  have he := LinearEquiv.congr_fun
    (H_dR_equiv_comp_coverIso curveToK hCurve U V 4)
    ((cechDeRhamComplex curveToK U).mkH 4 (pureCurveCocycle U c hc).val
      (pureCurveCocycle U c hc).property)
  dsimp only [LinearEquiv.trans_apply] at he
  have he' : H_dR_equiv curveToK hCurve V 4
      ((refinementMap curveToK U V rho.index rho.le_open).mapH 4
        ((cechDeRhamComplex curveToK U).mkH 4 (pureCurveCocycle U c hc).val
          (pureCurveCocycle U c hc).property)) = curvePureThreeClassOn U c hc := by
    rw [refinementMap_mapH_eq_coverIso]
    exact he
  refine Eq.trans ?_ he'
  apply congrArg (H_dR_equiv curveToK hCurve V 4)
  apply congrArg ((cechDeRhamComplex curveToK V).boundariesInCycles 4).mkQ
  exact Subtype.ext hm.symm

/-- The Jacobian cover carries its explicit refinement to the two curve charts. -/
def curveJacobianRefinement : Refinement genericCurveAffineCover curveJacobianCover where
  index i := (curveCoverEquiv i).1
  le_open i := curveJacobianOpenPair_le (curveCoverEquiv i).1 (curveCoverEquiv i).2

/-- The overlap is contained in both curve charts whenever its two indices differ. -/
theorem twoOpen_inter_le (alpha : Fin 2 → Fin 2) (h : alpha 0 ≠ alpha 1) :
    genericCurveAffineCover.inter alpha ≤ curveOpen0 ⊓ curveOpen1 := by
  intro x hx
  have h0 : x ∈ QcrCurveIncidence.genericCurveOpen (alpha 0) :=
    opensInter_le genericCurveAffineCover.open_ alpha 0 hx
  have h1 : x ∈ QcrCurveIncidence.genericCurveOpen (alpha 1) :=
    opensInter_le genericCurveAffineCover.open_ alpha 1 hx
  have ha : alpha 0 = 0 ∨ alpha 0 = 1 := by omega
  have hb : alpha 1 = 0 ∨ alpha 1 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (h (ha.trans hb.symm)).elim
  · rw [ha] at h0
    rw [hb] at h1
    exact ⟨h0, h1⟩
  · rw [ha] at h0
    rw [hb] at h1
    exact ⟨h1, h0⟩
  · exact (h (ha.trans hb.symm)).elim

/-- The ordered two-open representative of an overlap form. -/
def twoOpenCochain (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    cechObj curveToK genericCurveAffineCover.open_ 3 1 := fun (alpha : Fin 2 → Fin 2) ↦
  if h : alpha 0 = alpha 1 then 0 else
    if alpha 0 = 0 then deRhamSecRes curveToK (twoOpen_inter_le alpha h) 3 theta
    else -(deRhamSecRes curveToK (twoOpen_inter_le alpha h) 3 theta)

/-- The overlap cochain is alternating. -/
theorem twoOpenCochain_isAlt
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    IsAltCech curveToK genericCurveAffineCover.open_ (twoOpenCochain theta) := by
  constructor
  · intro alpha h
    change Fin 2 → Fin 2 at alpha
    have ha : alpha 0 = alpha 1 := by
      by_contra hn
      apply h
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    simp only [twoOpenCochain, ha, dite_eq_left]
  · intro alpha sigma
    change Fin 2 → Fin 2 at alpha
    have hs : sigma = 1 ∨ sigma = Equiv.swap 0 1 := by
      have : ∀ s : Equiv.Perm (Fin 2), s = 1 ∨ s = Equiv.swap 0 1 := by decide
      exact this sigma
    rcases hs with rfl | rfl
    · change twoOpenCochain theta alpha =
        (1 : ℤ) • deRhamSecRes curveToK (le_refl _) 3 (twoOpenCochain theta alpha)
      rw [one_zsmul]
      exact (LinearMap.congr_fun (deRhamSecRes_id curveToK _ 3) _).symm
    · have ha : alpha 0 = 0 ∨ alpha 0 = 1 := by omega
      have hb : alpha 1 = 0 ∨ alpha 1 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb
      all_goals
        have he : alpha = ![alpha 0, alpha 1] := by
          funext i
          fin_cases i <;> rfl
        rw [ha, hb] at he
        subst alpha
      · change (0 : deRhamSec curveToK _ 3) =
          (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) • deRhamSecRes curveToK _ 3 0
        rw [map_zero, smul_zero]
      · change -(deRhamSecRes curveToK _ 3 theta) =
          (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) •
            deRhamSecRes curveToK _ 3 (deRhamSecRes curveToK _ 3 theta)
        rw [deRhamSecRes_comp_apply]
        simp only [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide),
          Units.val_neg, Units.val_one, neg_one_zsmul]
      · change deRhamSecRes curveToK _ 3 theta =
          (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) •
            deRhamSecRes curveToK _ 3 (-(deRhamSecRes curveToK _ 3 theta))
        rw [map_neg, deRhamSecRes_comp_apply]
        simp only [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide),
          Units.val_neg, Units.val_one, neg_one_zsmul, neg_neg]
      · change (0 : deRhamSec curveToK _ 3) =
          (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) • deRhamSecRes curveToK _ 3 0
        rw [map_zero, smul_zero]

/-- The normalized two-open representative is automatically a Čech cocycle. -/
def twoOpenAltCochain (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    cechAltSubmodule curveToK genericCurveAffineCover.open_ 3 1 :=
  ⟨twoOpenCochain theta, twoOpenCochain_isAlt theta⟩

/-- A three-form Čech coboundary is a total boundary because four-forms vanish. -/
theorem pureCurve_boundary (V : FinAffineCover genericCurveScheme)
    (b : cechObj curveToK V.open_ 3 0) :
    (cechDeRhamBicomplex curveToK V).totD 3
      ((cechDeRhamBicomplex curveToK V).twoStep 2 0 (-b)) =
        (cechDeRhamBicomplex curveToK V).twoStep 3
          (cechDiff curveToK V.open_ 3 0 b) 0 := by
  funext p q h
  have hd : p + q = 4 := h.down
  have hp : p ≤ 4 := by omega
  have hq : q ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> try omega
  · change (0 : cechObj curveToK V.open_ 0 4) +
      (1 : ℤ) • cechDiff curveToK V.open_ 0 3 0 = 0
    simp only [map_zero, smul_zero, zero_add]
  · change cechDeRhamDH curveToK V 0 3 0 +
      (-1 : ℤ) ^ 1 • cechDiff curveToK V.open_ 1 2 0 = 0
    simp only [map_zero, smul_zero, zero_add]
  · change cechDeRhamDH curveToK V 1 2 0 +
      (-1 : ℤ) ^ 2 • cechDiff curveToK V.open_ 2 1 0 = 0
    simp only [map_zero, smul_zero, zero_add]
  · change cechDeRhamDH curveToK V 2 1 0 +
      (-1 : ℤ) ^ 3 • cechDiff curveToK V.open_ 3 0 ((-1 : ℤ) ^ 2 • (-b)) = _
    simp only [map_zero, zero_add, neg_one_sq, one_zsmul, map_neg]
    norm_num
    rfl
  · funext alpha
    exact (curveAffine_deRham_four_eq_zero
      (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _).trans
        (curveAffine_deRham_four_eq_zero
          (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _).symm

/-- Pure total classes identify three-form cocycles differing by a Čech coboundary. -/
theorem curvePureThreeClassOn_eq_of_coboundary (V : FinAffineCover genericCurveScheme)
    (c d : cechObj curveToK V.open_ 3 1)
    (hc : cechDiff curveToK V.open_ 3 1 c = 0)
    (hd : cechDiff curveToK V.open_ 3 1 d = 0)
    (b : cechObj curveToK V.open_ 3 0)
    (h : c - d = cechDiff curveToK V.open_ 3 0 b) :
    curvePureThreeClassOn V c hc = curvePureThreeClassOn V d hd := by
  apply congrArg (H_dR_equiv curveToK hCurve V 4)
  apply ((cechDeRhamComplex curveToK V).mkH_eq_mkH_iff 4 _ _ _ _).mpr
  apply ((cechDeRhamComplex curveToK V).mem_boundaries_succ_iff 3 _).mpr
  refine ⟨(cechDeRhamBicomplex curveToK V).twoStep 2 0 (-b), ?_⟩
  refine (pureCurve_boundary V b).trans ?_
  rw [← h]
  funext p q hpq
  have hn : p + q = 4 := hpq.down
  cases q with
  | zero =>
    have hp : p = 4 := by omega
    subst p
    funext alpha
    exact (curveAffine_deRham_four_eq_zero
      (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _).trans
        (curveAffine_deRham_four_eq_zero
          (IsAffineOpen.iInf fun i ↦ V.isAffine (alpha i)) _).symm
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 3 := by omega
      subst p
      rfl
    | succ q =>
      change (0 : cechObj curveToK V.open_ p (q + 2)) = 0 - 0
      exact (sub_self _).symm

/-- The two affine splitting cochains, indexed by the original curve charts. -/
def liftSplitting {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) (s : Fin 2) :
    cechObj curveToK (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s) 3 0 := by
  refine Fin.cases L.b₀ (fun j ↦ ?_) s
  exact Fin.cases L.binf (fun k ↦ Fin.elim0 k) j

/-- Each splitting has the original three-form cocycle as its Čech differential. -/
theorem liftSplitting_diff {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) (s : Fin 2) :
    cechDiff curveToK (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s) 3 0
      (liftSplitting L s) = cechRes curveToK (fun _ ↦ inf_le_left) 3 1 c := by
  fin_cases s
  · exact L.hb₀
  · exact L.hbinf

/-- Evaluate a splitting after restriction to any open contained in its chart. -/
def liftValue {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) (s : Fin 2)
    (i : Fin V.m) {T : genericCurveScheme.Opens} (hi : T ≤ V.open_ i)
    (hs : T ≤ QcrCurveIncidence.genericCurveOpen s) : deRhamSec curveToK T 3 :=
  deRhamSecRes curveToK (le_iInf fun _ ↦ le_inf hi hs) 3
    (liftSplitting L s (fun _ ↦ i))

/-- Splitting evaluations commute with further restriction. -/
theorem liftValue_res {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) (s : Fin 2)
    (i : Fin V.m) {T T' : genericCurveScheme.Opens} (h : T' ≤ T)
    (hi : T ≤ V.open_ i) (hs : T ≤ QcrCurveIncidence.genericCurveOpen s) :
    deRhamSecRes curveToK h 3 (liftValue L s i hi hs) =
      liftValue L s i (h.trans hi) (h.trans hs) :=
  deRhamSecRes_comp_apply curveToK _ _ 3 _

/-- The difference of two splitting values is the restricted original cocycle. -/
theorem liftValue_difference {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) (s : Fin 2)
    (alpha : Fin 2 → Fin V.m) {T : genericCurveScheme.Opens}
    (hi : T ≤ V.inter alpha) (hs : T ≤ QcrCurveIncidence.genericCurveOpen s) :
    liftValue L s (alpha 1) (hi.trans (opensInter_le V.open_ alpha 1)) hs -
      liftValue L s (alpha 0) (hi.trans (opensInter_le V.open_ alpha 0)) hs =
        deRhamSecRes curveToK hi 3 (c alpha) := by
  have hT : T ≤ opensInter
      (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s) alpha :=
    le_iInf fun k ↦ le_inf (hi.trans (opensInter_le V.open_ alpha k)) hs
  have h := congrArg (deRhamSecRes curveToK hT 3)
    (congrFun (liftSplitting_diff L s) alpha)
  change deRhamSecRes curveToK hT 3
    (∑ k : Fin 2, (-1 : ℤ) ^ k.val • deRhamSecRes curveToK _ 3
      (liftSplitting L s (alpha ∘ k.succAbove))) = _ at h
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul, map_add, map_neg, deRhamSecRes_comp_apply] at h
  have h0 : alpha ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 ↦ alpha 1 := by
    funext i
    exact congrArg alpha (by fin_cases i; rfl)
  have h1 : alpha ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 ↦ alpha 0 := by
    funext i
    exact congrArg alpha (by fin_cases i; rfl)
  change deRhamSecRes curveToK _ 3 (liftSplitting L s (alpha ∘ (0 : Fin 2).succAbove)) +
      -(deRhamSecRes curveToK _ 3 (liftSplitting L s (alpha ∘ (1 : Fin 2).succAbove))) =
        deRhamSecRes curveToK hT 3 (deRhamSecRes curveToK _ 3 (c alpha)) at h
  rw [deRhamSecRes_comp_apply] at h
  have e0 := deRhamSecRes_cech_congr curveToK
    (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s)
    (liftSplitting L s) h0
    (hT.trans (opensInter_le_face
      (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s) alpha 0))
    (le_iInf fun _ ↦ le_inf (hi.trans (opensInter_le V.open_ alpha 1)) hs)
  have e1 := deRhamSecRes_cech_congr curveToK
    (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s)
    (liftSplitting L s) h1
    (hT.trans (opensInter_le_face
      (fun i ↦ V.open_ i ⊓ QcrCurveIncidence.genericCurveOpen s) alpha 1))
    (le_iInf fun _ ↦ le_inf (hi.trans (opensInter_le V.open_ alpha 0)) hs)
  convert! (congrArg₂ (fun x y ↦ x + -y) e0.symm e1.symm).trans h using 1
  simp only [liftValue, sub_eq_add_neg]
  rfl

/-- On the overlap, changing the affine splitting subtracts the overlap form. -/
theorem liftValue_switch {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c)
    (i : Fin V.m) {T : genericCurveScheme.Opens} (hi : T ≤ V.open_ i)
    (h0 : T ≤ curveOpen0) (h1 : T ≤ curveOpen1) :
    liftValue L 0 i hi h0 - liftValue L 1 i hi h1 =
      deRhamSecRes curveToK (le_inf h0 h1) 3 L.θ₀inf := by
  have hT : T ≤ opensInter (fun j ↦ V.open_ j ⊓ (curveOpen0 ⊓ curveOpen1))
      (fun _ : Fin 1 ↦ i) := le_iInf fun _ ↦ le_inf hi (le_inf h0 h1)
  have h := congrArg (deRhamSecRes curveToK hT 3)
    (congrFun L.hθ (fun _ ↦ i))
  change deRhamSecRes curveToK hT 3 (deRhamSecRes curveToK _ 3 L.θ₀inf) =
    deRhamSecRes curveToK hT 3
      (deRhamSecRes curveToK _ 3 (L.b₀ (fun _ ↦ i)) -
        deRhamSecRes curveToK _ 3 (L.binf (fun _ ↦ i))) at h
  rw [map_sub, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply,
    deRhamSecRes_comp_apply] at h
  exact h.symm

/-- Choose the splitting on the two-open chart containing each refined open. -/
def chosenSplitting {V : FinAffineCover genericCurveScheme}
    (rho : Refinement genericCurveAffineCover V) {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) :
    cechObj curveToK V.open_ 3 0 := fun alpha ↦
  liftValue L (rho.index (alpha 0)) (alpha 0) (opensInter_le V.open_ alpha 0)
    ((opensInter_le V.open_ alpha 0).trans (rho.le_open (alpha 0)))

/-- The chosen splitting differential is the difference of its restricted values. -/
theorem chosenSplitting_diff {V : FinAffineCover genericCurveScheme}
    (rho : Refinement genericCurveAffineCover V) {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c)
    (alpha : Fin 2 → Fin V.m) :
    cechDiff curveToK V.open_ 3 0 (chosenSplitting rho L) alpha =
      liftValue L (rho.index (alpha 1)) (alpha 1) (opensInter_le V.open_ alpha 1)
        ((opensInter_le V.open_ alpha 1).trans (rho.le_open (alpha 1))) -
      liftValue L (rho.index (alpha 0)) (alpha 0) (opensInter_le V.open_ alpha 0)
        ((opensInter_le V.open_ alpha 0).trans (rho.le_open (alpha 0))) := by
  change (∑ k : Fin 2, (-1 : ℤ) ^ k.val • deRhamSecRes curveToK _ 3
    (chosenSplitting rho L (alpha ∘ k.succAbove))) = _
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul]
  change deRhamSecRes curveToK _ 3 (liftValue L (rho.index (alpha 1)) (alpha 1) _ _) +
    -(deRhamSecRes curveToK _ 3 (liftValue L (rho.index (alpha 0)) (alpha 0) _ _)) = _
  rw [sub_eq_add_neg]
  exact congrArg₂ (fun x y ↦ x + -y)
    (deRhamSecRes_comp_apply curveToK _ _ 3 _)
    (deRhamSecRes_comp_apply curveToK _ _ 3 _)

/-- Equal chart indices give a zero overlap value. -/
theorem twoOpenCochain_res_same
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3)
    (alpha : Fin 2 → Fin 2) {T : genericCurveScheme.Opens}
    (h : T ≤ genericCurveAffineCover.inter alpha) (he : alpha 0 = alpha 1) :
    deRhamSecRes curveToK h 3 (twoOpenCochain theta alpha) = 0 := by
  have hz : twoOpenCochain theta alpha = 0 := dite_eq_left he
  exact (congrArg (deRhamSecRes curveToK h 3) hz).trans (map_zero _)

/-- The ordered overlap has positive residue sign. -/
theorem twoOpenCochain_res_zero_one
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3)
    (alpha : Fin 2 → Fin 2) {T : genericCurveScheme.Opens}
    (h : T ≤ genericCurveAffineCover.inter alpha)
    (ha : alpha 0 = 0) (hb : alpha 1 = 1) (hT : T ≤ curveOpen0 ⊓ curveOpen1) :
    deRhamSecRes curveToK h 3 (twoOpenCochain theta alpha) =
      deRhamSecRes curveToK hT 3 theta := by
  have he : alpha = ![0, 1] := by funext i; fin_cases i <;> assumption
  subst alpha
  exact deRhamSecRes_comp_apply curveToK _ _ 3 theta

/-- Reversing the ordered overlap reverses its residue sign. -/
theorem twoOpenCochain_res_one_zero
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3)
    (alpha : Fin 2 → Fin 2) {T : genericCurveScheme.Opens}
    (h : T ≤ genericCurveAffineCover.inter alpha)
    (ha : alpha 0 = 1) (hb : alpha 1 = 0) (hT : T ≤ curveOpen0 ⊓ curveOpen1) :
    deRhamSecRes curveToK h 3 (twoOpenCochain theta alpha) =
      -(deRhamSecRes curveToK hT 3 theta) := by
  have he : alpha = ![1, 0] := by funext i; fin_cases i <;> assumption
  subst alpha
  change deRhamSecRes curveToK h 3 (-(deRhamSecRes curveToK _ 3 theta)) = _
  rw [map_neg]
  exact congrArg Neg.neg (deRhamSecRes_comp_apply curveToK _ _ 3 theta)

/-- The chart index of a splitting value may be transported along an equality. -/
theorem liftValue_chart {V : FinAffineCover genericCurveScheme}
    {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) {s t : Fin 2}
    (hst : s = t) (i : Fin V.m) {T : genericCurveScheme.Opens} (hi : T ≤ V.open_ i)
    (hs : T ≤ QcrCurveIncidence.genericCurveOpen s)
    (ht : T ≤ QcrCurveIncidence.genericCurveOpen t) :
    liftValue L s i hi hs = liftValue L t i hi ht := by
  subst t
  rfl

/-- The original cocycle and the refined overlap cocycle differ by a coboundary. -/
theorem chosenSplitting_coboundary {V : FinAffineCover genericCurveScheme}
    (rho : Refinement genericCurveAffineCover V) {c : cechObj curveToK V.open_ 3 1}
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) :
    c - rho.cochainMap 3 1 (twoOpenCochain L.θ₀inf) =
      cechDiff curveToK V.open_ 3 0 (chosenSplitting rho L) := by
  funext alpha
  have hd := chosenSplitting_diff rho L alpha
  have hs0 : V.inter alpha ≤ QcrCurveIncidence.genericCurveOpen (rho.index (alpha 0)) :=
    (opensInter_le V.open_ alpha 0).trans (rho.le_open (alpha 0))
  have hs1 : V.inter alpha ≤ QcrCurveIncidence.genericCurveOpen (rho.index (alpha 1)) :=
    (opensInter_le V.open_ alpha 1).trans (rho.le_open (alpha 1))
  have ha : rho.index (alpha 0) = (0 : Fin 2) ∨ rho.index (alpha 0) = (1 : Fin 2) :=
    (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) _
  have hb : rho.index (alpha 1) = (0 : Fin 2) ∨ rho.index (alpha 1) = (1 : Fin 2) :=
    (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) _
  change c alpha - deRhamSecRes curveToK (rho.inter_le alpha) 3
    (twoOpenCochain L.θ₀inf (rho.index ∘ alpha)) = _
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have h0 : V.inter alpha ≤ curveOpen0 := by simpa only [ha] using hs0
    have d := liftValue_difference L 0 alpha le_rfl h0
    rw [deRhamSecRes_id] at d
    have e0 := liftValue_chart L ha (alpha 0) (opensInter_le V.open_ alpha 0) hs0 h0
    have e1 := liftValue_chart L hb (alpha 1) (opensInter_le V.open_ alpha 1) hs1 h0
    rw [e0, e1] at hd
    have he := twoOpenCochain_res_same L.θ₀inf (rho.index ∘ alpha)
      (rho.inter_le alpha) (ha.trans hb.symm)
    refine (congrArg (fun x : deRhamSec curveToK (V.inter alpha) 3 ↦ c alpha - x)
      he).trans ?_
    exact (sub_zero _).trans (d.symm.trans hd.symm)
  · have h0 : V.inter alpha ≤ curveOpen0 := by simpa only [ha] using hs0
    have h1 : V.inter alpha ≤ curveOpen1 := by simpa only [hb] using hs1
    have d := liftValue_difference L 0 alpha le_rfl h0
    rw [deRhamSecRes_id] at d
    have e0 := liftValue_chart L ha (alpha 0) (opensInter_le V.open_ alpha 0) hs0 h0
    have e1 := liftValue_chart L hb (alpha 1) (opensInter_le V.open_ alpha 1) hs1 h1
    rw [e0, e1] at hd
    have sw := liftValue_switch L (alpha 1) (opensInter_le V.open_ alpha 1) h0 h1
    have he := twoOpenCochain_res_zero_one L.θ₀inf (rho.index ∘ alpha)
      (rho.inter_le alpha) ha hb (le_inf h0 h1)
    refine (congrArg (fun x : deRhamSec curveToK (V.inter alpha) 3 ↦ c alpha - x)
      he).trans ?_
    refine (congrArg₂ (fun x y ↦ x - y) d.symm sw.symm).trans ?_
    refine Eq.trans ?_ hd.symm
    abel
  · have h1 : V.inter alpha ≤ curveOpen1 := by simpa only [ha] using hs0
    have h0 : V.inter alpha ≤ curveOpen0 := by simpa only [hb] using hs1
    have d := liftValue_difference L 1 alpha le_rfl h1
    rw [deRhamSecRes_id] at d
    have e0 := liftValue_chart L ha (alpha 0) (opensInter_le V.open_ alpha 0) hs0 h1
    have e1 := liftValue_chart L hb (alpha 1) (opensInter_le V.open_ alpha 1) hs1 h0
    rw [e0, e1] at hd
    have sw := liftValue_switch L (alpha 1) (opensInter_le V.open_ alpha 1) h0 h1
    have he := twoOpenCochain_res_one_zero L.θ₀inf (rho.index ∘ alpha)
      (rho.inter_le alpha) ha hb (le_inf h0 h1)
    refine (congrArg (fun x : deRhamSec curveToK (V.inter alpha) 3 ↦ c alpha - x)
      he).trans ?_
    refine (congrArg₂ (fun x y ↦ x - -y) d.symm sw.symm).trans ?_
    refine Eq.trans ?_ hd.symm
    abel
  · have h1 : V.inter alpha ≤ curveOpen1 := by simpa only [ha] using hs0
    have d := liftValue_difference L 1 alpha le_rfl h1
    rw [deRhamSecRes_id] at d
    have e0 := liftValue_chart L ha (alpha 0) (opensInter_le V.open_ alpha 0) hs0 h1
    have e1 := liftValue_chart L hb (alpha 1) (opensInter_le V.open_ alpha 1) hs1 h1
    rw [e0, e1] at hd
    have he := twoOpenCochain_res_same L.θ₀inf (rho.index ∘ alpha)
      (rho.inter_le alpha) (ha.trans hb.symm)
    refine (congrArg (fun x : deRhamSec curveToK (V.inter alpha) 3 ↦ c alpha - x)
      he).trans ?_
    exact (sub_zero _).trans (d.symm.trans hd.symm)

/-- A normalized overlap cochain has the residue of its original overlap form. -/
theorem twoOpenCochain_lift_residue
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3)
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 genericCurveAffineCover.open_ 3
      (twoOpenCochain theta)) :
    concreteCurveResidue.residue L.θ₀inf = concreteCurveResidue.residue theta := by
  let : NeZero genericCurveAffineCover.m := ⟨by decide⟩
  have hi : curveOpen0 ⊓ curveOpen1 ≤ genericCurveAffineCover.inter ![0, 1] := by
    refine le_iInf fun i ↦ ?_
    fin_cases i
    · exact inf_le_left
    · exact inf_le_right
  have d0 := liftValue_difference L 1 ![0, 1] hi inf_le_right
  have et := twoOpenCochain_res_zero_one theta ![0, 1] hi rfl rfl le_rfl
  have d : liftValue L 1 1 inf_le_right inf_le_right -
      liftValue L 1 0 inf_le_left inf_le_right = theta :=
    d0.trans (et.trans (LinearMap.congr_fun (deRhamSecRes_id curveToK _ 3) theta))
  have sw : liftValue L 0 0 inf_le_left inf_le_left -
      liftValue L 1 0 inf_le_left inf_le_right = L.θ₀inf :=
    (liftValue_switch L 0 inf_le_left inf_le_left inf_le_right).trans
      (LinearMap.congr_fun (deRhamSecRes_id curveToK _ 3) L.θ₀inf)
  have h0 : concreteCurveResidue.residue (liftValue L 0 0 inf_le_left inf_le_left) = 0 :=
    (congrArg concreteCurveResidue.residue
      (liftValue_res L 0 0 inf_le_left le_rfl le_rfl)).symm.trans
        (concreteCurveResidue.regular₀ _)
  have h1 : concreteCurveResidue.residue (liftValue L 1 1 inf_le_right inf_le_right) = 0 :=
    (congrArg concreteCurveResidue.residue
      (liftValue_res L 1 1 inf_le_right le_rfl le_rfl)).symm.trans
        (concreteCurveResidue.regularInf _)
  calc
    _ = concreteCurveResidue.residue
        (liftValue L 0 0 inf_le_left inf_le_left -
          liftValue L 1 0 inf_le_left inf_le_right) :=
      congrArg concreteCurveResidue.residue sw.symm
    _ = -(concreteCurveResidue.residue (liftValue L 1 0 inf_le_left inf_le_right)) := by
      exact (map_sub concreteCurveResidue.residue _ _).trans
        ((congrArg (fun x ↦ x - concreteCurveResidue.residue
          (liftValue L 1 0 inf_le_left inf_le_right)) h0).trans (zero_sub _))
    _ = concreteCurveResidue.residue
        (liftValue L 1 1 inf_le_right inf_le_right -
          liftValue L 1 0 inf_le_left inf_le_right) := by
      exact ((map_sub concreteCurveResidue.residue _ _).trans
        ((congrArg (fun x ↦ x - concreteCurveResidue.residue
          (liftValue L 1 0 inf_le_left inf_le_right)) h1).trans (zero_sub _))).symm
    _ = _ := congrArg concreteCurveResidue.residue d

/-- Inclusion of a pure alternating cocycle preserves its total class and trace. -/
theorem curveTrace_dR_pure_alt
    (c : cechAltSubmodule curveToK genericCurveAffineCover.open_ 3 1) :
    curveTrace_dR (curvePureThreeClassOn genericCurveAffineCover c.val
      (twoOpenAltOne_closed 3 c)) =
        curveTraceClass genericCurveAffineCover (twoOpenAltOneClass 3 c) := by
  let B := cechAltBicomplex curveToK genericCurveAffineCover
  let z := B.twoStep 3 c 0
  have hz : (cechAltComplex curveToK genericCurveAffineCover).d 4 z = 0 :=
    B.twoStep_closed 3 c 0 (Subtype.ext (twoOpenAltOne_closed 3 c))
      (Subtype.ext ((curveThreeCochain_closed_on genericCurveAffineCover c.val).trans
        (map_zero _).symm)) (map_zero _)
  have he : curvePureThreeClassOn genericCurveAffineCover c.val (twoOpenAltOne_closed 3 c) =
      H_dR_equiv curveToK hCurve genericCurveAffineCover 4
        ((cechAltIncl curveToK genericCurveAffineCover).mapH 4
          ((cechAltComplex curveToK genericCurveAffineCover).mkH 4 z hz)) := by
    apply congrArg (H_dR_equiv curveToK hCurve genericCurveAffineCover 4)
    apply congrArg ((cechDeRhamComplex curveToK genericCurveAffineCover).boundariesInCycles 4).mkQ
    apply Subtype.ext
    funext p q hpq
    have hn : p + q = 4 := hpq.down
    cases q with
    | zero =>
      have hp : p = 4 := by omega
      subst p
      rfl
    | succ q =>
      cases q with
      | zero =>
        have hp : p = 3 := by omega
        subst p
        rfl
      | succ q => rfl
  exact (congrArg curveTrace_dR he).trans (curveTrace_dR_mkH z hz)

/-- The direct trace of the normalized pure overlap class is its affine residue class. -/
theorem curveTrace_dR_twoOpenCochain
    (theta : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    curveTrace_dR (curvePureThreeClassOn genericCurveAffineCover (twoOpenCochain theta)
      (twoOpenAltOne_closed 3 (twoOpenAltCochain theta))) =
        embedP (concreteCurveResidue.residue theta) := by
  let L := Classical.choice (exists_twoOpen_overlap_form curveToK
    curveOpen0_isAffine curveOpen1_isAffine genericCurveAffineCover.open_
    genericCurveAffineCover.isAffine genericCurveAffineCover.covers 3 (twoOpenCochain theta)
    (twoOpenAltOne_closed 3 (twoOpenAltCochain theta)))
  exact (curveTrace_dR_pure_alt (twoOpenAltCochain theta)).trans
    ((curveTraceClass_mkH genericCurveAffineCover (twoOpenCochain theta)
      (twoOpenAltOne_closed 3 (twoOpenAltCochain theta)) L).trans
        (congrArg embedP (twoOpenCochain_lift_residue theta L)))

/-- The pure class on a refined cover equals its two-open overlap representative. -/
theorem curvePureThreeClassOn_eq_twoOpen {V : FinAffineCover genericCurveScheme}
    (rho : Refinement genericCurveAffineCover V) (c : cechObj curveToK V.open_ 3 1)
    (hc : cechDiff curveToK V.open_ 3 1 c = 0)
    (L : TwoOpenLift curveToK curveOpen0 curveOpen1 V.open_ 3 c) :
    curvePureThreeClassOn V c hc =
      curvePureThreeClassOn genericCurveAffineCover (twoOpenCochain L.θ₀inf)
        (twoOpenAltOne_closed 3 (twoOpenAltCochain L.θ₀inf)) := by
  have ht : cechDiff curveToK genericCurveAffineCover.open_ 3 1
      (twoOpenCochain L.θ₀inf) = 0 := twoOpenAltOne_closed 3 (twoOpenAltCochain L.θ₀inf)
  exact (curvePureThreeClassOn_eq_of_coboundary V c
    (rho.cochainMap 3 1 (twoOpenCochain L.θ₀inf)) hc
    (by
      exact (rho.cochainMap_diff 3 1 _).trans
        ((congrArg (rho.cochainMap 3 2) ht).trans (map_zero _))) (chosenSplitting rho L)
    (chosenSplitting_coboundary rho L)).trans
      (curvePureThreeClassOn_refinement rho (twoOpenCochain L.θ₀inf) ht)

/-- The unconditional direct curve trace evaluates the actual pulled-back frame. -/
theorem curveTrace_dR_pullbackGamma (a : Fin 33) :
    curveTrace_dR (curveFrameClass a) = embedP (concreteTraceForm a) := by
  have he := curvePureThreeClassOn_eq_twoOpen curveJacobianRefinement (pullbackGamma a)
    (pullbackGamma_closed a) (pullbackGammaClosedTwoOpenLift a).toTwoOpenLift
  exact (congrArg curveTrace_dR he).trans
    ((curveTrace_dR_twoOpenCochain (pullbackGammaClosedTwoOpenLift a).θ₀inf).trans
      (pullbackGammaClosedTwoOpenLift_residue a))

/-- The direct curve trace detects exactly the nonzero concrete trace classes. -/
theorem curveTrace_dR_curveFrameClass_ne_zero_iff (a : Fin 33) :
    curveTrace_dR (curveFrameClass a) ≠ 0 ↔ concreteTraceFormClass a ≠ 0 := by
  rw [curveTrace_dR_pullbackGamma]
  exact embedP_concreteTraceForm_ne_zero_iff a

/-- A nonzero trace form class already detects a nonzero total curve class. -/
theorem curveFrameClass_ne_zero (a : Fin 33) (ha : concreteTraceFormClass a ≠ 0) :
    curveFrameClass a ≠ 0 := by
  intro hz
  exact ((curveTrace_dR_curveFrameClass_ne_zero_iff a).mpr ha)
    ((congrArg curveTrace_dR hz).trans (map_zero _))

/-- Multiplication by a unit does not change whether a concrete trace class vanishes. -/
theorem unit_smul_embedP_concreteTraceForm_ne_zero_iff (c : GenericFieldˣ) (a : Fin 33) :
    (c : GenericField) • embedP (concreteTraceForm a) ≠ 0 ↔
      concreteTraceFormClass a ≠ 0 := by
  rw [smul_ne_zero_iff]
  exact (and_iff_right c.ne_zero).trans (embedP_concreteTraceForm_ne_zero_iff a)

/-- The frame cup evaluation needed for extraction, with a unit normalization.
This is the global trace comparison to be supplied by the geometric Gysin construction. -/
structure FrameTraceBinding
    (tauX : H_dR sX hX 8 →ₗ[GenericField] GenericField)
    (alphaFrame : Fin 33 → H_dR sX hX 4)
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6) where
  normalization : GenericFieldˣ
  eval_cup : ∀ a : Fin 33,
    kunnethPushforward ambientProductData hP hX hAmbient 2 8 tauX
      (H_dR_cup sAmbientXL hAmbient 6 4
        (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL)
          rfl hAmbient hUC 6 gammaSupp)
        (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 (alphaFrame a))) =
      (normalization : GenericField) • embedP (concreteTraceForm a)

/-- Frame evaluations alone give the supported character eigenvector; a supported
residue functional on all degree-ten classes is unnecessary for this implication. -/
theorem exists_nonzero_supported_chi_eigenvector_of_frameTraceBinding
    (tauX : H_dR sX hX 8 →ₗ[GenericField] GenericField)
    (htau : ∀ (g : Symmetry.H) (x : H_dR sX hX 8),
      tauX (QcrHypersurfaceBridge.H_X_Rep 8 g x) = tauX x)
    (alphaFrame : Fin 33 → H_dR sX hX 4)
    (halpha : ∀ a : Fin 33, alphaFrame a ∈ H4XChi)
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (binding : FrameTraceBinding tauX alphaFrame gammaSupp)
    (hnonzero : ∃ a : Fin 33, concreteTraceFormClass a ≠ 0) :
    ∃ beta : H_dR sX hX 4, beta ≠ 0 ∧ beta ∈ H4XChi ∧
      H_dR_pullback jXOpen_comp_sX hXOpen hX 4 beta = 0 := by
  obtain ⟨a, ha⟩ := hnonzero
  obtain ⟨beta, hbeta, hproj, hvan, _⟩ :=
    exists_nonzero_supported_eigenvector_of_trace_ne_zero
      (K := GenericField) (sP := sP) (sX := sX) (sM := sAmbientXL)
      (sU := QcrHypersurfaceBridge.sXOpen)
      (sMU := ambientDivisorComplement.ι ≫ sAmbientXL)
      ambientProductData ambientOpenProductData ambientOpenProductHom rfl
      hP hX hAmbient hXOpen hAmbientDivisorComplement 2 4 4 8 rfl tauX
      (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL)
        rfl hAmbient hUC 6 gammaSupp) (alphaFrame a)
      (curveSupportedClass_restrict_UG_eq_zero gammaSupp)
      ((binding.normalization : GenericField) • embedP (concreteTraceForm a))
      (by
        simp only [H_dR_cast_refl, LinearEquiv.refl_apply]
        convert! binding.eval_cup a using 1)
      ((unit_smul_embedP_concreteTraceForm_ne_zero_iff binding.normalization a).mpr ha)
      QcrHypersurfaceBridge.projH4Chi QcrHypersurfaceBridge.projH4Chi_idempotent
      QcrHypersurfaceBridge.projH4Chi_supported
      (fun beta ↦ by
        simp only [H_dR_cast_refl, LinearEquiv.refl_apply]
        change tracePairing tauX (alphaFrame a) beta =
          tracePairing tauX (alphaFrame a) (QcrHypersurfaceBridge.projH4Chi beta)
        exact (tracePairing_projH4Chi tauX htau (alphaFrame a) (halpha a) beta).symm)
  exact ⟨beta, hbeta, ⟨beta, hproj⟩, hvan⟩

/-- Conditional final extraction for the actual hypersurface trace, whose symmetry
invariance is already verified upstream. The geometric frame binding remains explicit. -/
theorem exists_nonzero_supported_chi_eigenvector
    (alphaFrame : Fin 33 → H_dR sX hX 4)
    (halpha : ∀ a : Fin 33, alphaFrame a ∈ H4XChi)
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (binding : FrameTraceBinding QcrHypersurfaceBridge.traceX alphaFrame gammaSupp)
    (hnonzero : ∃ a : Fin 33, concreteTraceFormClass a ≠ 0) :
    ∃ beta : H_dR sX hX 4, beta ≠ 0 ∧ beta ∈ H4XChi ∧
      H_dR_pullback jXOpen_comp_sX hXOpen hX 4 beta = 0 :=
  exists_nonzero_supported_chi_eigenvector_of_frameTraceBinding
    QcrHypersurfaceBridge.traceX QcrHypersurfaceFinal.traceX_H_invariant
    alphaFrame halpha gammaSupp binding hnonzero

end QcrGysinBindingFinal
