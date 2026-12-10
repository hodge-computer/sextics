import Proposal.QcrAlphaFrameBase

/-!
# Geometric logarithmic residue representative of the Griffiths frame

The actual Jacobian charts identify the Euler pole classes with two-component
Čech–de Rham residue representatives.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham QcrSymbols QcrGriffithsBridge QcrHypersurfaceResidue
open QcrHypersurfaceBridge QcrHypersurfaceFinal

namespace QcrAlphaFrameChart

/-- Keep the field's ring parent identical to the concrete localization ring instance. -/
@[instance_reducible]
noncomputable def alphaFrameField : Field GenericField where
  __ := (inferInstance : CommRing GenericField)
  __ := (inferInstance : DivisionRing GenericField)

attribute [local instance] alphaFrameField

private theorem alphaFrameSeparated : P5_K.IsSeparated := inferInstance

attribute [local instance] alphaFrameSeparated

private def alphaFrameDivisorData :
    @SmoothDivisorData GenericField alphaFrameField P5_K U_X genericX
      alphaFrameSeparated QcrHypersurfaceBridge.instIsSeparatedU_X
      QcrHypersurfaceBridge.instIsSeparatedGenericX sP5 sU sX jU iX
      jU_comp_sP5 iX_comp_sP5 :=
  hypersurfaceDivisorData

attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] QcrGysinClass.genericCurveToProjective
  QcrGysinClass.genericCurveToX QcrCurveIncidence.genericCurveChart

private def poleClosed {K : Type} [CommRing K] {U : Scheme} [U.IsSeparated]
    (s : U ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover U)
    (w : cechObj s V.open_ 5 0) : Prop :=
  (cechDeRhamComplex s V).d 5
    ((cechDeRhamBicomplex s V).totSingle (by decide : 5 + 0 = 5) w) = 0

private def poleCechClass {K : Type} [CommRing K] {U : Scheme} [U.IsSeparated]
    (s : U ⟶ Spec (CommRingCat.of K)) (hU : Nonempty (FinAffineCover U))
    (V : FinAffineCover U) (w : cechObj s V.open_ 5 0) (hw : poleClosed s V w) :
    H_dR s hU 5 :=
  H_dR_equiv s hU V 5 ((cechDeRhamComplex s V).mkH 5
    ((cechDeRhamBicomplex s V).totSingle (by decide : 5 + 0 = 5) w) hw)

private def twoStepRep {K : Type} [CommRing K] {Z : Scheme} [Z.IsSeparated]
    (s : Z ⟶ Spec (CommRingCat.of K)) (hZ : Nonempty (FinAffineCover Z))
    (V : FinAffineCover Z) (c : cechObj s V.open_ 3 1) (v : H_dR s hZ 4) : Prop :=
  ∃ b : cechObj s V.open_ 4 0,
    ∃ hc : cechDiff s V.open_ 3 1 c = 0,
    ∃ hcb : cechDeRhamDH s V 3 1 c = cechDiff s V.open_ 4 0 b,
    ∃ hb : cechDeRhamDH s V 4 0 b = 0,
      v = H_dR_equiv s hZ V 4 (cechDeRhamLiftClass s V 3 c b hc hcb hb)

private def familyDiffEq {K : Type} [CommRing K] {U : Scheme}
    (s : U ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → U.Opens)
    (c : cechObj s V 4 0) (α : Fin 2 → Fin m)
    (x y : deRhamSec s (opensInter V α) 4) : Prop :=
  cechDiff s V 4 0 c α = x - y

section LogarithmicResidue

variable {K : Type} [Field K] [CharZero K]
  {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
  {sM : M ⟶ Spec (CommRingCat.of K)}
  {sU' : U ⟶ Spec (CommRingCat.of K)}
  {sZ : Z ⟶ Spec (CommRingCat.of K)}
  {j : U ⟶ M} {i : Z ⟶ M} {hj : j ≫ sM = sU'} {hi : i ≫ sM = sZ}
  (D : SmoothDivisorData (K := K) hj hi)

private def correctedLog (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0) : Prop :=
  w + cechDeRhamDH sU' D.covU 4 0 ξ ∈ D.logSub 5 0

private def primitiveLog (ξ : cechObj sU' D.covU.open_ 4 0) : Prop :=
  cechDiff sU' D.covU.open_ 4 0 ξ ∈ D.logSub 4 1

/-- Apply local Poincaré residue to a logarithmic Čech cochain. -/
def residueCech (p q : ℕ) :
    D.logBicomplex.obj (p + 1) q → cechObj sZ D.covZ.open_ p q :=
  fun c α ↦ localRes (D.mapU α) (D.mapZ α) (D.t α)
    (D.hLoc α) (D.hQuot α) (D.hSmooth α) p ⟨c.val α, c.property α⟩

private def gammaOf (ξ : cechObj sU' D.covU.open_ 4 0) (hξ : primitiveLog D ξ) :
    cechObj sZ D.covZ.open_ 3 1 :=
  residueCech D 3 1 ⟨cechDiff sU' D.covU.open_ 4 0 ξ, hξ⟩

private lemma gammaOf_eq (ξ : cechObj sU' D.covU.open_ 4 0) (hξ : primitiveLog D ξ) :
    gammaOf D ξ hξ = residueCech D 3 1 ⟨cechDiff sU' D.covU.open_ 4 0 ξ, hξ⟩ := rfl

/-- Residue converts the degree-five two-slot correction to the signed degree-four lift. -/
lemma resObj_twoStep (c : D.logBicomplex.obj 4 1) (b : D.logBicomplex.obj 5 0) :
    D.resObj 4 (D.logBicomplex.twoStep 4 c b) =
      (cechDeRhamBicomplex sZ D.covZ).twoStep 3 (residueCech D 3 1 c)
        (-residueCech D 4 0 b) := by
  funext p q hpq α
  have hn := hpq.down
  cases q with
  | zero =>
    have hp : p = 4 := by omega
    subst p
    let α' : Fin 1 → Fin D.covM.m := α
    change localRes (D.mapU α') (D.mapZ α') (D.t α')
      (D.hLoc α') (D.hQuot α') (D.hSmooth α') 4
        ⟨(((-1 : ℤ) ^ 4 • b).val) α', _⟩ =
      (((-1 : ℤ) ^ 3) • (-residueCech D 4 0 b)) α
    norm_num
    rfl
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 3 := by omega
      subst p
      rfl
    | succ q =>
      change localRes (D.mapU α) (D.mapZ α) (D.t α)
        (D.hLoc α) (D.hQuot α) (D.hSmooth α) p 0 = 0
      exact map_zero _

/-- Residue of a logarithmic cocycle is closed with the total-complex sign. -/
lemma resObj_four_closed (b : D.logComplex.obj 5) (hb : D.logComplex.d 5 b = 0) :
    (cechDeRhamComplex sZ D.covZ).d 4 (D.resObj 4 b) = 0 := by
  have h := D.resObj_totD 4 b
  change D.resObj 5 (D.logComplex.d 5 b) =
    -(cechDeRhamComplex sZ D.covZ).d 4 (D.resObj 4 b) at h
  have hz : D.resObj 5 (D.logComplex.d 5 b) = 0 :=
    (congrArg (D.resObj 5) hb).trans (D.resObj 5).map_zero
  exact neg_eq_zero.mp (h.symm.trans hz)

/-- On logarithmic cohomology the global residue is the residue map on the fibre. -/
lemma residue_log_cohomology
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (v : D.logComplex.H 5) :
    D.residue hM hU hZ 4
      (H_dR_equiv sU' hU D.covU 5 (D.incl2.mapH 5 v)) =
    H_dR_equiv sZ hZ D.covZ 4
      (D.shift2ZEquiv 4 (D.fibResMap.mapH 6 (KComplex.fibConnecting D.incl1 6 v))) := by
  have hsq :
      (pullbackChainMap hj D.covU D.covM id D.hUle).comp
          (KChainMap.id (cechDeRhamComplex sM D.covM)) =
        D.incl2.comp D.incl1 := by
    rw [KChainMap.comp_id]
    exact D.incl2_comp_incl1.symm
  have hc := LinearMap.congr_fun
    (KComplex.fibMap_connecting
      (KChainMap.id (cechDeRhamComplex sM D.covM)) D.incl2 hsq 6) v
  let w := KComplex.fibConnecting D.incl1 6 v
  let eU := H_dR_equiv sU' hU D.covU 5
  let eZ := H_dR_equiv sZ hZ D.covZ 4
  let eS := H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle 6
  have hg : D.gysin hM hU hZ 4
      (eZ (D.shift2ZEquiv 4 ((D.fibResMap_isQuasiIso.equiv 6) w))) =
      eS ((D.fibIncl2Map_isQuasiIso.equiv 6) w) :=
    purity_equiv_cancel eZ (D.shift2ZEquiv 4) (D.fibResMap_isQuasiIso.equiv 6)
      (D.fibIncl2Map_isQuasiIso.equiv 6) eS w
  have hs : D.supportConnecting hM hU 4 (eU (D.incl2.mapH 5 v)) =
      eS (KComplex.fibConnecting (pullbackChainMap hj D.covU D.covM id D.hUle) 6
        (D.incl2.mapH 5 v)) := by
    change eS (KComplex.fibConnecting
      (pullbackChainMap hj D.covU D.covM id D.hUle) 6
        (eU.symm (eU (D.incl2.mapH 5 v)))) = _
    exact congrArg (fun x ↦ eS (KComplex.fibConnecting
      (pullbackChainMap hj D.covU D.covM id D.hUle) 6 x))
      (eU.symm_apply_apply _)
  apply (D.gysin hM hU hZ 4).injective
  exact ((D.gysin hM hU hZ 4).apply_symm_apply _).trans
    (hs.trans ((congrArg eS hc.symm).trans hg.symm))

/-- On represented cocycles the fibre residue is the local residue cochain. -/
lemma residue_log_mkH
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z))
    (b : D.logComplex.obj 5) (hb : D.logComplex.d 5 b = 0) :
    D.residue hM hU hZ 4
      (H_dR_equiv sU' hU D.covU 5
        (D.incl2.mapH 5 (D.logComplex.mkH 5 b hb))) =
    H_dR_equiv sZ hZ D.covZ 4
      ((cechDeRhamComplex sZ D.covZ).mkH 4 (D.resObj 4 b)
        (resObj_four_closed D b hb)) := by
  rw [residue_log_cohomology]
  rfl

omit [CharZero K] in
lemma incl2_f_injective (n : ℕ) : Function.Injective (D.incl2.f (Int.ofNat n)) := by
  intro x y h
  funext p q hpq
  apply Subtype.ext
  exact congrFun (congrFun (congrFun h p) q) hpq

def logarithmicCorrection (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0)
    (htop : correctedLog D w ξ)
    (hover : primitiveLog D ξ) : D.logComplex.obj 5 :=
  D.logBicomplex.twoStep 4 ⟨cechDiff sU' D.covU.open_ 4 0 ξ, hover⟩
    ⟨w + cechDeRhamDH sU' D.covU 4 0 ξ, htop⟩

omit [CharZero K] in
lemma incl2_twoStep (c : D.logBicomplex.obj 4 1) (b : D.logBicomplex.obj 5 0) :
    D.incl2.f 5 (D.logBicomplex.twoStep 4 c b) =
      (cechDeRhamBicomplex sU' D.covU).twoStep 4 c.val b.val := by
  funext p q hpq
  have hn := hpq.down
  change p + q = 5 at hn
  cases q with
  | zero =>
    have hp : p = 5 := by omega
    subst p
    rfl
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 4 := by omega
      subst p
      rfl
    | succ q => rfl

omit [CharZero K] in
lemma logarithmicCorrection_incl2 (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0)
    (htop : correctedLog D w ξ)
    (hover : primitiveLog D ξ) :
    D.incl2.f 5 (logarithmicCorrection D w ξ htop hover) =
      (cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 5 + 0 = 5) w +
      (cechDeRhamBicomplex sU' D.covU).totD 4
        ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 4 + 0 = 4) ξ) := by
  exact (incl2_twoStep D
    ⟨cechDiff sU' D.covU.open_ 4 0 ξ, hover⟩
    ⟨w + cechDeRhamDH sU' D.covU 4 0 ξ, htop⟩).trans
      (corrected_total_twoStep (cechDeRhamBicomplex sU' D.covU) w ξ).symm

omit [CharZero K] in
lemma logarithmicCorrection_closed (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0)
    (htop : correctedLog D w ξ)
    (hover : primitiveLog D ξ)
    (hw : (cechDeRhamComplex sU' D.covU).d 5
      ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 5 + 0 = 5) w) = 0) :
    D.logComplex.d 5 (logarithmicCorrection D w ξ htop hover) = 0 :=
  closed_of_chain_preimage D.incl2 5 (incl2_f_injective D 6)
    ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 5 + 0 = 5) w +
      (cechDeRhamBicomplex sU' D.covU).totD 4
        ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 4 + 0 = 4) ξ))
    (corrected_cocycle_closed (cechDeRhamComplex sU' D.covU) 4 _ hw
      ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 4 + 0 = 4) ξ)) _
    (logarithmicCorrection_incl2 D w ξ htop hover)

omit [CharZero K] in
lemma logarithmicCorrection_class (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0)
    (htop : correctedLog D w ξ)
    (hover : primitiveLog D ξ)
    (hw : (cechDeRhamComplex sU' D.covU).d 5
      ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 5 + 0 = 5) w) = 0) :
    D.incl2.mapH 5 (D.logComplex.mkH 5 (logarithmicCorrection D w ξ htop hover)
      (logarithmicCorrection_closed D w ξ htop hover hw)) =
    (cechDeRhamComplex sU' D.covU).mkH 5
      ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 5 + 0 = 5) w) hw :=
by
  let B := cechDeRhamBicomplex sU' D.covU
  let z := B.totSingle (by decide : 4 + 0 = 4) ξ
  let ω := B.totSingle (by decide : 5 + 0 = 5) w
  exact (mapH_eq_mkH_of_f D.incl2 5 _
    (logarithmicCorrection_closed D w ξ htop hover hw) (ω + B.totD 4 z)
    (corrected_cocycle_closed (cechDeRhamComplex sU' D.covU) 4 ω hw z)
    (logarithmicCorrection_incl2 D w ξ htop hover)).trans
      (corrected_cocycle_class (cechDeRhamComplex sU' D.covU) 4 ω hw z)

/-- Any logarithmic two-slot correction gives the required lifted residue representative. -/
theorem residue_corrected_twoStep
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0)
    (htop : correctedLog D w ξ)
    (hover : primitiveLog D ξ)
    (hw : poleClosed sU' D.covU w)
    (c : cechObj sZ D.covZ.open_ 3 1)
    (hc : c = residueCech D 3 1 ⟨cechDiff sU' D.covU.open_ 4 0 ξ, hover⟩) :
    twoStepRep sZ hZ D.covZ c
      (D.residue hM hU hZ 4 (poleCechClass sU' hU D.covU w hw)) := by
  subst c
  let z := logarithmicCorrection D w ξ htop hover
  have hz := logarithmicCorrection_closed D w ξ htop hover hw
  let c := residueCech D 3 1 ⟨cechDiff sU' D.covU.open_ 4 0 ξ, hover⟩
  let b := -residueCech D 4 0 ⟨w + cechDeRhamDH sU' D.covU 4 0 ξ, htop⟩
  have heq : D.resObj 4 z = (cechDeRhamBicomplex sZ D.covZ).twoStep 3 c b :=
    resObj_twoStep D _ _
  have hclosed : (cechDeRhamBicomplex sZ D.covZ).totD 4
      ((cechDeRhamBicomplex sZ D.covZ).twoStep 3 c b) = 0 :=
    (congrArg ((cechDeRhamComplex sZ D.covZ).d 4) heq.symm).trans
      (resObj_four_closed D z hz)
  obtain ⟨hc, hcb, hb⟩ := twoStep_three_closed_components
    (cechDeRhamBicomplex sZ D.covZ) c b hclosed
  refine ⟨b, hc, hcb, hb, ?_⟩
  have hclass := logarithmicCorrection_class D w ξ htop hover hw
  have hres := (congrArg (fun v ↦ D.residue hM hU hZ 4
    (H_dR_equiv sU' hU D.covU 5 v)) hclass.symm).trans
      (residue_log_mkH D hM hU hZ z hz)
  refine hres.trans (congrArg (H_dR_equiv sZ hZ D.covZ 4) ?_)
  exact congrArg ((cechDeRhamComplex sZ D.covZ).boundariesInCycles 4).mkQ (Subtype.ext heq)

private lemma residueCech_apply_aux (c : D.logBicomplex.obj 4 1)
    (g : cechObj sZ D.covZ.open_ 3 1) (hg : g = residueCech D 3 1 c)
    (α : Fin 2 → Fin D.covM.m)
    (η : logForms (D.mapU α) (D.t α) 4) (hη : c.val α = η.val) :
    g α = localRes (D.mapU α) (D.mapZ α) (D.t α)
      (D.hLoc α) (D.hQuot α) (D.hSmooth α) 3 η := by
  exact (congrFun hg α).trans
    (congrArg (localRes (D.mapU α) (D.mapZ α) (D.t α)
      (D.hLoc α) (D.hQuot α) (D.hSmooth α) 3) (Subtype.ext hη))

private lemma frame_twoStep_aux
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0) (htop : correctedLog D w ξ)
    (hover : primitiveLog D ξ) (hw : poleClosed sU' D.covU w)
    (c : cechObj sZ D.covZ.open_ 3 1) (hc : c = gammaOf D ξ hover)
    (v : H_dR sZ hZ 4)
    (hv : v = D.residue hM hU hZ 4 (poleCechClass sU' hU D.covU w hw)) :
    twoStepRep sZ hZ D.covZ c v :=
  Eq.mpr (congrArg (twoStepRep sZ hZ D.covZ c) hv)
    (residue_corrected_twoStep D hM hU hZ w ξ htop hover hw c
      (hc.trans (gammaOf_eq D ξ hover)))

end LogarithmicResidue

private lemma correctedCech_apply_aux {K : Type} [CommRing K] {U : Scheme}
    (s : U ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover U)
    (ω : deRhamSec s ⊤ 5) (ξ : ∀ k, deRhamSec s (V.open_ k) 4)
    (α : Fin 1 → Fin V.m) :
    (cechAug s V.open_ ⊤ (fun _ ↦ le_top) 5 ω +
      cechDeRhamDH s V 4 0
        (fun β ↦ deRhamSecRes s (opensInter_le V.open_ β 0) 4 (ξ (β 0)))) α =
      deRhamSecRes s (opensInter_le V.open_ α 0) 5
        (deRhamSecRes s le_top 5 ω + deRhamDiff K (Sec s (V.open_ (α 0))) 4 (ξ (α 0))) := by
  change deRhamSecRes s _ 5 ω +
    deRhamDiff K _ 4 (deRhamSecRes s _ 4 (ξ (α 0))) = _
  rw [map_add, deRhamSecRes_comp_apply]
  exact congrArg (fun η ↦ deRhamSecRes s le_top 5 ω + η)
    (deRhamMap_diff (secRes s (opensInter_le V.open_ α 0)) 4 (ξ (α 0))).symm

private lemma family_diff_eq_aux {K : Type} [Field K] {U : Scheme}
    (s : U ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → U.Opens)
    (ξ : ∀ k, deRhamSec s (V k) 4) (c : cechObj s V 4 0)
    (hc : c = familyCechZero s V 4 ξ) (α : Fin 2 → Fin m)
    (x y : deRhamSec s (opensInter V α) 4)
    (hx : deRhamSecRes s (opensInter_le V α 1) 4 (ξ (α 1)) = x)
    (hy : deRhamSecRes s (opensInter_le V α 0) 4 (ξ (α 0)) = y) :
    familyDiffEq s V c α x y :=
  Eq.mpr (congrArg (fun c ↦ familyDiffEq s V c α x y) hc)
    ((familyCechZero_diff s V 4 ξ α).trans (congrArg₂ (fun x y ↦ x - y) hx hy))

private lemma correctedCech_log_aux {K : Type} [Field K]
    {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
    {sM : M ⟶ Spec (CommRingCat.of K)} {sU' : U ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {j : U ⟶ M} {i : Z ⟶ M}
    {hj : j ≫ sM = sU'} {hi : i ≫ sM = sZ} (D : SmoothDivisorData hj hi)
    (τ : ∀ k, Sec sM (D.covM.open_ k))
    (ht : ∀ α : Fin 1 → Fin D.covM.m,
      D.t α = secRes sM (opensInter_le D.covM.open_ α 0) (τ (α 0)))
    (ω : deRhamSec sU' ⊤ 5) (ξ : ∀ k, deRhamSec sU' (D.covU.open_ k) 4)
    (w : cechObj sU' D.covU.open_ 5 0) (z : cechObj sU' D.covU.open_ 4 0)
    (hw : w = cechAug sU' D.covU.open_ ⊤ (fun _ ↦ le_top) 5 ω)
    (hz : z = familyCechZero sU' D.covU.open_ 4 ξ)
    (hlog : ∀ k, deRhamSecRes sU' le_top 5 ω +
      deRhamDiff K (Sec sU' (D.covU.open_ k)) 4 (ξ k) ∈
        logForms (secPullback hj (D.hUle k)) (τ k) 5) : correctedLog D w z := by
  subst w z
  intro α
  let hW := opensInter_le D.covM.open_ α 0
  let hT := opensInter_le D.covU.open_ α 0
  have hsq : (D.mapU α).comp (secRes sM hW) =
      (secRes sU' hT).comp (secPullback hj (D.hUle (α 0))) := by
    ext a
    change (M.presheaf.map (homOfLE hW).op ≫ j.appLE _ _ (D.interU_le α)).hom a =
      (j.appLE _ _ (D.hUle (α 0)) ≫ U.presheaf.map (homOfLE hT).op).hom a
    erw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h := deRhamMap_mem_logForms_of_unit_mul hsq 1
    ((ht α).symm.trans (one_mul _).symm) 5 (hlog (α 0))
  exact Set.mem_of_eq_of_mem (correctedCech_apply_aux sU' D.covU ω ξ α) h

attribute [local irreducible] deRhamMap deRhamAlgMap deRhamDiff
attribute [local irreducible] H_dR_equiv H_dR_of_isAffine KComplex.mkH
attribute [local irreducible] logForms

/-- The local complement has no six-forms. -/
lemma jacobianComplement_six_eq_zero (ia : QcrEtaleCharts.ChartIdx)
    (ω : deRhamModule GenericField (Sec sU (jU ⁻¹ᵁ jacobianOpen ia)) 6) : ω = 0 := by
  apply deRham_eq_zero_of_localization (jacobianComplementRestriction_isLocalization ia) 6
    (fun η ↦ deRham_eq_zero_of_algEquiv (jacobianAmbientSectionsEquiv ia) 6 ?_ η) ω
  intro η
  have hs : Subsingleton (deRhamModule GenericField (jacobianAmbientRing ia) 6) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt
      (polynomialAwayBasis
        (dehomogPoly GenericField 5 ia.val.2 (MvPolynomial.pderiv ia.val.1 genericF)))
      (Module.Basis.span_eq _) 6 (by simp)
  exact hs.elim η 0

/-- The actual pole-order-two five-form on a Jacobian complement chart. -/
def jacobianDoublePoleForm (ia : QcrEtaleCharts.ChartIdx) (P : GenericSpatialPoly) :
    deRhamModule GenericField (Sec sU (jU ⁻¹ᵁ jacobianOpen ia)) 5 :=
  doublePoleForm (jacobianComplementRestriction_isLocalization ia).map_unit 4
    (jacobianPolePrimitive ia P)

lemma jacobianDoublePoleForm_closed (ia : QcrEtaleCharts.ChartIdx) (P : GenericSpatialPoly) :
    deRhamDiff GenericField (Sec sU (jU ⁻¹ᵁ jacobianOpen ia)) 5
      (jacobianDoublePoleForm ia P) = 0 :=
  jacobianComplement_six_eq_zero ia _

/-- The global Euler pole representative restricts to the explicit actual double-pole form. -/
lemma affinePoleForm_eq_jacobianDoublePole (ia : QcrEtaleCharts.ChartIdx)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    deRhamMap (jacobianComplementGlobalMap ia) 5 (affinePoleForm P hP) =
      jacobianDoublePoleForm ia P := by
  refine (affinePoleForm_on_jacobian ia P hP).trans ?_
  apply ((jacobianComplementRestriction_isLocalization ia).map_unit.pow 2).smul_left_cancel.mp
  have h := congrArg (deRhamMap (jacobianConeNormalize ia) 5) (poleTopForm_clear P hP)
  simp only [deRhamMap_smul, map_pow, jacobianConeNormalize_polynomial] at h
  have hscalar := congrArg (fun r ↦ r ^ 2) (jacobianComplementPolynomialMap_equation ia)
  have hleft := (congrArg (fun r ↦ r •
    deRhamMap (jacobianConeNormalize ia) 5 (Euler.poleTopForm 1 P hP).val) hscalar.symm).trans
      (h.trans (congrArg (fun ω ↦ jacobianComplementPolynomialMap ia P • ω)
        (jacobianConeNormalize_volume ia)))
  exact hleft.trans ((jacobianPolePrimitive_normalNumerator ia P).symm.trans
    (doublePoleForm_spec (jacobianComplementRestriction_isLocalization ia).map_unit 4
      (jacobianPolePrimitive ia P)).symm)

/-- The corrected actual double pole is logarithmic for the exact frozen divisor equation. -/
theorem jacobianDoublePoleForm_corrected_log (ia : QcrEtaleCharts.ChartIdx)
    (P : GenericSpatialPoly) :
    jacobianDoublePoleForm ia P +
      deRhamDiff GenericField (Sec sU (jU ⁻¹ᵁ jacobianOpen ia)) 4
        (jacobianComplementPrimitive ia P) ∈
      logForms (K := GenericField)
        (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia)))
        (jacobianSection ia) 5 :=
  pole_two_correction_mem_logForms (jacobianComplementRestriction_isLocalization ia).map_unit 4
    (jacobianPolePrimitive ia P) (jacobianComplementPrimitive ia P)
    (jacobianDoublePoleForm ia P) (jacobianComplementPrimitive_spec ia P)
    (doublePoleForm_spec (jacobianComplementRestriction_isLocalization ia).map_unit 4
      (jacobianPolePrimitive ia P)) (jacobianDoublePoleForm_closed ia P)

/-- Global five-form in the affine complement's own section ring. -/
def globalPoleForm (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    deRhamSec sU ⊤ 5 :=
  deRhamMap complementSectionsEquiv.toAlgHom 5 (affinePoleForm P hP)

lemma globalPoleForm_closed (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    deRhamDiff GenericField (Sec sU ⊤) 5 (globalPoleForm P hP) = 0 :=
  (deRhamMap_diff complementSectionsEquiv.toAlgHom 5 (affinePoleForm P hP)).symm.trans
    ((congrArg (deRhamMap complementSectionsEquiv.toAlgHom 6)
      (affinePoleForm_closed P hP)).trans (map_zero _))

/-- Local simple-pole primitives, with zero on the complement chart. -/
def primitiveFamily (P : GenericSpatialPoly) :
    ∀ i, deRhamSec sU (alphaFrameDivisorData.covU.open_ i) 4 :=
  Fin.cases 0 (fun k ↦ jacobianComplementPrimitive
    ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k) P)

private lemma primitiveFamily_succ_aux (P : GenericSpatialPoly)
    (k : Fin (Fintype.card QcrEtaleCharts.ChartIdx)) :
    primitiveFamily P k.succ =
      jacobianComplementPrimitive ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k) P :=
  Fin.cases_succ k

def primitiveCech (P : GenericSpatialPoly) :
    cechObj sU alphaFrameDivisorData.covU.open_ 4 0 :=
  familyCechZero sU alphaFrameDivisorData.covU.open_ 4 (primitiveFamily P)

def poleCech (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    cechObj sU alphaFrameDivisorData.covU.open_ 5 0 :=
  cechAug sU alphaFrameDivisorData.covU.open_ ⊤ (fun _ ↦ le_top) 5 (globalPoleForm P hP)

lemma globalPoleForm_jacobian (ia : QcrEtaleCharts.ChartIdx)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    deRhamSecRes sU le_top 5 (globalPoleForm P hP) = jacobianDoublePoleForm ia P :=
  (deRhamMap_comp_apply (secRes sU le_top) complementSectionsEquiv.toAlgHom 5
    (affinePoleForm P hP)).symm.trans (affinePoleForm_eq_jacobianDoublePole ia P hP)

lemma poleCech_closed (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    poleClosed sU alphaFrameDivisorData.covU (poleCech P hP) := by
  have h := (cechDeRhamAug sU alphaFrameDivisorData.covU).comm_apply 5
    (globalPoleForm P hP)
  exact (congrArg ((cechDeRhamComplex sU alphaFrameDivisorData.covU).d 5)
    (cechDeRhamAug_single sU alphaFrameDivisorData.covU 5 (globalPoleForm P hP)).symm).trans
      (h.trans ((congrArg ((cechDeRhamAug sU alphaFrameDivisorData.covU).f 6)
        (globalPoleForm_closed P hP)).trans (map_zero _)))

/-- Affine comparison on any finite affine cover, with an explicitly transported cocycle. -/
lemma affine_class_on_cover
    {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {Y : Scheme} [Y.IsSeparated] [IsAffine Y]
    (s : Y ⟶ Spec (CommRingCat.of K)) (hY : Nonempty (FinAffineCover Y))
    (V : FinAffineCover Y) (e : A ≃ₐ[K] Sec s ⊤) (ω : deRhamModule K A 5)
    (hω : deRhamDiff K A 5 ω = 0)
    (hη : deRhamDiff K (Sec s ⊤) 5 (deRhamMap e.toAlgHom 5 ω) = 0)
    (w : cechObj s V.open_ 5 0)
    (hw : w = cechAug s V.open_ ⊤ (fun _ ↦ le_top) 5 (deRhamMap e.toAlgHom 5 ω))
    (eH : (deRhamComplex K A).H 5 ≃ₗ[K] H_dR s hY 5)
    (heH : eH = (QcrHypersurfaceResidue.deRhamComplexEquiv e 5).trans
      (H_dR_of_isAffine s hY 5))
    (hV : poleClosed s V w) :
    eH ((deRhamComplex K A).mkH 5 ω hω) =
    poleCechClass s hY V w hV := by
  subst w eH
  have hm := mapH_eq_mkH_of_f (QcrHypersurfaceResidue.deRhamComplexMap e.toAlgHom)
    5 ω hω (deRhamMap e.toAlgHom 5 ω) hη rfl
  have ha := H_dR_of_isAffine_on_cover s hY V 5
    ((deRhamComplex K (Sec s ⊤)).mkH 5 (deRhamMap e.toAlgHom 5 ω) hη)
  have hv := mapH_eq_mkH_of_f (cechDeRhamAug s V) 5 (deRhamMap e.toAlgHom 5 ω) hη
    ((cechDeRhamBicomplex s V).totSingle (by decide : 5 + 0 = 5)
      (cechAug s V.open_ ⊤ (fun _ ↦ le_top) 5 (deRhamMap e.toAlgHom 5 ω))) hV
    (cechDeRhamAug_single s V 5 _)
  exact (congrArg (H_dR_of_isAffine s hY 5) hm).trans
    (ha.trans (congrArg (H_dR_equiv s hY V 5) hv))

lemma alphaFrame_residue_poleCech (a : Fin 33) :
    alphaFrame_HdR a = alphaFrameDivisorData.residue hP5 hU hX 4
      (poleCechClass sU hU alphaFrameDivisorData.covU
        (poleCech (frameNumerator a) (alphaFrameNumerator_homogeneous a))
        (poleCech_closed (frameNumerator a) (alphaFrameNumerator_homogeneous a))) := by
  have hr : residueX = alphaFrameDivisorData.residue hP5 hU hX 4 := by
    unfold residueX
    rfl
  have hclass := affine_class_on_cover sU hU alphaFrameDivisorData.covU
    complementSectionsEquiv (affinePoleForm (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (affinePoleForm_closed (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (globalPoleForm_closed (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (poleCech (frameNumerator a) (alphaFrameNumerator_homogeneous a)) rfl
    (complementDeRhamEquiv 5) rfl
    (poleCech_closed (frameNumerator a) (alphaFrameNumerator_homogeneous a))
  exact (alphaFrame_HdR_eq_affinePoleForm a).trans
    ((LinearMap.congr_fun hr _).trans
      (congrArg (alphaFrameDivisorData.residue hP5 hU hX 4) hclass))

lemma ambientChartLocalization (k : Fin jacobianAmbientCover.m) :
    IsAlgLocAway (secPullback jU_comp_sP5 (le_rfl :
      jU ⁻¹ᵁ jacobianAmbientCover.open_ k ≤ jU ⁻¹ᵁ jacobianAmbientCover.open_ k))
      (ambientChartSection k) := by
  apply secPullback_isLocalization_of_image_over jU sP5 jU_comp_sP5
    (jacobianAmbientCover.isAffine k)
  exact (jU.image_preimage_eq_opensRange_inf _).trans
    ((inf_comm _ _).trans (ambientChartSection_basicOpen k).symm)

lemma correctedFamily_log (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6)
    (k : Fin alphaFrameDivisorData.covM.m) :
    deRhamSecRes sU le_top 5 (globalPoleForm P hP) +
        deRhamDiff GenericField (Sec sU (alphaFrameDivisorData.covU.open_ k)) 4
          (primitiveFamily P k) ∈
      logForms (K := GenericField) (secPullback jU_comp_sP5 (alphaFrameDivisorData.hUle k))
        (ambientChartSection k) 5 := by
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · have hf := ambientChartLocalization ⟨0, by decide⟩
    have hu : IsUnit (ambientChartSection ⟨0, by decide⟩) := isUnit_one
    exact (eq_top_iff.mp (logForms_eq_top_of_isUnit hf hu 5)) (Submodule.mem_top)
  · let ia := (Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k
    have he := globalPoleForm_jacobian ia P hP
    exact (congrArg (fun ω ↦ ω +
      deRhamDiff GenericField (Sec sU (jU ⁻¹ᵁ jacobianOpen ia)) 4
        (jacobianComplementPrimitive ia P)) he).symm ▸
      jacobianDoublePoleForm_corrected_log ia P

lemma poleCech_corrected_log (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    correctedLog alphaFrameDivisorData (poleCech P hP) (primitiveCech P) := by
  exact correctedCech_log_aux alphaFrameDivisorData ambientChartSection (fun _ ↦ rfl)
    (globalPoleForm P hP) (primitiveFamily P) _ _ rfl rfl (correctedFamily_log P hP)

lemma ambientChartSection_unit_at_zero (k : Fin jacobianAmbientCover.m)
    (hk : k = ⟨0, by decide⟩) : IsUnit (ambientChartSection k) := by
  subst k
  exact isUnit_one

lemma divisorEquation_unit_of_first_zero {q : ℕ}
    (α : Fin (q + 1) → Fin alphaFrameDivisorData.covM.m)
    (h0 : α 0 = ⟨0, by decide⟩) : IsUnit (alphaFrameDivisorData.t α) :=
  (ambientChartSection_unit_at_zero (α 0) h0).map (secRes sP5 _)

lemma divisorEquation_unit_of_second_zero
    (α : Fin 2 → Fin alphaFrameDivisorData.covM.m)
    (h1 : α 1 = ⟨0, by decide⟩) : IsUnit (alphaFrameDivisorData.t α) := by
  obtain ⟨u, hu⟩ := alphaFrameDivisorData.hFace α 0
  have hface := divisorEquation_unit_of_first_zero (α ∘ (0 : Fin 2).succAbove) h1
  have hr := hface.map (secRes sP5
    (opensInter_le_face alphaFrameDivisorData.covM.open_ α 0))
  have hprod : IsUnit (u.val *
      alphaFrameDivisorData.t α) := hu ▸ hr
  exact isUnit_of_mul_isUnit_right hprod

lemma zero_or_succ {n : ℕ} (k : Fin (n + 1)) :
    k = 0 ∨ ∃ j : Fin n, k = j.succ :=
  Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) k

lemma ambient_inter_le_jacobian {q : ℕ}
    (α : Fin (q + 1) → Fin alphaFrameDivisorData.covM.m) (r : Fin (q + 1))
    (k : Fin (Fintype.card QcrEtaleCharts.ChartIdx)) (hk : α r = k.succ) :
    alphaFrameDivisorData.covM.inter α ≤
      jacobianOpen ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k) := by
  have h := (opensInter_le jacobianAmbientCover.open_ α r).trans
    (congrArg jacobianAmbientCover.open_ hk).le
  change alphaFrameDivisorData.covM.inter α ≤ jacobianAmbientCover.open_ k.succ
  exact h

lemma divisorEquation_on_jacobian
    {q : ℕ} (α : Fin (q + 1) → Fin alphaFrameDivisorData.covM.m)
    (k : Fin (Fintype.card QcrEtaleCharts.ChartIdx)) (hk : α 0 = k.succ) :
    jacobianRestrictedPolynomialMap ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k)
      (ambient_inter_le_jacobian α 0 k hk) genericF = alphaFrameDivisorData.t α := by
  let ia := (Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k
  have ht : alphaFrameDivisorData.t α =
      secRes sP5 (opensInter_le jacobianAmbientCover.open_ α 0)
        (ambientChartSection (α 0)) := by
    unfold alphaFrameDivisorData
    rfl
  exact (congrArg (secRes sP5 (ambient_inter_le_jacobian α 0 k hk))
    (jacobianAmbientCoordinate_equation ia)).trans
      ((family_restriction_eq sP5 jacobianAmbientCover.open_ ambientChartSection
        k.succ (α 0) hk.symm _ _).trans ht.symm)

lemma primitiveCech_diff_on_jacobian
    (P : GenericSpatialPoly) (α : Fin 2 → Fin alphaFrameDivisorData.covM.m)
    (ki kj : Fin (Fintype.card QcrEtaleCharts.ChartIdx))
    (hi : α 0 = ki.succ) (hj : α 1 = kj.succ) :
    familyDiffEq sU alphaFrameDivisorData.covU.open_ (primitiveCech P) α
      (jacobianRestrictedPrimitive ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm kj)
        (ambient_inter_le_jacobian α 1 kj hj)
        (alphaFrameDivisorData.interU_le α) P)
      (jacobianRestrictedPrimitive ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm ki)
        (ambient_inter_le_jacobian α 0 ki hi)
        (alphaFrameDivisorData.interU_le α) P) := by
  refine family_diff_eq_aux sU alphaFrameDivisorData.covU.open_ (primitiveFamily P)
    (primitiveCech P) rfl α _ _ ?_ ?_
  · have h := family_form_restriction_eq sU alphaFrameDivisorData.covU.open_ 4
      (primitiveFamily P) (α 1) kj.succ hj
      (opensInter_le alphaFrameDivisorData.covU.open_ α 1)
      ((alphaFrameDivisorData.interU_le α).trans
        (jU.preimage_mono (ambient_inter_le_jacobian α 1 kj hj)))
    exact h.trans (congrArg (deRhamSecRes sU _ 4) (primitiveFamily_succ_aux P kj))
  · have h := family_form_restriction_eq sU alphaFrameDivisorData.covU.open_ 4
      (primitiveFamily P) (α 0) ki.succ hi
      (opensInter_le alphaFrameDivisorData.covU.open_ α 0)
      ((alphaFrameDivisorData.interU_le α).trans
        (jU.preimage_mono (ambient_inter_le_jacobian α 0 ki hi)))
    exact h.trans (congrArg (deRhamSecRes sU _ 4) (primitiveFamily_succ_aux P ki))

lemma primitiveCech_diff_log (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    primitiveLog alphaFrameDivisorData (primitiveCech P) := by
  intro α
  rcases zero_or_succ (α 0) with h0 | ⟨ki, hi⟩
  · exact (eq_top_iff.mp (logForms_eq_top_of_isUnit
      (alphaFrameDivisorData.hLoc α) (divisorEquation_unit_of_first_zero α h0) 4))
        (Submodule.mem_top)
  · rcases zero_or_succ (α 1) with h1 | ⟨kj, hj⟩
    · exact (eq_top_iff.mp (logForms_eq_top_of_isUnit
        (alphaFrameDivisorData.hLoc α) (divisorEquation_unit_of_second_zero α h1) 4))
          (Submodule.mem_top)
    · let ia := (Fintype.equivFin QcrEtaleCharts.ChartIdx).symm ki
      let jb := (Fintype.equivFin QcrEtaleCharts.ChartIdx).symm kj
      have hia : alphaFrameDivisorData.covM.inter α ≤ jacobianOpen ia := by
        exact ambient_inter_le_jacobian α 0 ki hi
      have hjb : alphaFrameDivisorData.covM.inter α ≤ jacobianOpen jb := by
        exact ambient_inter_le_jacobian α 1 kj hj
      have ht := divisorEquation_on_jacobian α ki hi
      have hlog := jacobianRestrictedPrimitive_difference_log
        (alphaFrameDivisorData.covM.inter_isAffine α) ia jb hia hjb
        (alphaFrameDivisorData.interU_le α) P hP (alphaFrameDivisorData.t α) ht
        (alphaFrameDivisorData.hLoc α).map_unit
      exact Set.mem_of_eq_of_mem (primitiveCech_diff_on_jacobian P α ki kj hi hj) hlog

/-- The actual three-form overlap cochain obtained by taking logarithmic residue. -/
def geometricGamma (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    cechObj sX hypersurfaceDivisorData.covZ.open_ 3 1 :=
  gammaOf alphaFrameDivisorData (primitiveCech P) (primitiveCech_diff_log P hP)

/-- The geometric frame is represented by the computed two-slot residue cocycle. -/
theorem exists_alphaFrame_twoStep (a : Fin 33) :
    let P := frameNumerator a
    let c := geometricGamma P (alphaFrameNumerator_homogeneous a)
    ∃ b : cechObj sX hypersurfaceDivisorData.covZ.open_ 4 0,
      ∃ hc : cechDiff sX hypersurfaceDivisorData.covZ.open_ 3 1 c = 0,
      ∃ hcb : cechDeRhamDH sX hypersurfaceDivisorData.covZ 3 1 c =
        cechDiff sX hypersurfaceDivisorData.covZ.open_ 4 0 b,
      ∃ hb : cechDeRhamDH sX hypersurfaceDivisorData.covZ 4 0 b = 0,
        alphaFrame_HdR a = H_dR_equiv sX hX hypersurfaceDivisorData.covZ 4
          (cechDeRhamLiftClass sX hypersurfaceDivisorData.covZ 3 c b hc hcb hb) := by
  exact frame_twoStep_aux alphaFrameDivisorData hP5 hU hX
    (poleCech (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (primitiveCech (frameNumerator a))
    (poleCech_corrected_log (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (primitiveCech_diff_log (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (poleCech_closed (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (geometricGamma (frameNumerator a) (alphaFrameNumerator_homogeneous a)) rfl
    (alphaFrame_HdR a) (alphaFrame_residue_poleCech a)

/-- On two Jacobian charts this cochain is the negative Griffiths numerator. -/
lemma geometricGamma_on_jacobian
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6)
    (α : Fin 2 → Fin hypersurfaceDivisorData.covM.m)
    (ki kj : Fin (Fintype.card QcrEtaleCharts.ChartIdx))
    (hi : α 0 = ki.succ) (hj : α 1 = kj.succ) :
    geometricGamma P hP α =
      -deRhamMap (hypersurfaceDivisorData.mapZ α) 3
        (jacobianOverlapGamma (hypersurfaceDivisorData.covM.inter_isAffine α)
          ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm ki)
          ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm kj)
          (ambient_inter_le_jacobian α 0 ki hi) (ambient_inter_le_jacobian α 1 kj hj) P) := by
  let ia := (Fintype.equivFin QcrEtaleCharts.ChartIdx).symm ki
  let jb := (Fintype.equivFin QcrEtaleCharts.ChartIdx).symm kj
  let hia := ambient_inter_le_jacobian α 0 ki hi
  let hjb := ambient_inter_le_jacobian α 1 kj hj
  have ht := divisorEquation_on_jacobian α ki hi
  have hlog := jacobianRestrictedPrimitive_difference_log
    (alphaFrameDivisorData.covM.inter_isAffine α) ia jb hia hjb
      (alphaFrameDivisorData.interU_le α) P hP (alphaFrameDivisorData.t α) ht
      (alphaFrameDivisorData.hLoc α).map_unit
  have hξ := primitiveCech_diff_on_jacobian P α ki kj hi hj
  have he : geometricGamma P hP α =
      localRes (alphaFrameDivisorData.mapU α) (alphaFrameDivisorData.mapZ α)
        (alphaFrameDivisorData.t α) (alphaFrameDivisorData.hLoc α)
          (alphaFrameDivisorData.hQuot α) (alphaFrameDivisorData.hSmooth α) 3
            ⟨jacobianRestrictedPrimitive jb hjb (alphaFrameDivisorData.interU_le α) P -
              jacobianRestrictedPrimitive ia hia (alphaFrameDivisorData.interU_le α) P,
              hlog⟩ :=
    residueCech_apply_aux alphaFrameDivisorData
      ⟨cechDiff sU alphaFrameDivisorData.covU.open_ 4 0 (primitiveCech P),
        primitiveCech_diff_log P hP⟩ (geometricGamma P hP)
      (gammaOf_eq alphaFrameDivisorData (primitiveCech P) (primitiveCech_diff_log P hP))
      α _ hξ
  exact he.trans (jacobianRestrictedPrimitive_difference_residue
    (alphaFrameDivisorData.covM.inter_isAffine α) ia jb hia hjb
      (alphaFrameDivisorData.interU_le α) P hP (alphaFrameDivisorData.t α) ht
      (alphaFrameDivisorData.mapZ α) (alphaFrameDivisorData.hLoc α)
      (alphaFrameDivisorData.hQuot α) (alphaFrameDivisorData.hSmooth α))

end QcrAlphaFrameChart
