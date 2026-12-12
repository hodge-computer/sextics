import HodgeComputer.Constructions.CechDeRham.CornerTrace
import Proposal.CurveRegularFormRestriction
import Proposal.GeometricMarkedFilteredPullback

/-!
# A test for the incidence cup on one affine open

The hypotheses about the differential form in the final criterion are on one affine open
of the test curve. The comparison is allowed to have an exact error. The closed regular
form used to detect the class is on the proper curve and may be specified on any cover.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2CurveCupRow

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CechRegularOneForms (regularCochain regularCochain_closed)
open CycleQ2CurveRegularFormRestriction (pullback_regularClass_ne_zero)

variable {k : Type} [Field k] {X Y P : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
  {sP : P ⟶ Spec (CommRingCat.of k)}

section Affine

variable [IsAffine X] [X.IsSeparated] (hX : Nonempty (FinAffineCover X))

/-- Evaluation of a degree-one de Rham class in the affine quotient. -/
def onAffine (sX : X ⟶ Spec (CommRingCat.of k)) (hX : Nonempty (FinAffineCover X)) :
    H_dR sX hX 1 →ₗ[k] FormsModExact k (Sec sX ⊤) 1 :=
  chartClass (FinAffineCover.ofAffine X) (0 : Fin 1) 1 ∘ₗ
    (H_dR_equiv sX hX (FinAffineCover.ofAffine X) 1).symm.toLinearMap

theorem onAffine_injective (sX : X ⟶ Spec (CommRingCat.of k)) :
    Function.Injective (onAffine sX hX) :=
  (chartClass_ofAffine_injective sX 0).comp
    (H_dR_equiv sX hX (FinAffineCover.ofAffine X) 1).symm.injective

variable [Y.IsSeparated] [P.IsSeparated] (D : KProdData sX sY sP)
  (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
  (V : FinAffineCover Y) (τ : CornerFunctional sY V 2 2 k)
local notation "U" => FinAffineCover.ofAffine X
local notation "W" => D.cover U V
local notation "B" => cechDeRhamBicomplex sP W
local notation "T" => cechDeRhamComplex sP W

/-- The section trace of a representative on the product of the one-open cover with
the four spatial charts. No quotient is used to define the one-form. -/
def timeForm (w : (B).totObj 7) : deRhamSec sX ⊤ 1 :=
  D.traceRow U V (0 : Fin 1) τ 1 (w 4 3 ⟨rfl⟩)

theorem onAffine_pushforward (w : (B).totObj 7) (hw : (B).totD 7 w = 0) :
    onAffine sX hX (kunnethPushforward D hX hY hP 1 6 (τ.onH_dR hY 5 rfl)
      (H_dR_equiv sP hP W 7 ((T).mkH 7 w hw))) =
      (exactForms k (Sec sX ⊤) 1).mkQ (timeForm D V τ w) :=
  chartClass_pushforward_mkH D U V (0 : Fin 1) τ hX hY hP 1 5 rfl w hw

/-- For *any* two classes the representative is obtained by cupping their cochains
on the product cover. No filtered lift or assumption on the support is required. -/
theorem exists_cup_form (z : H_dR sP hP 4) (y : H_dR sP hP 3) :
    ∃ (v : (B).totObj 4) (u : (B).totObj 3) (hv : (B).totD 4 v = 0) (hu : (B).totD 3 u = 0),
      H_dR_equiv sP hP W 4 ((T).mkH 4 v hv) = z ∧
      H_dR_equiv sP hP W 3 ((T).mkH 3 u hu) = y ∧
      onAffine sX hX (kunnethPushforward D hX hY hP 1 6 (τ.onH_dR hY 5 rfl)
        (H_dR_cup sP hP 4 3 z y)) =
        (exactForms k (Sec sX ⊤) 1).mkQ (timeForm D V τ (cechCup sP W 4 3 v u)) := by
  obtain ⟨v', rfl⟩ := (H_dR_equiv sP hP W 4).surjective z
  obtain ⟨u', rfl⟩ := (H_dR_equiv sP hP W 3).surjective y
  induction v' using Submodule.Quotient.induction_on with | H v' => ?_
  induction u' using Submodule.Quotient.induction_on with | H u' => ?_
  obtain ⟨v, hv⟩ := v'
  obtain ⟨u, hu⟩ := u'
  refine ⟨v, u, hv, hu, rfl, rfl, ?_⟩
  rw [H_dR_cup_eq_cechCupH sP hP W 4 3]
  have e : cechCupH sP W 4 3
      ((H_dR_equiv sP hP W 4).symm ((H_dR_equiv sP hP W 4) ((T).mkH 4 v hv)))
      ((H_dR_equiv sP hP W 3).symm ((H_dR_equiv sP hP W 3) ((T).mkH 3 u hu))) =
      cechCupH sP W 4 3 ((T).mkH 4 v hv) ((T).mkH 3 u hu) := by
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  erw [e, cechCupH_mkH sP W 4 3 v hv u hu]
  exact onAffine_pushforward hX D hY hP V τ _ _

end Affine

section Pullback

variable {X' Y' P' : Scheme.{0}}
  {sX' : X' ⟶ Spec (CommRingCat.of k)} {sY' : Y' ⟶ Spec (CommRingCat.of k)}
  {sP' : P' ⟶ Spec (CommRingCat.of k)}
  [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
  [IsAffine X'] [X'.IsSeparated] [Y'.IsSeparated] [P'.IsSeparated]
  {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP}
  (F : KProdHom D' D) (hX' : Nonempty (FinAffineCover X'))
  (hY' : Nonempty (FinAffineCover Y')) (hP' : Nonempty (FinAffineCover P'))
  (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
  (hP : Nonempty (FinAffineCover P))
  (V : FinAffineCover Y') (τ : CornerFunctional sY' V 2 2 k)
local notation "W" => D'.cover (FinAffineCover.ofAffine X') V
local notation "B" => cechDeRhamBicomplex sP' W
local notation "T" => cechDeRhamComplex sP' W

/-- Change the spatial model, restrict the time curve, and evaluate the cup using
representatives of the two specified pullbacks on the same coordinate cover. -/
theorem exists_pullback_cup_form (tr : H_dR sY hY 6 →ₗ[k] k)
    (htr : tr = (τ.onH_dR hY' 5 rfl).comp (H_dR_pullback F.hY hY' hY 6))
    (z : H_dR sP hP 4) (η : H_dR sY hY 3) (η' : H_dR sY' hY' 3)
    (hη : H_dR_pullback F.hY hY' hY 3 η = η') :
    ∃ (v : (B).totObj 4) (u : (B).totObj 3) (hv : (B).totD 4 v = 0) (hu : (B).totD 3 u = 0),
      H_dR_equiv sP' hP' W 4 ((T).mkH 4 v hv) = H_dR_pullback F.hP hP' hP 4 z ∧
      H_dR_equiv sP' hP' W 3 ((T).mkH 3 u hu) = H_dR_pullback D'.h₂ hP' hY' 3 η' ∧
      onAffine sX' hX' (H_dR_pullback F.hX hX' hX 1
        (kunnethPushforward D hX hY hP 1 6 tr
          (H_dR_cup sP hP 4 3 z (H_dR_pullback D.h₂ hP hY 3 η)))) =
        (exactForms k (Sec sX' ⊤) 1).mkQ (timeForm D' V τ (cechCup sP' W 4 3 v u)) := by
  have e : H_dR_pullback F.hX hX' hX 1 (kunnethPushforward D hX hY hP 1 6 tr
      (H_dR_cup sP hP 4 3 z (H_dR_pullback D.h₂ hP hY 3 η))) =
      kunnethPushforward D' hX' hY' hP' 1 6 (τ.onH_dR hY' 5 rfl)
        (H_dR_cup sP' hP' 4 3 (H_dR_pullback F.hP hP' hP 4 z)
          (H_dR_pullback D'.h₂ hP' hY' 3 η')) := by
    subst tr η'
    exact kunnethPushforward_natural_cup_snd F hX' hY' hP' hX hY hP 1 4 3 6 rfl
      (τ.onH_dR hY' 5 rfl) z η
  rw [e]
  exact exists_cup_form hX' D' hY' hP' V τ _ _

end Pullback

section Regular

variable [CharZero k] {C : Scheme.{0}} [IsIntegral C] [C.IsSeparated]
  [IsAffine X] [X.IsSeparated] [Nonempty X]
  (c : C ⟶ Spec (CommRingCat.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j] (U : FinAffineCover C) (i : Fin U.m)
  (hi : ⊤ ≤ j ⁻¹ᵁ U.open_ i)

/-- Read a regular form on a smaller affine open of one chart. -/
def readForm (ω : cechObj c U.open_ 1 0) : deRhamSec (j ≫ c) ⊤ 1 :=
  deRhamMap (secPullback (f := j) (sY := c) rfl
    (show ⊤ ≤ j ⁻¹ᵁ U.inter (fun _ : Fin 1 => i) from
      fun _ hx => le_inter_const U i 0 (hi hx))) 1 (ω (fun _ => i))

omit [CharZero k] [IsIntegral C] [Nonempty X] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsOpenImmersion j] in
/-- Restriction of the class of a regular family is represented by its section
on the chosen chart, with no refinement of the affine source. -/
theorem onAffine_regular (ω : cechObj c U.open_ 1 0)
    (hδ : cechDiff c U.open_ 1 0 ω = 0) (hd : cechDeRhamDH c U 1 0 ω = 0) :
    let hX := Nonempty.intro (FinAffineCover.ofAffine X)
    onAffine (j ≫ c) hX (H_dR_pullback (f := j) (sY := c) rfl hX ⟨U⟩ 1
      (H_dR_equiv c ⟨U⟩ U 1 ((cechDeRhamComplex c U).mkH 1 (regularCochain c U ω)
        (regularCochain_closed c U ω hδ hd)))) =
      (exactForms k (Sec (j ≫ c) ⊤) 1).mkQ (readForm c j U i hi ω) := by
  let A := FinAffineCover.ofAffine X
  intro hX
  rw [H_dR_pullback_eq_pullbackChainMap (f := j) (sY := c) rfl ⟨A⟩ ⟨U⟩
    A U (fun _ => i) (fun _ => hi)]
  simp only [onAffine, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  erw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  let J := U.inter (fun _ : Fin 1 => i)
  have ht : ⊤ ≤ j ⁻¹ᵁ J := fun _ hx => le_inter_const U i 0 (hi hx)
  have ht' : A.inter (fun _ : Fin 1 => (0 : Fin 1)) ≤ j ⁻¹ᵁ J := le_top.trans ht
  change (exactForms k (Sec (j ≫ c) ⊤) 1).mkQ
    (deRhamSecRes (j ≫ c) (le_inter_const A (0 : Fin 1) 0) 1
      (deRhamMap (secPullback (f := j) (sY := c) rfl ht') 1 (ω (fun _ => i)))) =
    (exactForms k (Sec (j ≫ c) ⊤) 1).mkQ (readForm c j U i hi ω)
  erw [deRhamSecRes_secPullback (f := j) (sX := c) rfl (le_refl J) _ ht ht',
    deRhamSecRes_id]
  rfl

/-- No primitive on this open can have differential equal to the restriction of a
nonzero regular one-form on the complete curve. -/
theorem readForm_not_exact
    (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
    (hdim : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))
    (ω : cechObj c U.open_ 1 0) (hδ : cechDiff c U.open_ 1 0 ω = 0) (hω : ω ≠ 0) :
    (exactForms k (Sec (j ≫ c) ⊤) 1).mkQ (readForm c j U i hi ω) ≠ 0 := by
  let A := FinAffineCover.ofAffine X
  have hd : cechDeRhamDH c U 1 0 ω = 0 :=
    (CycleQ2FilteredCup.cech_forms_vanish c U (n := 1) (p := 2) (by decide) 0).elim _ _
  have h := pullback_regularClass_ne_zero c j hstalk hdim ⟨A⟩ ⟨U⟩ U ω hδ hd hω
  intro he
  apply h
  apply onAffine_injective ⟨A⟩ (j ≫ c)
  rw [map_zero, onAffine_regular c j U i hi ω hδ hd]
  exact he

end Regular

end CycleQ2CurveCupRow
