import Proposal.FilteredCupTrace
import Proposal.IncidenceCupFormula

/-!
# The affine incidence cup as a coherent three-cocycle

On the product of one affine curve chart with the four spatial charts, alternating
the Čech indices leaves exactly one bidegree of a degree-seven cochain. Applied
to the cup itself this gives a top-form representative without imposing a
filtration hypothesis on its two factors.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2AffineCupRow

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2FilteredCup (cech_forms_vanish)
open CycleQ2FilteredCupTrace (closed_top)
open CycleQ2CurveCupRow (onAffine onAffine_pushforward)

section Fourfold

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}}
  {sP : P ⟶ Spec (CommRingCat.of k)} (U : FinAffineCover P)
local notation "B" => cechDeRhamBicomplex sP U
local notation "T" => cechDeRhamComplex sP U

/-- The alternating top component, with the same normalization as the Čech retraction. -/
def alternate (w : (B).totObj 7) : cechObj sP U.open_ 4 3 :=
  cechAltProj sP U.open_ 4 3 (w 4 3 ⟨rfl⟩)

private theorem alternate_vanish (p q : ℕ) (hq : U.m ≤ q)
    (y : cechObj sP U.open_ p q) : cechAltProj sP U.open_ p q y = 0 := by
  exact congrArg Subtype.val ((cechAltSubmodule_subsingleton_of_ge sP U.open_ p q hq).elim
    ⟨_, cechAltProj_isAlt sP U.open_ p q y⟩ 0)

variable (hU : U.m ≤ 4)
include hU

theorem alternate_closed (w : (B).totObj 7) : cechDiff sP U.open_ 4 3 (alternate U w) = 0 := by
  exact (LinearMap.congr_fun (cechAltProj_comm_cechDiff sP U.open_ 4 3) _).symm.trans
    (alternate_vanish U 4 4 hU _)

variable [P.IsSeparated] [SmoothOfRelativeDimension 4 sP]

/-- Above the top form degree all forms vanish. Below it every alternating tuple
in total degree seven has a repeated index. -/
theorem retract_eq (w : (B).totObj 7) :
    (cechAltIncl sP U).f 7 ((cechAltRetract sP U).f 7 w) =
      (B).totSingle (rfl : 4 + 3 = 7) (alternate U w) := by
  funext p q h
  have hpq : p + q = 7 := h.down
  rcases lt_trichotomy p 4 with hp | rfl | hp
  · erw [KBicomplex.totSingle_ne_p _ _ _ _ hp.ne]
    exact alternate_vanish U p q (by omega) (w p q h)
  · have hq : q = 3 := by omega
    subst q
    rfl
  · exact (cech_forms_vanish sP U hp q).elim _ _

theorem class_alternate (w : (B).totObj 7) (hw : (B).totD 7 w = 0) :
    (T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) (alternate U w))
      (closed_top U _ (alternate_closed U hU w)) = (T).mkH 7 w hw := by
  have e (x : (T).H 7) :
      (cechAltIncl sP U).mapH 7 ((cechAltRetract sP U).mapH 7 x) = x := by
    obtain ⟨y, rfl⟩ := (cechAltIncl_isQuasiIso sP U 7).surjective x
    have he := congrArg (fun φ => (φ.mapH 7 : _ → _)) (cechAltRetract_comp_incl sP U)
    simp only [KChainMap.mapH_comp, KChainMap.mapH_id, LinearMap.coe_comp,
      LinearMap.id_coe, Function.comp_def] at he
    exact congrArg ((cechAltIncl sP U).mapH 7) (congrFun he y)
  refine Eq.trans ?_ (e ((T).mkH 7 w hw))
  erw [KChainMap.mapH_mkH]
  apply ((T).mkH_eq_mkH_iff _ _ _ _ _).mpr
  erw [retract_eq U hU w, sub_self]
  exact Submodule.zero_mem _

/-- In degree seven on a four-chart smooth fourfold every cup has the indicated
coherent representative, even for inputs with lower form-degree components. -/
theorem alternate_cup (hP : Nonempty (FinAffineCover P))
    (v : (B).totObj 4) (u : (B).totObj 3)
    (hv : (B).totD 4 v = 0) (hu : (B).totD 3 u = 0) :
    H_dR_equiv sP hP U 7 ((T).mkH 7
      ((B).totSingle (rfl : 4 + 3 = 7) (alternate U (cechCup sP U 4 3 v u)))
      (closed_top U _ (alternate_closed U hU _))) =
    H_dR_cup sP hP 4 3 (H_dR_equiv sP hP U 4 ((T).mkH 4 v hv))
      (H_dR_equiv sP hP U 3 ((T).mkH 3 u hu)) := by
  rw [H_dR_cup_eq_cechCupH sP hP U 4 3]
  erw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    cechCupH_mkH sP U 4 3 v hv u hu]
  exact congrArg (H_dR_equiv sP hP U 7) (class_alternate U hU _ _)

end Fourfold

section Product

open CycleQ2CurveCupRow (timeForm)

variable {k : Type} [Field k] [CharZero k] {X Y P : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
  {sP : P ⟶ Spec (CommRingCat.of k)}
  [IsAffine X] [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
  [SmoothOfRelativeDimension 4 sP] (D : KProdData sX sY sP)
  (V : FinAffineCover Y) (τ : CornerFunctional sY V 2 2 k)
local notation "U" => FinAffineCover.ofAffine X
local notation "W" => D.cover U V
local notation "B" => cechDeRhamBicomplex sP W
local notation "T" => cechDeRhamComplex sP W

/-- Antisymmetrizing the representative changes the affine differential by
an exact one-form. -/
theorem trace_alternate (hW : (W).m ≤ 4) (w : (B).totObj 7) (hw : (B).totD 7 w = 0) :
    (exactForms k (Sec sX ⊤) 1).mkQ (timeForm D V τ w) =
      (exactForms k (Sec sX ⊤) 1).mkQ
        (D.traceRow U V (0 : Fin 1) τ 1 (alternate W w)) := by
  rw [← onAffine_pushforward ⟨U⟩ D ⟨V⟩ ⟨W⟩ V τ w hw]
  erw [← class_alternate W hW w hw]
  exact onAffine_pushforward ⟨U⟩ D ⟨V⟩ ⟨W⟩ V τ _ _

/-- Turn a calculation on arbitrary representatives of the two factors into
a calculation on one cocycle of top forms. -/
theorem exists_row_of_cup_form (hW : (W).m ≤ 4) (hP : Nonempty (FinAffineCover P))
    (z : H_dR sP hP 4) (b : H_dR sP hP 3) (θ : FormsModExact k (Sec sX ⊤) 1)
    (h : ∃ (v : (B).totObj 4) (u : (B).totObj 3) (hv : (B).totD 4 v = 0) (hu : (B).totD 3 u = 0),
      H_dR_equiv sP hP W 4 ((T).mkH 4 v hv) = z ∧
      H_dR_equiv sP hP W 3 ((T).mkH 3 u hu) = b ∧
      θ = (exactForms k (Sec sX ⊤) 1).mkQ (timeForm D V τ (cechCup sP W 4 3 v u))) :
    ∃ (w : cechObj sP (W).open_ 4 3) (_ : cechDiff sP (W).open_ 4 3 w = 0)
      (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0),
      H_dR_equiv sP hP W 7 ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht) =
        H_dR_cup sP hP 4 3 z b ∧
      θ = (exactForms k (Sec sX ⊤) 1).mkQ (D.traceRow U V (0 : Fin 1) τ 1 w) := by
  obtain ⟨v, u, hv, hu, rfl, rfl, rfl⟩ := h
  let y := cechCup sP W 4 3 v u
  have hy : (B).totD 7 y = 0 := by
    change (B).totD (4 + 3) (cechCup sP W 4 3 v u) = 0
    rw [cechCup_totD, hv, hu, map_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero, add_zero]
  have hw := alternate_closed W hW y
  exact ⟨alternate W y, hw, closed_top W _ hw, alternate_cup W hW hP v u hv hu,
    trace_alternate D V τ hW y hy⟩

end Product

section Incidence

open CycleQ2IncidenceCupFormula (theta exists_incidence_form)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (toBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericPoint)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2GenericHodgeModel (genericHodgeIso_over)
open CycleQ2GenericSharedCanonicalTrace (hasCoordinateCover)
open CycleQ2IncidenceTraceRow
open CycleQ2CurveCupRow
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceAtlasClass (incidenceClass)

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of K))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient))

local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local notation "hP" => Nonempty.intro (KProdData.cover (A) (Classical.choice hD) (Classical.choice hT))
variable {X : Scheme.{0}} [IsAffine X] [X.IsSeparated] (f : X ⟶ D)
local notation "s" => (f ≫ j) ≫ c
local notation "M" => KProdData.ofPullback (s) (toBase coeff)
local notation "W" => KProdData.cover (M) (FinAffineCover.ofAffine X) coordinates
local notation "hW" => Nonempty.intro (W)
local notation "Q" => pullback.fst (s) (toBase coeff) ≫ (s)
local notation "B" => cechDeRhamBicomplex (Q) (W)
local notation "T" => cechDeRhamComplex (Q) (W)
local notation "F" => KProdHom.ofPullbacks (Eq.symm (Category.assoc f j c)) genericHodgeIso_over

attribute [local irreducible] H_dR H_dR_equiv H_dR_cup H_dR_pullback

/-- The actual incidence cup on any affine open of the test curve is represented
by one coherent three-cocycle on the four monic coordinate charts. Its section
trace represents the restriction of the class that occurs in the certificate. -/
theorem exists_incidence_row [IsOpenImmersion f] :
    ∃ (w : cechObj (Q) (W).open_ 4 3) (_ : cechDiff (Q) (W).open_ 4 3 w = 0)
      (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0),
      H_dR_equiv (Q) hW (W) 7 ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht) =
        H_dR_cup (Q) hW 4 3
          (H_dR_pullback (F).hP hW hP 4 (incidenceClass V t r c hc j a ha hs hD hT))
          (H_dR_pullback (M).h₂ hW hasCoordinateCover 3 (column.cohomologyClass hasCoordinateCover)) ∧
      onAffine (s) ⟨FinAffineCover.ofAffine X⟩ (H_dR_pullback (f := f) (Eq.symm (Category.assoc f j c))
        ⟨FinAffineCover.ofAffine X⟩ hD 1 (theta V t r c hc j a ha hs hD hT)) =
        (exactForms K (Sec (s) ⊤) 1).mkQ
          ((M).traceRow (FinAffineCover.ofAffine X) coordinates (0 : Fin 1) coefficientTrace 1 w) := by
  have : SmoothOfRelativeDimension 1 (s) := smoothOfRelativeDimension_comp 0 1 (f ≫ j) c
  have : SmoothOfRelativeDimension 3 (toBase coeff) :=
    CycleQ2MonicGenericSmooth.explicit_projective_smooth
  have : SmoothOfRelativeDimension 4 (Q) := CycleQ2ProductFramedOpen.smooth_product (s) (toBase coeff) 3
  have hm : (W).m ≤ 4 := le_rfl
  have h := @exists_row_of_cup_form K _ _ X _ _ (s) (toBase coeff) (Q) _ _ _ _ _
    (M) coordinates coefficientTrace hm hW
    (H_dR_pullback (F).hP hW hP 4 (incidenceClass V t r c hc j a ha hs hD hT))
    (H_dR_pullback (M).h₂ hW hasCoordinateCover 3 (column.cohomologyClass hasCoordinateCover))
    (onAffine (s) ⟨FinAffineCover.ofAffine X⟩
      (H_dR_pullback (f := f) (Eq.symm (Category.assoc f j c))
        ⟨FinAffineCover.ofAffine X⟩ hD 1 (theta V t r c hc j a ha hs hD hT)))
    (exists_incidence_form V t r c hc j a ha hs hD hT f)
  exact h

end Incidence

end CycleQ2AffineCupRow
