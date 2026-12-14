import HodgeComputer.Constructions.CechDeRham.KunnethPushforward
import Proposal.GeometricFilteredCup
import HodgeComputer.Constructions.CechDeRham.TraceSection
import Proposal.FilteredCupTrace
import Proposal.IncidenceTraceExtension
import Proposal.IncidenceCupFormula
import Proposal.MonicTopTrace
import Proposal.MonicTraceSection

/-!
# Extending the incidence cup from its generic trace

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Detection of degree seven by the threefold trace

For a smooth affine curve and a smooth threefold with a four-chart affine cover,
only the Künneth summand of bidegree `(1, 6)` survives in degree seven.
Consequently equality of trace classes on the curve detects equality of the
original classes on the product whenever the spatial top trace is injective.
-/

noncomputable section

namespace CycleQ2AffineTraceInjective

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham TensorProduct
open CycleQ2FilteredCup (cech_forms_vanish)

variable {k : Type} [Field k] [CharZero k]
  {X Y P : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]

/-- The alternating complex has no cochains of total degree at least the
smooth dimension plus the number of affine charts. -/
theorem cohomology_bound (s : X ⟶ Spec (CommRingCat.of k)) (hX : Nonempty (FinAffineCover X))
    (U : FinAffineCover X) {n d : ℕ} [SmoothOfRelativeDimension n s] (hd : n + U.m ≤ d) :
    Subsingleton (H_dR s hX (Int.ofNat d)) := by
  let e := ((cechAltIncl_isQuasiIso s U).equiv (Int.ofNat d)).trans (H_dR_equiv s hX U _)
  refine @Equiv.subsingleton _ _ e.symm.toEquiv ?_
  apply ((cechAltComplex s U).H_subsingleton_iff _).mpr
  intro z _
  suffices hz : z = 0 by rw [hz]; exact Submodule.zero_mem _
  funext p q hpq
  have h : p + q = d := hpq.down
  by_cases hp : n < p
  · exact Subtype.ext ((cech_forms_vanish s U hp q).elim _ _)
  · exact (cechAltSubmodule_subsingleton_of_ge s U.open_ p q (by omega)).elim _ _

omit [CharZero k] in
private theorem tensor_vanish {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (h : Subsingleton M ∨ Subsingleton N) :
    Subsingleton (M ⊗[k] N) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rcases h with h | h
    · rw [h.elim x 0, zero_tmul]
    · rw [h.elim y 0, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

variable {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
  {sP : P ⟶ Spec (CommRingCat.of k)} [IsAffine X]
  [SmoothOfRelativeDimension 1 sX] [SmoothOfRelativeDimension 3 sY]
  (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
  (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
  (V : FinAffineCover Y) (hV : V.m ≤ 4)

include hV in
theorem projection_injective :
    Function.Injective (HdRTensor.proj sX hX sY hY 1 6 rfl) := by
  intro x y h
  funext p q hpq
  have he : p + q = 7 := hpq.down
  rcases lt_trichotomy p 1 with hp | rfl | hp
  · exact (tensor_vanish (k := k) (Or.inr (cohomology_bound sY hY V
      (n := 3) (d := q) (by omega)))).elim _ _
  · have hq : q = 6 := by omega
    subst q
    exact h
  · have hx := cohomology_bound sX hX (FinAffineCover.ofAffine X) (n := 1) (d := p)
      (show 1 + 1 ≤ p from hp)
    exact (tensor_vanish (k := k) (Or.inl hx)).elim _ _

include hV in
/-- On this affine product the curve trace determines the whole degree-seven class. -/
theorem pushforward_injective (tr : H_dR sY hY 6 →ₗ[k] k) (htr : Function.Injective tr) :
    Function.Injective (kunnethPushforward D hX hY hP 1 6 tr) := by
  intro x y h
  apply (H_dR_kunnethEquiv D hX hY hP 7).symm.injective
  apply projection_injective hX hY V hV
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := H_dR sX hX 1) tr htr
  exact (TensorProduct.rid k (H_dR sX hX 1)).injective h

end CycleQ2AffineTraceInjective

end

/-!
## A global representative from the generic differential

On the affine part of a product of a curve and a threefold, the spatial trace
detects degree seven when it detects degree six on the threefold. This lets us
identify a global representative using only the generic one-form modulo exact
forms. The representative retains the chosen regular form on every chart.
-/

noncomputable section

namespace CycleQ2GlobalCupRow

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CurveGenericSections CycleQ2CurveCechPrimitiveGluing
open CycleQ2IncidenceTraceExtension CycleQ2FilteredCupTrace CycleQ2CurveCupRow
open CycleQ2AffineTraceInjective (pushforward_injective)

variable {k : Type} [Field k] [CharZero k] {C X Y P S : Scheme.{0}}
  [IsIntegral C] [C.IsSeparated] [X.IsSeparated] [Nonempty X] [IsAffine X]
  [Y.IsSeparated] [P.IsSeparated] [S.IsSeparated]
  (c : C ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))
  (U : FinAffineCover C) [∀ i, Nonempty (U.open_ i)] (i : Fin U.m)
  (hi : ⊤ ≤ j ⁻¹ᵁ U.open_ i)
  {sY : Y ⟶ Spec (CommRingCat.of k)} {sP : P ⟶ Spec (CommRingCat.of k)}
  {sS : S ⟶ Spec (CommRingCat.of k)}
  (D : KProdData c sY sP) (E : KProdData (j ≫ c) sY sS)
  (G : KProdHom E D) (hX : G.fX = j) (hY : G.fY = 𝟙 Y)
  (V : FinAffineCover Y) (τ : CornerFunctional sY V 2 2 k)

local notation "A" => D.cover U V
local notation "B" => cechDeRhamBicomplex sP (A)
local notation "T" => cechDeRhamComplex sP (A)
local notation "covX" => Nonempty.intro (FinAffineCover.ofAffine X)
local notation "covS" => Nonempty.intro (E.cover (FinAffineCover.ofAffine X) V)
local notation "tr" => τ.onH_dR (Nonempty.intro V) 5 rfl
local notation "integrate" => kunnethPushforward E covX (Nonempty.intro V) covS 1 6 tr

include hstalk hdim hX hY hi in
/-- Read the generic class of the restriction of a coherent row on the product. -/
theorem generic_restriction (w : cechObj sP (A).open_ 4 3)
    (hw : cechDiff sP (A).open_ 4 3 w = 0)
    (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0) :
    genericClass c j (onAffine (j ≫ c) covX ((integrate)
      (H_dR_pullback G.hP covS ⟨A⟩ 7 (H_dR_equiv sP ⟨A⟩ (A) 7
        ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht))))) =
      (exactForms k (GenericField c) 1).mkQ
        (atGeneric c U 1 0 (D.traceFamily V τ 1 U w) (fun _ => i)) := by
  have eY : H_dR_pullback G.hY ⟨V⟩ ⟨V⟩ 6 = LinearMap.id := by
    have e {f : Y ⟶ Y} (h : f ≫ sY = sY) (hf : f = 𝟙 Y) :
        H_dR_pullback h ⟨V⟩ ⟨V⟩ 6 = LinearMap.id := by
      subst f
      exact H_dR_pullback_id sY ⟨V⟩ 6
    exact e G.hY hY
  have eX : H_dR_pullback G.hX covX ⟨U⟩ 1 =
      H_dR_pullback (f := j) (sY := c) rfl covX ⟨U⟩ 1 := by
    have e {f : X ⟶ C} (h : f ≫ c = j ≫ c) (hf : f = j) :
        H_dR_pullback h covX ⟨U⟩ 1 =
          H_dR_pullback (f := j) (sY := c) rfl covX ⟨U⟩ 1 := by subst f; rfl
    exact e G.hX hX
  have he := kunnethPushforward_natural G covX ⟨V⟩ covS ⟨U⟩ ⟨V⟩ ⟨A⟩ 1 6 tr
    (H_dR_equiv sP ⟨A⟩ (A) 7 ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht))
  erw [eX, eY, LinearMap.comp_id] at he
  erw [← he, pushforward_regular c hstalk hdim U D V τ ⟨U⟩ ⟨V⟩ ⟨A⟩ w hw ht]
  erw [onAffine_regular c j U i hi _ (D.traceFamily_closed V τ 1 w hw)
    ((CycleQ2FilteredCup.cech_forms_vanish c U (n := 1) (p := 2) (by decide) 0).elim _ _),
    genericClass_mkQ, genericForm_readForm c j U i hi]

variable [SmoothOfRelativeDimension 3 sY] [SmoothOfRelativeDimension 4 sP]
  (hV : V.m ≤ 4) (hinj : Function.Injective (τ.onH_dR ⟨V⟩ 5 rfl : H_dR sY ⟨V⟩ 6 →ₗ[k] k))
  (hgen : ∃ t : cechObj sY V.open_ 3 3, cechDiff sY V.open_ 3 3 t = 0 ∧
    τ.toLinearMap (t τ.index) = 1)

include hstalk hdim hX hY hi hV hinj hgen in
/-- A regular rational differential representing the generic pushforward gives
a top row whose restriction represents the *entire* given class in degree seven. -/
theorem exists_global_row (z : H_dR sS covS 7) (ξ : deRhamModule k (GenericField c) 1)
    (hreg : ∀ x, RegularAt c x ξ)
    (hz : genericClass c j (onAffine (j ≫ c) covX ((integrate) z)) =
      (exactForms k (GenericField c) 1).mkQ ξ) :
    ∃ (w : cechObj sP (A).open_ 4 3) (_ : cechDiff sP (A).open_ 4 3 w = 0)
      (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0),
      (∀ α, atGeneric c U 1 0 (D.traceFamily V τ 1 U w) α = ξ) ∧
      z = H_dR_pullback G.hP covS ⟨A⟩ 7 (H_dR_equiv sP ⟨A⟩ (A) 7
        ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht)) := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  obtain ⟨ω, hω, he⟩ := exists_row_with_generic c U hstalk hdim ξ hreg
  obtain ⟨t, ht, ht'⟩ := hgen
  let w := D.productRow U V ω t
  have hw : cechDiff sP (A).open_ 4 3 w = 0 := D.productRow_closed U V ω t hω ht
  have htw := closed_top (A) w hw
  have hf : D.traceFamily V τ 1 U w = ω := D.traceFamily_productRow U V τ ω t ht'
  refine ⟨w, hw, htw, ?_, ?_⟩
  · rw [hf]
    exact he
  have : SmoothOfRelativeDimension 1 (j ≫ c) := smoothOfRelativeDimension_comp 0 1 j c
  apply pushforward_injective E covX ⟨V⟩ covS V hV tr hinj
  apply onAffine_injective covX (j ≫ c)
  apply genericClass_injective c j hstalk hdim
  have hr := generic_restriction c j hstalk hdim U i hi D E G hX hY V τ w hw htw
  rw [hf, he] at hr
  exact hz.trans hr.symm

end CycleQ2GlobalCupRow
end

/-!
## The affine incidence cup as a coherent three-cocycle

On the product of one affine curve chart with the four spatial charts, alternating
the Čech indices leaves exactly one bidegree of a degree-seven cochain. Applied
to the cup itself this gives a top-form representative without imposing a
filtration hypothesis on its two factors.
-/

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
end

/-!
## Extending the incidence cup from its generic trace

Use the actual incidence class and column zero. The trace on the threefold
is an isomorphism, so matching the generic differential modulo an exact
form already determines the degree-seven class on the affine product.
-/

noncomputable section

namespace CycleQ2GlobalIncidenceCup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2CurveCechPrimitiveGluing (atGeneric)
open CycleQ2IncidenceTraceExtension (RegularAt genericClass exists_regular_row_mod_exact)
open CycleQ2GlobalCupRow (exists_global_row)
open CycleQ2AffineCupRow (exists_incidence_row)
open CycleQ2MonicTopTrace (modelTrace_injective)
open CycleQ2MonicTraceSection (exists_generator)
open CycleQ2IncidenceCupFormula (theta)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (toBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericPoint)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2GenericHodgeModel (genericHodgeIso_over)
open CycleQ2GenericSharedCanonicalTrace (hasCoordinateCover modelTrace)
open CycleQ2IncidenceTraceRow
open CycleQ2CurveCupRow
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceAtlasClass (incidenceClass)

section Comparison

open CycleQ2MonicTraceSection (HasGenerator)

variable {k : Type} [Field k] [CharZero k] {C X Y P S : Scheme.{0}}
  [IsIntegral C] [C.IsSeparated] [X.IsSeparated] [Nonempty X] [IsAffine X]
  [Y.IsSeparated] [P.IsSeparated] [S.IsSeparated]
  (c : C ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ O : C.affineOpens, Ring.KrullDimLE 1 Γ(C, O.1))
  (U : FinAffineCover C) [∀ i, Nonempty (U.open_ i)] (i : Fin U.m)
  (hi : ⊤ ≤ j ⁻¹ᵁ U.open_ i)
  {sY : Y ⟶ Spec (CommRingCat.of k)} {sP : P ⟶ Spec (CommRingCat.of k)}
  {sS : S ⟶ Spec (CommRingCat.of k)}
  (D : KProdData c sY sP) (E : KProdData (j ≫ c) sY sS)
  (G : KProdHom E D) (hX : G.fX = j) (hY : G.fY = 𝟙 Y)
  (V : FinAffineCover Y) (τ : CornerFunctional sY V 2 2 k)
  [SmoothOfRelativeDimension 3 sY] [SmoothOfRelativeDimension 4 sP]

local notation "A" => D.cover U V
local notation "B" => cechDeRhamBicomplex sP (A)
local notation "T" => cechDeRhamComplex sP (A)
local notation "W" => E.cover (FinAffineCover.ofAffine X) V
local notation "J" => cechDeRhamBicomplex sS (W)
local notation "H" => cechDeRhamComplex sS (W)
local notation "covX" => Nonempty.intro (FinAffineCover.ofAffine X)
local notation "covS" => Nonempty.intro (W)

include hstalk hdim hX hY hi in
/-- Pass from an affine row and an identification of its coefficient in the
function field to a representative of the same class on the complete product. -/
private theorem lift_affine (hV : V.m ≤ 4) (tr : H_dR sY ⟨V⟩ 6 →ₗ[k] k)
    (he : tr = τ.onH_dR ⟨V⟩ 5 rfl) (hinj : Function.Injective tr) (hgen : HasGenerator τ)
    (z : H_dR sS covS 7) (α : FormsModExact k (Sec (j ≫ c) ⊤) 1)
    (ha : ∃ (w : cechObj sS (W).open_ 4 3) (_ : cechDiff sS (W).open_ 4 3 w = 0)
        (ht : (J).totD 7 ((J).totSingle (rfl : 4 + 3 = 7) w) = 0),
        H_dR_equiv sS covS (W) 7 ((H).mkH 7 ((J).totSingle (rfl : 4 + 3 = 7) w) ht) = z ∧
        α = (exactForms k (Sec (j ≫ c) ⊤) 1).mkQ
          (E.traceRow (FinAffineCover.ofAffine X) V (0 : Fin 1) τ 1 w))
    (ξ : deRhamModule k (GenericField c) 1) (hreg : ∀ x, RegularAt c x ξ)
    (hz : genericClass c j α = (exactForms k (GenericField c) 1).mkQ ξ) :
    ∃ (w : cechObj sP (A).open_ 4 3) (_ : cechDiff sP (A).open_ 4 3 w = 0)
      (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0),
      (∀ β, atGeneric c U 1 0 (D.traceFamily V τ 1 U w) β = ξ) ∧
      z = H_dR_pullback G.hP covS ⟨A⟩ 7 (H_dR_equiv sP ⟨A⟩ (A) 7
        ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht)) := by
  subst tr
  obtain ⟨w, _, ht, rfl, rfl⟩ := ha
  apply exists_global_row c j hstalk hdim U i hi D E G hX hY V τ hV hinj hgen _ ξ hreg
  rw [onAffine_pushforward covX E ⟨V⟩ covS V τ _ ht]
  exact hz

end Comparison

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
local notation "F" => KProdHom.ofPullbacks (Eq.symm (Category.assoc f j c)) genericHodgeIso_over

variable [IsIntegral C] [C.IsSeparated] [Nonempty X] [IsOpenImmersion f]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ O : C.affineOpens, Ring.KrullDimLE 1 Γ(C, O.1))
  (U : FinAffineCover C) [∀ i, Nonempty (U.open_ i)] (i : Fin U.m)
  (hi : ⊤ ≤ (f ≫ j) ⁻¹ᵁ U.open_ i)

local notation "N" => KProdData.ofPullback c (toBase coeff)
local notation "L" => KProdData.cover (N) U coordinates
local notation "R" => pullback.fst c (toBase coeff) ≫ c
local notation "B" => cechDeRhamBicomplex (R) (L)
local notation "T" => cechDeRhamComplex (R) (L)
local notation "G" => KProdHom.ofPullbacks (f := f ≫ j) (sY := toBase coeff) (sX := c)
  rfl (Category.id_comp (toBase coeff))
local notation "covX" => Nonempty.intro (FinAffineCover.ofAffine X)
local notation "θ" => theta V t r c hc j a ha hs hD hT
local notation "res" => H_dR_pullback (f := f) (Eq.symm (Category.assoc f j c)) covX hD 1

attribute [local irreducible] H_dR H_dR_equiv H_dR_cup H_dR_pullback

/-- The pulled-back incidence cup with the first double-pole column. -/
def modelCup : H_dR (Q) hW 7 :=
  H_dR_cup (Q) hW 4 3
    (H_dR_pullback (F).hP hW hP 4 (incidenceClass V t r c hc j a ha hs hD hT))
    (H_dR_pullback (M).h₂ hW hasCoordinateCover 3 (column.cohomologyClass hasCoordinateCover))

local notation "z" => modelCup V t r c hc j a ha hs hD hT f

include hstalk hdim hi in
/-- Given a regular representative of the generic differential, construct
the coherent row on the complete product and identify its restriction in
degree seven. Nonvanishing of the differential detects the original trace. -/
theorem exists_incidence_global_row (ξ : deRhamModule K (GenericField c) 1)
    (hreg : ∀ x, RegularAt c x ξ)
    (hξ : genericClass c (f ≫ j) (onAffine (s) covX ((res) θ)) =
      (exactForms K (GenericField c) 1).mkQ ξ) :
    (ξ ≠ 0 → θ ≠ 0) ∧
    ∃ (w : cechObj (R) (L).open_ 4 3) (_ : cechDiff (R) (L).open_ 4 3 w = 0)
      (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0),
      (∀ α, atGeneric c U 1 0 ((N).traceFamily coordinates coefficientTrace 1 U w) α = ξ) ∧
      z = H_dR_pullback (G).hP hW ⟨L⟩ 7 (H_dR_equiv (R) ⟨L⟩ (L) 7
        ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht)) := by
  constructor
  · intro hne hzero
    have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    obtain ⟨ω, hδ, hω, he⟩ := exists_regular_row_mod_exact c (f ≫ j) U i hi hstalk hdim
      _ ξ hne hreg hξ
    apply readForm_not_exact c (f ≫ j) U i hi hstalk hdim ω hδ hω
    rw [← he, hzero, map_zero, map_zero]
  have : SmoothOfRelativeDimension 3 (toBase coeff) :=
    CycleQ2MonicGenericSmooth.explicit_projective_smooth
  have : SmoothOfRelativeDimension 4 (R) := CycleQ2ProductFramedOpen.smooth_product c (toBase coeff) 3
  exact lift_affine c (f ≫ j) hstalk hdim U i hi (N) (M) (G) rfl rfl coordinates
    coefficientTrace le_rfl modelTrace modelTrace_eq modelTrace_injective exists_generator
    z (onAffine (s) covX ((res) θ)) (exists_incidence_row V t r c hc j a ha hs hD hT f)
    ξ hreg hξ

end CycleQ2GlobalIncidenceCup

end
