import HodgeComputer.Constructions.CechDeRham.TraceSection
import Proposal.AffineTraceInjective
import Proposal.FilteredCupTrace
import Proposal.IncidenceTraceExtension

/-!
# A global representative from the generic differential

On the affine part of a product of a curve and a threefold, the spatial trace
detects degree seven when it detects degree six on the threefold. This lets us
identify a global representative using only the generic one-form modulo exact
forms. The representative retains the chosen regular form on every chart.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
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
