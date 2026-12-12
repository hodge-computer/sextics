import Proposal.AtlasFilteredIncidence
import Proposal.AffineCupRow
import Proposal.MarkedCoefficientSpread

/-!
# The marked incidence cup via the filtered mixed summand

The refined two-form edge of the first upper column is the generic specialization
of the same relative section used in the marked calculation. We identify the
cup in degree seven and its trace on the affine test open. Regularity of the
trace at the omitted points and nonvanishing remain separate questions.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2AtlasFiltered

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham

section Transfer
open CycleQ2CurveCupRow (onAffine onAffine_injective onAffine_pushforward)
variable {k : Type} [Field k] {X Y P : Scheme}
  [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated] [IsAffine X]
  {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
  {sP : P ⟶ Spec (CommRingCat.of k)}
  (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
  (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
  {V G : FinAffineCover Y} (ρ : Refinement V G) (τ : CornerFunctional sY V 2 2 k)
  (R R' : CycleQ2DoublePoleCech.ResidueSections sY G)
local notation "U" => FinAffineCover.ofAffine X
local notation "W" => D.cover U V
local notation "B" => cechDeRhamBicomplex sP W
local notation "T" => cechDeRhamComplex sP W

/-- Identify the curve coefficient of the refined calculation via any
representative of the same degree-seven class on the coordinate charts. -/
theorem transfer (hR : R' = R) (tr : H_dR sY hY 6 →ₗ[k] k)
    (htr : tr = τ.onH_dR hY 5 rfl)
    (z : H_dR sP hP 4) (κ : H_dR sP hP 7) (θ : H_dR sX hX 1)
    (h : HasTraceRow D hX hP ρ τ R z κ (kunnethPushforward D hX hY hP 1 6 tr κ))
    (he : ∃ (w : cechObj sP (W).open_ 4 3) (_ : cechDiff sP (W).open_ 4 3 w = 0)
        (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0),
      H_dR_equiv sP hP (W) 7 ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht) = κ ∧
      onAffine sX hX θ =
        (exactForms k (Sec sX ⊤) 1).mkQ (D.traceRow U V (0 : Fin 1) τ 1 w)) :
    HasTraceRow D hX hP ρ τ R' z κ θ := by
  subst R' tr
  obtain ⟨w, _, ht, rfl, e⟩ := he
  have hθ := onAffine_injective hX sX
    (e.trans (onAffine_pushforward hX D hY hP V τ _ ht).symm)
  rw [hθ]
  exact h

end Transfer

section Incidence
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (toBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericPoint)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2GenericHodgeModel (genericHodgeIso_over)
open CycleQ2GenericSharedCanonicalTrace
  (modelTrace hasCoordinateCover)
open CycleQ2GenericOrbitAction (primitive primitive_root model_over)
open CycleQ2IncidenceTraceRow (column coordinates coefficientTrace modelTrace_eq)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceAtlasClass (incidenceClass)
open CycleQ2IncidenceCupFormula (theta)
open CycleQ2MarkedColumnSpread (sections sections_eq)

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated
  CycleQ2GenericSharedCanonicalTrace.ambientSeparated

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of K))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient))
  {X : Scheme.{0}} [IsAffine X] [X.IsSeparated] (f : X ⟶ D) [IsOpenImmersion f]

local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local notation "hP" =>
  Nonempty.intro (KProdData.cover (A) (Classical.choice hD) (Classical.choice hT))
local notation "s" => (f ≫ j) ≫ c
local notation "M" => KProdData.ofPullback (s) (toBase coeff)
local notation "hX" => Nonempty.intro (FinAffineCover.ofAffine X)
local notation "hW" => Nonempty.intro (KProdData.cover (M) (FinAffineCover.ofAffine X) coordinates)
local notation "Q" => pullback.fst (s) (toBase coeff) ≫ (s)
local notation "F" => KProdHom.ofPullbacks (Eq.symm (Category.assoc f j c)) genericHodgeIso_over
local notation "hg" => model_over coeff primitive primitive_root.pow_eq_one

attribute [local irreducible] H_dR H_dR_equiv H_dR_cup H_dR_pullback
  HasTraceRow invariantMixed incidenceClass kunnethPushforward

/-- On any affine test open the actual degree-seven cup has a representative
whose refinement is the cup of the two-form edges up to a Čech boundary. -/
theorem incidence_hasTraceRow :
    let x := H_dR_pullback (F).hP hW hP 4 (incidenceClass V t r c hc j a ha hs hD hT)
    let κ := H_dR_cup (Q) hW 4 3 x
      (H_dR_pullback (M).h₂ hW hasCoordinateCover 3 (column.cohomologyClass hasCoordinateCover))
    HasTraceRow (M) hX hW gradientRefinement coefficientTrace (sections 0)
      (invariantMixed (M) hX hasCoordinateCover hW hg x) κ
      (H_dR_pullback (f := f) (Eq.symm (Category.assoc f j c)) hX hD 1
        (theta V t r c hc j a ha hs hD hT)) := by
  have : SmoothOfRelativeDimension 1 (s) := smoothOfRelativeDimension_comp 0 1 (f ≫ j) c
  have : SmoothOfRelativeDimension 3 (toBase coeff) :=
    CycleQ2MonicGenericSmooth.explicit_projective_smooth
  have : SmoothOfRelativeDimension 4 (Q) :=
    CycleQ2ProductFramedOpen.smooth_product (s) (toBase coeff) 3
  intro x κ
  exact transfer (M) hX hasCoordinateCover hW gradientRefinement coefficientTrace
    column (sections 0) (sections_eq 0) modelTrace modelTrace_eq
    (invariantMixed (M) hX hasCoordinateCover hW hg x) κ
    (H_dR_pullback (f := f) (Eq.symm (Category.assoc f j c)) hX hD 1
      (theta V t r c hc j a ha hs hD hT))
    (model_hasTraceRow (M) hX hW x)
    (CycleQ2AffineCupRow.exists_incidence_row V t r c hc j a ha hs hD hT f)

end Incidence
end CycleQ2AtlasFiltered
end

#print axioms CycleQ2AtlasFiltered.incidence_hasTraceRow
