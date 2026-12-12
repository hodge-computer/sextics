import Proposal.AtlasFiltered
import Proposal.AffineTraceInjective
import Proposal.MonicTopTrace
import Proposal.FilteredCupTrace
import Proposal.IncidenceTraceRow
import Proposal.NativeFixedStructureColumn
import Proposal.NativeGenericFixedH3Geometry
import Proposal.NativeSharedTraceAction
import Proposal.GeometricMarkedUpperInvariance

/-!
# The filtered mixed term of the actual incidence class

Projecting to the invariant mixed term preserves the marked trace. On an
affine test open it has a filtered representative, so the trace is obtained
from an ordinary coherent three-cocycle of top forms. The representative
constructed here is for the projection, without a support assertion.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2AtlasFiltered

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2FilteredCup (FiltrationTwo)
open CycleQ2MarkedFilteredPullback (pullRow)
open CycleQ2CurveCupRow (onAffine)

section Refinement
variable {k : Type} [Field k] {X Y P : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {sP : P ⟶ Spec (CommRingCat.of k)}
    (D : KProdData sX sY sP) (U : FinAffineCover X)
    {V G : FinAffineCover Y} (ρ : Refinement V G)

/-- Refine only the spatial factor of the product cover. -/
def spatialRefinement : Refinement (D.cover U V) (D.cover U G) where
  index := prodIdx id ρ.index
  le_open i := by
    intro x hx
    change x ∈ prodRect D.π₁ D.π₂ (U.open_ (KProdData.coverFst (prodIdx id ρ.index i)))
      (V.open_ (KProdData.coverSnd (prodIdx id ρ.index i)))
    rw [coverFst_prodIdx, coverSnd_prodIdx]
    exact ⟨hx.1, ρ.le_open _ hx.2⟩

include ρ in
theorem refine_mem [Y.IsSeparated] (hY : Nonempty (FinAffineCover Y)) (n p : ℕ)
    {z : H_dR sY hY (Int.ofNat n)} (hz : z ∈ filtration sY V hY n p) :
    z ∈ filtration sY G hY n p := by
  have h := pullback_mem G V hY hY (f := 𝟙 Y) (s := sY) (Category.id_comp sY)
    ρ.index ρ.le_open n p hz
  rw [H_dR_pullback_id] at h
  exact h

end Refinement

section Row
variable {k : Type} [Field k] {X Y P : Scheme}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated] [IsAffine X]
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {sP : P ⟶ Spec (CommRingCat.of k)} [SmoothOfRelativeDimension 4 sP]
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    {V G : FinAffineCover Y} (ρ : Refinement V G)
    (τ : CornerFunctional sY V 2 2 k)
    (R : CycleQ2DoublePoleCech.ResidueSections sY G)

local notation "U" => FinAffineCover.ofAffine X
local notation "A" => D.cover U V
local notation "W" => D.cover U G
local notation "B" => cechDeRhamBicomplex sP W
local notation "T" => cechDeRhamComplex sP W

/-- Record the actual comparison on the refined cover, including its
Čech primitive. The coefficient equality is in the affine de Rham quotient. -/
def HasTraceRow (z : H_dR sP hP 4) (κ : H_dR sP hP 7) (θ : H_dR sX hX 1) : Prop :=
  ∃ (v : (B).totObj 4) (hv : (B).totD 4 v = 0)
    (w : cechObj sP (A).open_ 4 3) (b : cechObj sP (W).open_ 4 2)
    (ht : (cechDeRhamBicomplex sP (A)).totD 7
      ((cechDeRhamBicomplex sP (A)).totSingle (rfl : 4 + 3 = 7) w) = 0),
    H_dR_equiv sP hP (W) 4 ((T).mkH 4 v hv) = z ∧
    FiltrationTwo sP (W) v ∧ cechDiff sP (A).open_ 4 3 w = 0 ∧
    (spatialRefinement D U ρ).cochainMap 4 3 w -
      cechCupTerm sP (W) 2 2 2 1 (v 2 2 ⟨rfl⟩)
        (pullRow D.h₂ (W) G KProdData.coverSnd (D.cover_le_snd U G) 2 1 R.edges) =
        cechDiff sP (W).open_ 4 2 b ∧
    H_dR_equiv sP hP (A) 7 ((cechDeRhamComplex sP (A)).mkH 7
      ((cechDeRhamBicomplex sP (A)).totSingle (rfl : 4 + 3 = 7) w) ht) = κ ∧
    onAffine sX hX θ =
      (exactForms k (Sec sX ⊤) 1).mkQ (D.traceRow U V (0 : Fin 1) τ 1 w)

theorem hasTraceRow_of_mem (z : H_dR sP hP 4) (hz : z ∈ filtration sP (A) hP 4 2) :
    HasTraceRow D hX hP ρ τ R z
      (H_dR_cup sP hP 4 3 z (H_dR_pullback D.h₂ hP hY 3 (R.cohomologyClass hY)))
      (kunnethPushforward D hX hY hP 1 6 (τ.onH_dR hY 5 rfl)
        (H_dR_cup sP hP 4 3 z (H_dR_pullback D.h₂ hP hY 3 (R.cohomologyClass hY)))) := by
  obtain ⟨v, hv, fv, rfl⟩ := (mem_filtration_iff (W) hP 4 2 z).mp
    (refine_mem (spatialRefinement D U ρ) hP 4 2 hz)
  obtain ⟨w, hw, ⟨b, hb⟩, e⟩ := CycleQ2FilteredCupTrace.filtered_trace D V τ (W) hX hY hP
    (spatialRefinement D U ρ) G KProdData.coverSnd (D.cover_le_snd U G) R v hv fv
  have ht := CycleQ2FilteredCupTrace.closed_top (A) w hw
  obtain ⟨hd, he⟩ := CycleQ2MarkedFilteredPullback.cup_class D.h₂ (W) G KProdData.coverSnd
    (D.cover_le_snd U G) hP hY R v hv fv
  refine ⟨v, hv, w, b, ht, rfl, fv, hw, hb, ?_, e⟩
  exact (CycleQ2FilteredCupTrace.top_class (spatialRefinement D U ρ)
    hP w _ ht hd b hb).trans he.symm

/-- On an affine curve the trace detects the entire cup in degree seven.
Consequently a filtered representative of the invariant mixed term suffices
to recover a representative of the cup of the unprojected class. -/
theorem hasTraceRow_invariant [CharZero k] [SmoothOfRelativeDimension 1 sX]
    [SmoothOfRelativeDimension 3 sY] (hm : V.m ≤ 4)
    {g : Y ⟶ Y} (hg : g ≫ sY = sY)
    (hη : H_dR_pullback hg hY hY 3 (R.cohomologyClass hY) = R.cohomologyClass hY)
    (tr : H_dR sY hY 6 →ₗ[k] k) (heq : tr = τ.onH_dR hY 5 rfl)
    (hi : Function.Injective tr) (htr : tr.comp (H_dR_pullback hg hY hY 6) = tr)
    (z : H_dR sP hP 4)
    (hz : invariantMixed D hX hY hP hg z ∈ filtration sP (A) hP 4 2) :
    let κ := H_dR_cup sP hP 4 3 z (H_dR_pullback D.h₂ hP hY 3 (R.cohomologyClass hY))
    HasTraceRow D hX hP ρ τ R (invariantMixed D hX hY hP hg z) κ
      (kunnethPushforward D hX hY hP 1 6 tr κ) := by
  subst tr
  have hc := CycleQ2AffineTraceInjective.pushforward_injective D hX hY hP V hm _ hi
    (invariantMixed_trace D hX hY hP hg z _ hη _ htr)
  have h := hasTraceRow_of_mem D hX hY hP ρ τ R _ hz
  rw [hc] at h
  exact h

end Row

section Weighted
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient)
open CycleQ2GenericOrbitAction (model_over model_cube)
open CycleQ2NativeFixedDeRham (coordinateCover coordinateCover_stable)
attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

/-- Use the nontrivial structure-sheaf character on the four coordinate charts. -/
theorem weighted_mem {k : Type} [Field k] [CharZero k]
    (φ : CoeffRing →+* k) (hu : IsUnit (φ vertexCoefficient))
    (a : k) (ha : a ^ 3 = 1) (hne : a ≠ 1)
    {X P : Scheme} [IsAffine X] [X.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of k)} {sP : P ⟶ Spec (CommRingCat.of k)}
    (D : KProdData sX (toBase φ) sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover (threefold φ))) (hP : Nonempty (FinAffineCover P))
    (z : H_dR sP hP 4) :
    invariantMixed D hX hY hP (model_over φ a ha) z ∈
      filtration sP (D.cover (FinAffineCover.ofAffine X) (coordinateCover φ hu)) hP 4 2 := by
  obtain ⟨hf, h₀⟩ := CycleQ2NativeFixedStructureColumn.fixed_finite_and_finrank_zero φ hu a ha hne
  exact invariantMixed_mem D hX hY hP (model_over φ a ha) (FinAffineCover.ofAffine X)
    (coordinateCover φ hu) (coordinateCover_stable φ hu a ha) h₀ (model_cube φ a ha) z

end Weighted

section Model
open CycleQ2MonicGenericAmbientChart (K genericCoeff_vertex)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_over)
open CycleQ2GenericSharedCanonicalTrace (hasCoordinateCover modelTrace originalTrace)
open CycleQ2GenericOrbitAction
  (primitive primitive_root primitive_ne_one modelIso model_over model_cube generator generator_over)
open CycleQ2GenericDoublePoleAtlas (gradientCover chartIndex gradientPatch_le_chart)
open CycleQ2NativeUpperFrame (upperClass)
open CycleQ2IncidenceTraceRow (column coordinates coefficientTrace upperClass_model modelTrace_eq)

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated
  CycleQ2GenericSharedCanonicalTrace.ambientSeparated

local notation "hg" => model_over coeff primitive primitive_root.pow_eq_one

def gradientRefinement : Refinement coordinates gradientCover :=
  ⟨chartIndex, gradientPatch_le_chart⟩

attribute [local irreducible] H_dR H_dR_equiv H_dR_cup H_dR_pullback

private theorem fixed_of_eq {M : Type} (f : M → M) {x y : M} (he : x = y)
    (h : f x = x) : f y = y := he ▸ h

theorem column_fixed :
    H_dR_pullback hg hasCoordinateCover hasCoordinateCover 3
      (column.cohomologyClass hasCoordinateCover) = column.cohomologyClass hasCoordinateCover :=
  fixed_of_eq (H_dR_pullback hg hasCoordinateCover hasCoordinateCover 3)
    (upperClass_model CycleQ2NativeGenericDoublePoleResidue.hasCover)
    (CycleQ2InvariantResidueSections.fixed_pullback (K := K) ambientToField generator.hom
      generator_over (toBase coeff) genericHodgeIso.hom genericHodgeIso_over
      (modelIso coeff primitive primitive_root.pow_eq_one).hom (hg)
      CycleQ2NativeGenericFixedH3Dimension.action_intertwines.symm
      hasCoordinateCover CycleQ2NativeGenericDoublePoleResidue.hasCover 3 (upperClass 0)
      CycleQ2MarkedUpperInvariance.marked_upper_fixed)

variable {X P : Scheme} [IsAffine X] [X.IsSeparated] [P.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
  (D : KProdData sX (toBase coeff) sP) (hX : Nonempty (FinAffineCover X))
  (hP : Nonempty (FinAffineCover P))

/-- The mixed projection on the model needs no assumption about the frame kernel. -/
theorem model_mem (z : H_dR sP hP 4) :
    invariantMixed D hX hasCoordinateCover hP hg z ∈
      filtration sP (D.cover (FinAffineCover.ofAffine X) coordinates) hP 4 2 :=
  weighted_mem coeff (CycleQ2HodgeNormalFirstChart.monicUnit coeff genericCoeff_vertex)
    primitive primitive_root.pow_eq_one primitive_ne_one D hX hasCoordinateCover hP z

/-- The two-form edge of a filtered representative computes the marked trace,
and the resulting top row represents the original unprojected cup. -/
theorem model_hasTraceRow [SmoothOfRelativeDimension 1 sX] [SmoothOfRelativeDimension 4 sP]
    (z : H_dR sP hP 4) :
    let κ := H_dR_cup sP hP 4 3 z
      (H_dR_pullback D.h₂ hP hasCoordinateCover 3 (column.cohomologyClass hasCoordinateCover))
    HasTraceRow D hX hP gradientRefinement coefficientTrace column
      (invariantMixed D hX hasCoordinateCover hP hg z) κ
      (kunnethPushforward D hX hasCoordinateCover hP 1 6 modelTrace κ) := by
  have : SmoothOfRelativeDimension 3 (toBase coeff) :=
    CycleQ2MonicGenericSmooth.explicit_projective_smooth
  exact hasTraceRow_invariant D hX hasCoordinateCover hP gradientRefinement coefficientTrace
    column le_rfl hg column_fixed modelTrace modelTrace_eq CycleQ2MonicTopTrace.modelTrace_injective
    CycleQ2GenericSharedTraceAction.modelTrace_comp_pullback z (model_mem D hX hP z)

end Model
end CycleQ2AtlasFiltered
end
