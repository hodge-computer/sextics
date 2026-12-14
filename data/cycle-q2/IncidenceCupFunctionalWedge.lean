import Proposal.GeometricRelativeHodgePullback
import Proposal.IncidenceCupFunctional
import Proposal.IncidenceCupHyperplaneComparison

section

/-!
# Tracing a spatial class with a time differential

Wedge with the pullback of a fixed one-form sends a spatial three-form
cocycle to the coherent four-form row of the product. The trace returns
the original one-form multiplied by the spatial corner evaluation. This
holds on every time chart, including after coherent descent.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry TensorProduct HodgeComputer.CechDeRham
open Triple.Labels (prefixForm)

variable {K : Type} [Field K] {X Y P Z : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}

theorem Triple.Labels.prefixForm_differential {m : ℕ} {W : Fin m → X.Opens}
    {O : X.Opens} (ω : deRhamSec sX O 1) (hW : ∀ i, W i ≤ O)
    {q : ℕ} (z : cechObj sX W 3 q) :
    cechDiff sX W 4 q (prefixForm ω hW z) = prefixForm ω hW (cechDiff sX W 3 q z) := by
  funext α
  change (∑ n : Fin (q + 2), (-1 : ℤ)^n.val • deRhamSecRes sX (opensInter_le_face W α n) 4
    (prefixForm ω hW z (α ∘ n.succAbove))) =
    deRhamWedge K _ 1 3 (deRhamSecRes sX _ 1 ω)
      (∑ n : Fin (q + 2), (-1 : ℤ)^n.val • deRhamSecRes sX (opensInter_le_face W α n) 3
        (z (α ∘ n.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_zsmul]
  refine congrArg ((-1 : ℤ)^n.val • ·) ?_
  refine (deRhamMap_wedge (secRes sX (opensInter_le_face W α n)) 1 3 _ _).trans ?_
  rw [deRhamSecRes_comp_apply]

variable (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y)

local notation "W" => KProdData.cover D U V

/-- Prefix a pulled spatial three-form cochain by the pulled time differential. -/
def timeWedge (ω : deRhamSec sX ⊤ 1) {q : ℕ} (z : cechObj sY V.open_ 3 q) :
    cechObj sP (W).open_ 4 q :=
  prefixForm (deRhamMap (secPullback D.h₁ (le_preimage_top D.π₁ ⊤)) 1 ω)
    (fun _ ↦ le_top)
    (CycleQ2RelativeHodgePullback.pull D.h₂ (W).open_ V.open_ KProdData.coverSnd
      (D.cover_le_snd U V) 3 q z)

theorem timeWedge_differential (ω : deRhamSec sX ⊤ 1) {q : ℕ} (z : cechObj sY V.open_ 3 q) :
    cechDiff sP (W).open_ 4 q (timeWedge D U V ω z) =
      timeWedge D U V ω (cechDiff sY V.open_ 3 q z) := by
  unfold timeWedge
  rw [Triple.Labels.prefixForm_differential, CycleQ2RelativeHodgePullback.differential]

theorem timeWedge_closed (ω : deRhamSec sX ⊤ 1) {q : ℕ} (z : cechObj sY V.open_ 3 q)
    (hz : cechDiff sY V.open_ 3 q z = 0) :
    cechDiff sP (W).open_ 4 q (timeWedge D U V ω z) = 0 := by
  rw [timeWedge_differential, hz, timeWedge, map_zero]
  funext α
  exact map_zero _

theorem timeWedge_leftTuple (ω : deRhamSec sX ⊤ 1) {q : ℕ} (z : cechObj sY V.open_ 3 q)
    (i : Fin U.m) (β : Fin (q + 1) → Fin V.m) :
    timeWedge D U V ω z (D.leftTuple U V i β) =
      deRhamWedge K _ 1 3
        (deRhamMap (D.leftAlg U V i β) 1 (deRhamSecRes sX le_top 1 ω))
        (deRhamMap (D.rightAlg U V i β) 3 (z β)) := by
  have he : KProdData.coverSnd ∘ D.leftTuple U V i β = β := by
    funext k
    simp [KProdData.coverSnd, KProdData.leftTuple]
  unfold timeWedge prefixForm
  refine congrArg₂ (fun x y ↦ deRhamWedge K _ 1 3 x y) ?_ ?_
  · exact deRhamSecRes_secPullback D.h₁ le_top le_top (D.inter_leftTuple_le_fst U V i β)
      (le_preimage_top D.π₁ ⊤) 1 ω
  · have same {α : Fin (q + 1) → Fin V.m} (e : α = β)
        (h : (W).inter (D.leftTuple U V i β) ≤ D.π₂ ⁻¹ᵁ V.inter α) :
        deRhamMap (secPullback D.h₂ h) 3 (z α) = deRhamMap (D.rightAlg U V i β) 3 (z β) := by
      subst α
      rfl
    exact same he (CycleQ2RelativeHodgePullback.inter_le (W).open_ V.open_
      KProdData.coverSnd (D.cover_le_snd U V) _)

variable [Y.IsSeparated] (i : Fin U.m) (τ : CornerFunctional sY V 2 2 K)

/-- A decomposable value at the corner suffices to compute the entire trace. -/
theorem traceRow_wedge (w : cechObj sP (W).open_ 4 3)
    (α : deRhamSec sX (U.open_ i) 1) (β : deRhamSec sY (V.inter τ.index) 3)
    (hw : w (D.leftTuple U V i τ.index) = deRhamWedge K _ 1 3
      (deRhamMap (D.leftAlg U V i τ.index) 1 α)
      (deRhamMap (D.rightAlg U V i τ.index) 3 β)) :
    D.traceRow U V i τ 1 w = τ.toLinearMap β • α := by
  have h := deRhamTensorMapFun_tensorIns (D.leftAlg U V i τ.index)
    (D.rightAlg U V i τ.index) 1 3 4 rfl α β
  rw [castForm'_rfl] at h
  rw [D.traceRow_tensor U V i τ 1 w _ (hw.trans h.symm), tensorIns_apply_self,
    castForm'_rfl]
  change TensorProduct.rid K (deRhamSec sX (U.open_ i) 1)
    (τ.toLinearMap.lTensor (deRhamSec sX (U.open_ i) 1) (α ⊗ₜ[K] β)) = _
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- The spatial trace gives the coefficient of the chosen differential. -/
theorem traceRow_timeWedge (ω : deRhamSec sX ⊤ 1) (z : cechObj sY V.open_ 3 3) :
    D.traceRow U V i τ 1 (timeWedge D U V ω z) =
      τ.toLinearMap (z τ.index) • deRhamSecRes sX le_top 1 ω :=
  traceRow_wedge D U V i τ _ _ _ (timeWedge_leftTuple D U V ω z i τ.index)

theorem traceRow_eq_of_timeWedge (ω : deRhamSec sX ⊤ 1) (z : cechObj sY V.open_ 3 3)
    (w : cechObj sP (W).open_ 4 3) (b : cechObj sP (W).open_ 4 2)
    (h : w - timeWedge D U V ω z = cechDiff sP (W).open_ 4 2 b) :
    D.traceRow U V i τ 1 w =
      τ.toLinearMap (z τ.index) • deRhamSecRes sX le_top 1 ω := by
  rw [← traceRow_timeWedge D U V i τ]
  apply sub_eq_zero.mp
  rw [← map_sub, h, D.traceRow_boundary]

/-- A spatial calculation on a common refinement gives the normalized
coherent coefficient on a chart of the time scheme. -/
theorem Atlas.functionalAt_timeWedge [CharZero K] [P.IsSeparated] [IsLocallyNoetherian P]
    [Z.IsSeparated] (F : Atlas sP) {R : FinAffineCover P}
    (ν : Refinement (W) R) (ρ : Refinement F.V R)
    {g : Z ⟶ P} [IsClosedImmersion g] (hg : g ≫ sP = sZ) (hI : g.ker = F.I)
    (ω : deRhamSec sX ⊤ 1) (z : cechObj sY V.open_ 3 3)
    (hz : cechDiff sY V.open_ 3 3 z = 0)
    (y : cechObj sP R.open_ 2 1) (hy : cechDiff sP R.open_ 2 1 y = 0)
    (b : cechObj sP R.open_ 4 2)
    (hb : ν.cochainMap 4 3 (timeWedge D U V ω z) -
      cechCupTerm sP R 2 2 2 1 (ρ.cochainMap 2 2 F.twoForms) y = cechDiff sP R.open_ 4 2 b) :
    F.functionalAt D U V i τ ν ρ hg hI (restrictedEdge hg R y hy) =
      τ.toLinearMap (z τ.index) • deRhamSecRes sX le_top 1 ω :=
  (F.functionalAt_apply D U V i τ ν ρ hg hI y hy _ (timeWedge_closed D U V ω z hz) b hb).trans
    (traceRow_timeWedge D U V i τ ω z)

section Naturality

section Tensor

variable {A A' B C : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K A'] [Algebra K B] [Algebra K C]

private def tensorMapLeft (ρ : A →ₐ[K] A') {n : ℕ}
    (t : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n) :
    (tensorBicomplex (deRhamComplex K A') (deRhamComplex K B)).totObj n :=
  fun p q h ↦ (deRhamMap ρ p).rTensor (deRhamModule K B q) (t p q h)

private theorem tensor_comp_left (f : A' →ₐ[K] C) (g : B →ₐ[K] C) (ρ : A →ₐ[K] A') (n : ℕ)
    (t : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n) :
    deRhamTensorMapFun K (f.comp ρ) g n t =
      deRhamTensorMapFun K f g n (tensorMapLeft ρ t) := by
  simp only [deRhamTensorMapFun, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change _ = TensorProduct.lift _ ((deRhamMap ρ p.1).rTensor (deRhamModule K B (n - p.1))
    (t p.1 (n - p.1) ⟨by omega⟩))
  obtain ⟨s, hs⟩ : ∃ s : deRhamModule K A p.1 ⊗[K] deRhamModule K B (n - p.1),
      t p.1 (n - p.1) ⟨by omega⟩ = s := ⟨_, rfl⟩
  rw [hs]
  clear hs
  induction s using TensorProduct.inductionOn with
  | tmul α β =>
    simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.rTensor_tmul]
    apply Subtype.ext
    change (deRhamMap (f.comp ρ) p.1 α).1 * (deRhamMap g (n - p.1) β).1 =
      (deRhamMap f p.1 (deRhamMap ρ p.1 α)).1 * (deRhamMap g (n - p.1) β).1
    rw [deRhamMap_comp, LinearMap.comp_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem tensor_trace_left (ρ : A →ₐ[K] A') (τ : deRhamModule K B 3 →ₗ[K] K)
    (z : deRhamModule K A 1 ⊗[K] deRhamModule K B 3) :
    TensorProduct.rid K _ (τ.lTensor _ ((deRhamMap ρ 1).rTensor _ z)) =
      deRhamMap ρ 1 (TensorProduct.rid K _ (τ.lTensor _ z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul α β =>
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

variable {X' P' : Scheme.{0}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
    (D' : KProdData sX' sY sP') (U' : FinAffineCover X') (i' : Fin U'.m)
    {f : X' ⟶ X} {F : P' ⟶ P} (hf : f ≫ sX = sX') (hF : F ≫ sP = sP')
    (h₁ : F ≫ D.π₁ = D'.π₁ ≫ f) (h₂ : F ≫ D.π₂ = D'.π₂)
    (hi : U'.open_ i' ≤ f ⁻¹ᵁ U.open_ i)

local notation "W'" => KProdData.cover D' U' V
local notation "β" => KProdData.leftTuple D U V i (CornerFunctional.index τ)
local notation "β'" => KProdData.leftTuple D' U' V i' (CornerFunctional.index τ)

include hi h₁ h₂ in
omit [Y.IsSeparated] in
theorem timeCorner_le : (W').inter (β') ≤ F ⁻¹ᵁ (W).inter (β) := by
  rw [D'.inter_leftTuple, D.inter_leftTuple]
  unfold prodRect
  rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
    h₁, h₂, Scheme.Hom.comp_preimage]
  exact inf_le_inf (D'.π₁.preimage_mono hi) le_rfl

include h₁ h₂ in
/-- Naturality of the trace for an arbitrary change of the time scheme. It
suffices that the two cochains agree after pullback at the traced corner. -/
theorem traceRow_natural (w : cechObj sP (W).open_ 4 3) (w' : cechObj sP' (W').open_ 4 3)
    (hw : w' (β') = deRhamMap (secPullback hF (timeCorner_le D U V i τ D' U' i' h₁ h₂ hi))
      4 (w (β))) :
    D'.traceRow U' V i' τ 1 w' = deRhamMap (secPullback hf hi) 1 (D.traceRow U V i τ 1 w) := by
  let h := timeCorner_le D U V i τ D' U' i' h₁ h₂ hi
  have left : (secPullback hF h).comp (D.leftAlg U V i τ.index) =
      (D'.leftAlg U' V i' τ.index).comp (secPullback hf hi) := by
    apply AlgHom.ext
    intro a
    refine (KunnethPullbackAux.appLE_appLE_apply F D.π₁ _ _ _
      (D.inter_leftTuple_le_fst U V i τ.index) h a).trans ?_
    rw [KunnethPullbackAux.appLE_eq_of_eq h₁]
    exact (KunnethPullbackAux.appLE_appLE_apply D'.π₁ f _ _ _ hi
      (D'.inter_leftTuple_le_fst U' V i' τ.index) a).symm
  have right : (secPullback hF h).comp (D.rightAlg U V i τ.index) =
      D'.rightAlg U' V i' τ.index := by
    apply AlgHom.ext
    intro a
    refine (KunnethPullbackAux.appLE_appLE_apply F D.π₂ _ _ _
      (D.inter_leftTuple_le_snd U V i τ.index) h a).trans ?_
    rw [KunnethPullbackAux.appLE_eq_of_eq h₂]
    rfl
  obtain ⟨t, ht⟩ := (formsTensorEquiv (D.leftAlg U V i τ.index) (D.rightAlg U V i τ.index)
    (D.leftRight_bijective U V i τ.index) 4).surjective (w (β))
  rw [formsTensorEquiv_apply] at ht
  rw [D.traceRow_tensor U V i τ 1 w t ht.symm,
    D'.traceRow_tensor U' V i' τ 1 w' (tensorMapLeft (secPullback hf hi) t)]
  · exact tensor_trace_left (secPullback hf hi) _ (t 1 3 ⟨rfl⟩)
  · rw [hw, ← ht, deRhamMap_deRhamTensorMapFun, left, right, tensor_comp_left]

end Naturality

end CycleQ2IncidenceSupported
end

end
