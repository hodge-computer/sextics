import Proposal.IncidenceMonicProduct

/-!
# Comparing the product time wedge with the monic model

Transport the logarithmic generator to the generic ambient threefold.
On the splitting field the time wedge over the product cover then agrees
with the prefixed spatial cochain over the monic coordinate cover.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericHodgeModel (morphism_overBase genericHodgeIso genericHodgeIso_over
  genericHodgeIso_inv_over)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2HodgeTwistCoefficientChange (morphism morphism_preimage_coordinate)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2MonicGenericAmbientChart (genericCoeff_vertex)
open CycleQ2GenericHodgeCanonicalTrace (normalGradient_span)
open CycleQ2GenericDoublePoleAtlas (transport_preimage)
open CycleQ2GenericTraceCorner (genericCover genericCorner modelCover modelCorner)
open CycleQ2RelativeHodgePullback (pull differential inter_le)
open CycleQ2MarkedFilteredPullback (pullRow)
open CycleQ2IncidenceSupported (timeWedge timeWedge_closed)
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm)
open CycleQ2IncidenceSupported.TimeKernel (timeForm changeRow)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)

section Rows

variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
  {s : X ⟶ Spec (CommRingCat.of k)} {t : Y ⟶ Spec (CommRingCat.of k)}
  {r : Z ⟶ Spec (CommRingCat.of k)} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
  (hf : f ≫ t = s) (hg : g ≫ r = t) (hh : h ≫ r = s)
  (A : FinAffineCover X) (B : FinAffineCover Y) (C : FinAffineCover Z)
  (a : Fin A.m → Fin B.m) (b : Fin B.m → Fin C.m)
  (ha : Subordinate f A B a) (hb : Subordinate g B C b)
  (c : Fin A.m → Fin C.m) (hc : Subordinate h A C c)

theorem pullRow_composite (e : f ≫ g = h) (he : b ∘ a = c)
    (p q : ℕ) (z : cechObj r C.open_ p q) :
    pullRow hf A B a ha p q (pullRow hg B C b hb p q z) = pullRow hh A C c hc p q z := by
  subst h c
  funext α
  let i := inter_le A.open_ B.open_ a ha α
  let j := inter_le B.open_ C.open_ b hb (a ∘ α)
  let l := inter_le A.open_ C.open_ (b ∘ a) hc α
  have eq : (secPullback hf i).comp (secPullback hg j) = secPullback hh l := by
    ext x
    exact KunnethPullbackAux.appLE_appLE_apply f g _ _ _ j i x
  exact (congrArg (fun m => m (z (b ∘ a ∘ α))) (deRhamMap_comp (secPullback hf i)
    (secPullback hg j) p).symm).trans (congrArg (fun m => deRhamMap m p (z (b ∘ a ∘ α))) eq)

theorem pullRow_indices (d : Fin A.m → Fin B.m) (hd : Subordinate f A B d)
    (e : a = d) (p q : ℕ) (z : cechObj t B.open_ p q) :
    pullRow hf A B a ha p q z = pullRow hf A B d hd p q z := by
  subst d
  rfl

end Rows

section Transport

private theorem inverse_open (i : Fin genericCover.m) :
    genericCover.open_ i ≤ genericHodgeIso.inv ⁻¹ᵁ modelCover.open_ i := by
  rw [← transport_preimage genericHodgeIso modelCover i, ← Scheme.Hom.comp_preimage,
    Iso.inv_hom_id]
  exact le_rfl

local notation "pb" => pullRow (t := ambientToField) genericHodgeIso_over modelCover
  genericCover id (fun i => Eq.ge (transport_preimage genericHodgeIso modelCover i))

/-- Every closed model cochain can be used as a cochain on the ambient threefold. -/
theorem transport_row (z : cechObj (toBase coeff) modelCover.open_ 3 3)
    (hz : cechDiff (toBase coeff) modelCover.open_ 3 3 z = 0) :
    ∃ w : cechObj ambientToField genericCover.open_ 3 3,
      cechDiff ambientToField genericCover.open_ 3 3 w = 0 ∧ (pb) 3 3 w = z := by
  refine ⟨pullRow (s := ambientToField) genericHodgeIso_inv_over genericCover modelCover id
    inverse_open 3 3 z, ?_, ?_⟩
  · refine (differential (s := ambientToField) genericHodgeIso_inv_over genericCover.open_
      modelCover.open_ id inverse_open 3 3 z).trans ?_
    rw [hz, map_zero]
  · refine (pullRow_composite (t := ambientToField) genericHodgeIso_over
      genericHodgeIso_inv_over (Category.id_comp (toBase coeff)) modelCover genericCover
      modelCover id id (fun i => (transport_preimage genericHodgeIso modelCover i).ge) inverse_open
      (Refinement.id modelCover).index (Refinement.id modelCover).le_open
      genericHodgeIso.hom_inv_id rfl 3 3 z).trans ?_
    rw [pullRow_id, Refinement.cochainMap_id]
    rfl

end Transport

section Comparison

variable (E : Type) [Field E] [CharZero E] [Algebra genericField E]

local instance : SmoothOfRelativeDimension 3 (toBase coeff) :=
  CycleQ2MonicGenericSmooth.explicit_projective_smooth

local instance : SmoothOfRelativeDimension 3 (toBase (extendedCoeff E)) :=
  extended_smooth E

local notation "φ" => extendedCoeff E
local notation "s" => toBase (φ)
local notation "r" => (s) ≫ specBase genericField E
local notation "T" => V (φ) (extended_monic E)
local notation "D" => monicProduct E
local notation "U" => FinAffineCover.ofAffine (Spec (CommRingCat.of E))
local notation "W" => KProdData.cover (D) (U) genericCover
local notation "q" => morphism coeff (algebraMap genericField E)
local notation "pb" => pullRow (t := ambientToField) genericHodgeIso_over modelCover
  genericCover id (fun i => Eq.ge (transport_preimage genericHodgeIso modelCover i))
local notation "liftRow" => pull (morphism_overBase (S := E) coeff)
  (FinAffineCover.open_ (T)) (FinAffineCover.open_ (V coeff genericCoeff_vertex)) id
  (fun i => Eq.ge (morphism_preimage_coordinate coeff (algebraMap genericField E) i))

/-- Pullback of the spatial row in the explicit coordinates of the extended model. -/
abbrev monicRow (z : cechObj ambientToField genericCover.open_ 3 3) :
    cechObj (r) (T).open_ 3 3 := (liftRow) 3 3 ((pb) 3 3 z)

private theorem corner_comap {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {A : FinAffineCover X} {B : FinAffineCover Y} (a : Fin A.m → Fin B.m)
    (ha : Subordinate f A B a) (F : CornerFunctional sX A 2 2 k)
    (G : CornerFunctional sY B 2 2 k) (h : G = F.comap hf B a ha)
    (z : cechObj sY B.open_ 3 3) :
    G.toLinearMap (z G.index) = F.toLinearMap (pullRow hf A B a ha 3 3 z F.index) := by
  subst G
  rfl

private theorem corner_apply {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {A : FinAffineCover X}
    (i : Fin 4 → Fin A.m) (L : deRhamSec sX (A.inter i) 3 →ₗ[k] k)
    (he : ∀ η : deRhamSec sX (A.inter i) 2, L (deRhamDiff k (Sec sX (A.inter i)) 2 η) = 0)
    (hf : ∀ (j : Fin 4) (θ : deRhamSec sX (A.inter (i ∘ j.succAbove)) 3),
      L (deRhamSecRes sX (opensInter_le_face A.open_ i j) 3 θ) = 0)
    (F : CornerFunctional sX A 2 2 k) (h : F = ⟨i, L, he, hf⟩)
    (z : cechObj sX A.open_ 3 3) :
    F.toLinearMap (z F.index) = L (z i) := by
  subst F
  rfl

private theorem corner_model (z : cechObj (toBase coeff) modelCover.open_ 3 3) :
    modelCorner.toLinearMap (z modelCorner.index) =
      orderedSectionTrace coeff normalGradient_span genericCoeff_vertex
        (z (I coeff genericCoeff_vertex)) :=
  corner_apply (sX := toBase coeff) (A := modelCover) (I coeff genericCoeff_vertex)
    (orderedSectionTrace coeff normalGradient_span genericCoeff_vertex)
    (CycleQ2SharedNativeTraceLinear.orderedSectionTrace_differential coeff normalGradient_span
      genericCoeff_vertex)
    (CycleQ2SharedNativeTraceLinear.orderedSectionTrace_face coeff normalGradient_span
      genericCoeff_vertex) modelCorner rfl z

private theorem corner_row (z : cechObj ambientToField genericCover.open_ 3 3) :
    genericCorner.toLinearMap (z genericCorner.index) =
      orderedSectionTrace coeff normalGradient_span genericCoeff_vertex
        ((pb) 3 3 z (I coeff genericCoeff_vertex)) :=
  (corner_comap (sY := ambientToField) genericHodgeIso_over (B := genericCover) id
    (fun i => (transport_preimage genericHodgeIso modelCover i).ge) modelCorner genericCorner rfl z).trans
    (corner_model ((pb) 3 3 z))

/-- Choose one spatial cochain of trace three for the product trace and
for the relative ordered trace on the splitting field. -/
theorem monic_generator :
    ∃ w : cechObj ambientToField genericCover.open_ 3 3,
      cechDiff ambientToField genericCover.open_ 3 3 w = 0 ∧
      genericCorner.toLinearMap (w genericCorner.index) = 3 ∧
      cechDiff (s) (T).open_ 3 3
        (changeRow genericField (s) (T).open_ 3 3 (monicRow E w)) = 0 ∧
      orderedSectionTrace (φ) (extended_gradient E) (extended_monic E)
        (changeRow genericField (s) (T).open_ 3 3 (monicRow E w) (I (φ) (extended_monic E))) = 3 := by
  obtain ⟨z, hz, ht, hd, he⟩ := CycleQ2IncidencePointTrace.generator_pair coeff genericCoeff_vertex
    normalGradient_span (extended_monic E) (extended_gradient E)
  obtain ⟨w, hw, rfl⟩ := transport_row z hz
  exact ⟨w, hw, (corner_row w).trans ht, hd, he⟩

private theorem sub_model (i : Fin (T).m) :
    (T).open_ i ≤ (q) ⁻¹ᵁ modelCover.open_ i :=
  (morphism_preimage_coordinate coeff (algebraMap genericField E) i).ge

private theorem sub_ambient (i : Fin (T).m) :
    (T).open_ i ≤ (D).π₂ ⁻¹ᵁ genericCover.open_ i := by
  have h : (D).π₂ = (q) ≫ genericHodgeIso.hom := rfl
  rw [h, Scheme.Hom.comp_preimage]
  exact (sub_model E i).trans ((q).preimage_mono
    (transport_preimage genericHodgeIso modelCover i).ge)

/-- Each coordinate chart is the rectangle with the whole time point. -/
def coordinateRefinement : Refinement (W) (T) where
  index i := finProdFinEquiv ((0 : Fin 1), i)
  le_open i := by
    apply le_inf
    · exact le_preimage_top _ _
    · simp only [KProdData.coverSnd, Equiv.symm_apply_apply]
      exact sub_ambient E i

theorem model_projection (z : cechObj ambientToField genericCover.open_ 3 3) :
    (coordinateRefinement E).cochainMap 3 3
      (pullRow (D).h₂ (W) genericCover KProdData.coverSnd ((D).cover_le_snd (U) genericCover)
        3 3 z) = monicRow E z := by
  rw [CycleQ2IncidenceBoundaryColumn.pullRow_refine]
  have hind : KProdData.coverSnd ∘ (coordinateRefinement E).index = id := by
    funext i
    exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply ((0 : Fin 1), i))
  refine Eq.trans ?_ (pullRow_composite (morphism_overBase (S := E) coeff)
    (t := toBase coeff) genericHodgeIso_over (D).h₂ (T) modelCover
    genericCover id id (sub_model E)
    (fun i => (transport_preimage genericHodgeIso modelCover i).ge)
    id (sub_ambient E) rfl rfl 3 3 z).symm
  exact pullRow_indices _ _ _ _ _ _ _ hind 3 3 z

private theorem prefix_refine {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {B C : FinAffineCover X} (ρ : Refinement B C)
    (ω : deRhamSec sX ⊤ 1) (z : cechObj sX B.open_ 3 3) :
    ρ.cochainMap 4 3 (prefixForm ω (fun _ => le_top) z) =
      prefixForm ω (fun _ => le_top) (ρ.cochainMap 3 3 z) := by
  funext α
  refine (deRhamMap_wedge (secRes sX (ρ.inter_le α)) 1 3
    (deRhamSecRes sX le_top 1 ω) (z (ρ.index ∘ α))).trans ?_
  exact congrArg (fun u => deRhamWedge k _ 1 3 u (ρ.cochainMap 3 3 z α))
    (deRhamSecRes_comp_apply sX (ρ.inter_le α) le_top 1 ω)

/-- The time wedge on the product restricts to the prescribed absolute
four-form on the monic charts. -/
theorem monic_time_wedge (z : cechObj ambientToField genericCover.open_ 3 3)
    (ω : deRhamSec (specBase genericField E) ⊤ 1) (τ : E)
    (hω : deRhamMap (secPullback (D).h₁ (le_preimage_top (D).π₁ ⊤)) 1 ω =
      timeForm genericField (s) τ ⊤) :
    (coordinateRefinement E).cochainMap 4 3 (timeWedge (D) (U) genericCover ω z) =
      prefixForm (timeForm genericField (s) τ ⊤) (fun _ => le_top) (monicRow E z) := by
  rw [timeWedge, prefix_refine, hω]
  exact congrArg (prefixForm (timeForm genericField (s) τ ⊤) (fun _ => le_top))
    (model_projection E z)

private theorem class_transfer {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {B C J : FinAffineCover X}
    (ρ : Refinement B C) (ν : Refinement C J)
    (w : cechObj sX B.open_ 4 3) (hw : cechDiff sX B.open_ 4 3 w = 0)
    (v : cechObj sX C.open_ 4 3) (e : ρ.cochainMap 4 3 w = v) :
    ∃ hv : cechDiff sX C.open_ 4 3 v = 0,
      (ν.comp ρ).mapH 4 3 ((cechFormComplex sX B 4).mkH 3 w hw) =
        ν.mapH 4 3 ((cechFormComplex sX C 4).mkH 3 v hv) := by
  subst v
  refine ⟨by rw [ρ.cochainMap_diff, hw, map_zero], ?_⟩
  rw [Refinement.mapH_comp, LinearMap.comp_apply]
  rfl

/-- Transfer the degree formula on the coordinate cover to the product.
The cochain comparison is supplied by `monic_time_wedge`. -/
theorem degree_from_wedge {k : Type} [Field k] {X Y P : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {sP : P ⟶ Spec (CommRingCat.of k)} (A : KProdData sX sY sP)
    (B : FinAffineCover X) (C : FinAffineCover Y) {J R : FinAffineCover P}
    (ρ : Refinement (A.cover B C) J) (ν : Refinement J R)
    (ω : deRhamSec sX ⊤ 1) (w : cechObj sY C.open_ 3 3) (hw : cechDiff sY C.open_ 3 3 w = 0)
    (v : cechObj sP J.open_ 4 3) (e : ρ.cochainMap 4 3 (timeWedge A B C ω w) = v)
    (x : H_cech sP R 4 3) (m : ℕ)
    (h : ∀ hv : cechDiff sP J.open_ 4 3 v = 0,
      (3 : ℕ) • (-x) = m • ν.mapH 4 3 ((cechFormComplex sP J 4).mkH 3 v hv)) :
    (3 : ℕ) • (-x) = m • (ν.comp ρ).mapH 4 3
      ((cechFormComplex sP (A.cover B C) 4).mkH 3 (timeWedge A B C ω w)
        (timeWedge_closed A B C ω w hw)) := by
  obtain ⟨hv, eq⟩ := class_transfer ρ ν _ (timeWedge_closed A B C ω w hw) v e
  exact (h hv).trans (congrArg (m • ·) eq.symm)

end Comparison
end CycleQ2IncidenceCupGlobal
end

#print axioms CycleQ2IncidenceCupGlobal.monic_generator
#print axioms CycleQ2IncidenceCupGlobal.model_projection
#print axioms CycleQ2IncidenceCupGlobal.monic_time_wedge
#print axioms CycleQ2IncidenceCupGlobal.degree_from_wedge
