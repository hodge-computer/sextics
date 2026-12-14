import Proposal.IncidenceMarkedDegree

/-!
# Pullback of the incidence atlas to the split generic fiber

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Change of equations for the incidence class under pullback

The two affine atlases may use different generators of the same ideal.
On each punctured chart a transition compares their logarithmic symbols.
The difference of edges, corrected at both ends by those transitions,
extends uniquely to the whole intersection. Its boundary on triples is
the difference of the two ambient rows.
-/

noncomputable section
namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2MarkedFilteredPullback (pullRow)
open CycleQ2RelativeHodgePullback (inter_le)

variable {K : Type} [Field K] {X Y : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}

abbrev generators (G : Atlas sX) (i : Fin G.V.m) : Fin 2 → Sec sX (G.V.open_ i) :=
  atlasGenerators sX G.I G.V G.W G.chart i

section Edges

variable [X.IsSeparated]

variable (G : Atlas sX) {i j : Fin G.V.m} {U : X.Opens} {a b a' b' : Fin 2}
  (ha : U ≤ G.domain i a) (hb : U ≤ G.domain j b)
  (ha' : U ≤ G.domain i a') (hb' : U ≤ G.domain j b')

theorem change_edge :
    G.edge ha' hb' - G.edge ha hb =
      logarithm sX (t := G.generators j) hb hb' -
      logarithm sX (t := G.generators i) ha ha' := by
  exact (G.restricted (ha.trans (G.domain_le i a)) (hb.trans (G.domain_le j b))).edge_diff
    ![a, a'] ![b, b']
    ![inverseChoice sX (t := G.generators i) ha, inverseChoice sX (t := G.generators i) ha']
    ![inverseChoice sX (t := G.generators j) hb, inverseChoice sX (t := G.generators j) hb']
    (by intro n; fin_cases n
        · exact inverseChoice_val sX ha (ha.trans (G.domain_le i a))
        · exact inverseChoice_val sX ha' (ha.trans (G.domain_le i a)))
    (by intro n; fin_cases n
        · exact inverseChoice_val sX hb (hb.trans (G.domain_le j b))
        · exact inverseChoice_val sX hb' (hb.trans (G.domain_le j b)))

end Edges

variable {f : Y ⟶ X} (hf : f ≫ sX = sY)

section Pull

variable [X.IsSeparated]

variable (G : Atlas sX) {i j : Fin G.V.m} {a b : Fin 2} {O P : Y.Opens}
  (ha : O ≤ f ⁻¹ᵁ G.domain i a) (hb : O ≤ f ⁻¹ᵁ G.domain j b)

/-- Pull the edge from its entire domain before restricting on the new scheme. -/
def pulledEdge : deRhamSec sY O 2 :=
  deRhamMap (secPullback hf (show O ≤ f ⁻¹ᵁ (G.domain i a ⊓ G.domain j b) from
    fun _ hx => ⟨ha hx, hb hx⟩)) 2 (G.edge (i := i) (j := j) (a := a) (b := b) inf_le_left inf_le_right)

theorem pulledEdge_res (h : P ≤ O) :
    deRhamSecRes sY h 2 (G.pulledEdge hf ha hb) = G.pulledEdge hf (h.trans ha) (h.trans hb) := by
  unfold pulledEdge
  rw [deRhamSecRes_secPullback hf le_rfl h _ _ 2, deRhamSecRes_id, LinearMap.id_apply]

theorem pulledEdge_eq {V : X.Opens}
    (h : O ≤ f ⁻¹ᵁ V) (hi : V ≤ G.domain i a) (hj : V ≤ G.domain j b) :
    G.pulledEdge hf ha hb = deRhamMap (secPullback hf h) 2 (G.edge hi hj) := by
  unfold pulledEdge
  have hv := deRhamSecRes_secPullback hf (le_inf hi hj) (le_refl O) h
    (show O ≤ f ⁻¹ᵁ (G.domain i a ⊓ G.domain j b) from fun _ hx => ⟨ha hx, hb hx⟩)
    2 (G.edge (i := i) (j := j) (a := a) (b := b) inf_le_left inf_le_right)
  rw [deRhamSecRes_id, LinearMap.id_apply, G.edge_res] at hv
  exact hv

variable [CharZero K] [IsLocallyNoetherian X]

theorem pull_two {c : Fin 2}
    (α : Fin 3 → Fin G.V.m) (h : O ≤ f ⁻¹ᵁ G.V.inter α)
    (x : O ≤ f ⁻¹ᵁ G.domain (α 0) a) (y : O ≤ f ⁻¹ᵁ G.domain (α 1) b)
    (z : O ≤ f ⁻¹ᵁ G.domain (α 2) c) :
    deRhamMap (secPullback hf h) 2 (G.twoForms α) =
      G.pulledEdge hf y z - G.pulledEdge hf x z + G.pulledEdge hf x y := by
  let V := G.domain (α 0) a ⊓ (G.domain (α 1) b ⊓ G.domain (α 2) c)
  have hV : O ≤ f ⁻¹ᵁ V := fun _ hx => ⟨x hx, y hx, z hx⟩
  have h0 : V ≤ G.domain (α 0) a := inf_le_left
  have h1 : V ≤ G.domain (α 1) b := inf_le_right.trans inf_le_left
  have h2 : V ≤ G.domain (α 2) c := inf_le_right.trans inf_le_right
  have hle : V ≤ G.V.inter α := by
    apply le_iInf
    intro n
    fin_cases n
    · exact h0.trans (G.domain_le _ _)
    · exact h1.trans (G.domain_le _ _)
    · exact h2.trans (G.domain_le _ _)
  have he := deRhamSecRes_secPullback hf hle (le_refl O) hV h 2 (G.twoForms α)
  rw [deRhamSecRes_id, LinearMap.id_apply, G.resTwo α hle h0 h1 h2, map_add, map_sub] at he
  rw [he, G.pulledEdge_eq hf y z hV h1 h2, G.pulledEdge_eq hf x z hV h0 h2,
    G.pulledEdge_eq hf x y hV h0 h1]

end Pull

/-- Subordination together with the equality of the pulled ideal on every chart. -/
structure Transport (G : Atlas sX) (F : Atlas sY) where
  label : Fin F.V.m → Fin G.V.m
  le : ∀ i, F.V.open_ i ≤ f ⁻¹ᵁ G.V.open_ (label i)
  ideal : ∀ i, F.I.ideal ⟨F.V.open_ i, F.V.isAffine i⟩ =
    Ideal.span (Set.range (secPullback hf (le i) ∘ G.generators (label i)))

namespace Transport

variable {hf} {G : Atlas sX} {F : Atlas sY} (T : Transport hf G F)
  {i j : Fin F.V.m} {a b a' b' : Fin 2} {P O : Y.Opens}

def old (i : Fin F.V.m) : Fin 2 → Sec sY (F.V.open_ i) :=
  secPullback hf (T.le i) ∘ G.generators (T.label i)

def connector (i : Fin F.V.m) : Transition K (F.generators i) (T.old i) :=
  Classical.choice (Transition.nonempty_of_span_eq
    ((atlas_ideal sY F.I F.V F.W F.chart F.complement i).symm.trans (T.ideal i)))

theorem old_cover (i : Fin F.V.m) :
    ⨆ a, piece sY (T.old i) a = F.W ⊓ F.V.open_ i :=
  (inf_eq_iSup_basicOpen_of_ideal_eq_span sY F.I F.complement (F.V.isAffine i)
    (T.old i) (T.ideal i)).symm

theorem old_open (i : Fin F.V.m) (a : Fin 2) :
    piece sY (T.old i) a = F.V.open_ i ⊓ f ⁻¹ᵁ G.domain (T.label i) a :=
  Scheme.basicOpen_appLE f _ _ (T.le i) (secToΓ sX _ (G.generators (T.label i) a))

theorem old_le (i : Fin F.V.m) (a : Fin 2) :
    piece sY (T.old i) a ≤ f ⁻¹ᵁ G.domain (T.label i) a :=
  (T.old_open i a).le.trans inf_le_right

variable (ha : O ≤ piece sY (T.old i) a) (hb : O ≤ piece sY (T.old j) b)
  (ha' : O ≤ piece sY (T.old i) a') (hb' : O ≤ piece sY (T.old j) b')

theorem inverse_pull {U : X.Opens} (h : O ≤ f ⁻¹ᵁ U) (hu : U ≤ G.domain (T.label i) a) :
    Units.map (secPullback hf h).toMonoidHom
      (inverseChoice sX (t := G.generators (T.label i)) hu) = inverseChoice sY ha := by
  apply Units.ext
  change secPullback hf h (inverseChoice sX (t := G.generators (T.label i)) hu :
    Sec sX U) = _
  rw [inverseChoice_val sX hu (hu.trans (G.domain_le _ _)),
    inverseChoice_val sY ha (ha.trans (piece_le _ _ _))]
  exact (AlgHom.congr_fun (secRes_comp_secPullback hf (hu.trans (G.domain_le _ _))
    (ha.trans (piece_le _ _ _)) h (T.le i)) _).symm

theorem logarithm_pull {U : X.Opens} (h : O ≤ f ⁻¹ᵁ U)
    (hu : U ≤ G.domain (T.label i) a) (hu' : U ≤ G.domain (T.label i) a') :
    deRhamMap (secPullback hf h) 2
      (logarithm sX (t := G.generators (T.label i)) hu hu') = logarithm sY ha ha' := by
  unfold logarithm
  rw [regularImmersionTheta_map]
  congr 1
  funext n
  fin_cases n
  · exact T.inverse_pull ha h hu
  · exact T.inverse_pull ha' h hu'

section Source
variable [X.IsSeparated]

def source : deRhamSec sY O 2 :=
  G.pulledEdge hf (ha.trans (T.old_le i a)) (hb.trans (T.old_le j b))

theorem source_res (h : P ≤ O) :
    deRhamSecRes sY h 2 (T.source ha hb) = T.source (h.trans ha) (h.trans hb) :=
  G.pulledEdge_res hf _ _ h

theorem source_diff :
    T.source ha' hb' - T.source ha hb = logarithm sY hb hb' - logarithm sY ha ha' := by
  let U := (G.domain (T.label i) a ⊓ G.domain (T.label i) a') ⊓
    (G.domain (T.label j) b ⊓ G.domain (T.label j) b')
  have h : O ≤ f ⁻¹ᵁ U := fun _ hx =>
    ⟨⟨T.old_le i a (ha hx), T.old_le i a' (ha' hx)⟩,
     ⟨T.old_le j b (hb hx), T.old_le j b' (hb' hx)⟩⟩
  have hi : U ≤ G.domain (T.label i) a := inf_le_left.trans inf_le_left
  have hi' : U ≤ G.domain (T.label i) a' := inf_le_left.trans inf_le_right
  have hj : U ≤ G.domain (T.label j) b := inf_le_right.trans inf_le_left
  have hj' : U ≤ G.domain (T.label j) b' := inf_le_right.trans inf_le_right
  unfold source
  rw [G.pulledEdge_eq hf _ _ h hi' hj', G.pulledEdge_eq hf _ _ h hi hj, ← map_sub,
    G.change_edge hi hj hi' hj', map_sub, T.logarithm_pull hb hb' h hj hj',
    T.logarithm_pull ha ha' h hi hi']

end Source

abbrev Choice := Fin 2 × Fin 2

def both (i : Fin F.V.m) (u : Choice) :=
  F.domain i u.1 ⊓ piece sY (T.old i) u.2

theorem both_le (i : Fin F.V.m) (u : Choice) : T.both i u ≤ F.V.open_ i :=
  inf_le_left.trans (F.domain_le _ _)

theorem both_covers (i : Fin F.V.m) : ⨆ u, T.both i u = F.W ⊓ F.V.open_ i := by
  unfold both
  simp_rw [iSup_prod, ← inf_iSup_eq, ← iSup_inf_eq, T.old_cover, F.domain_iSup, inf_idem]

variable {u v u' v' : Choice} (x : O ≤ T.both i u) (y : O ≤ T.both j v)
  (x' : O ≤ T.both i u') (y' : O ≤ T.both j v')

section Correction
variable [X.IsSeparated] [Y.IsSeparated]

def correction : deRhamSec sY O 2 :=
  T.source (x.trans inf_le_right) (y.trans inf_le_right) -
  F.edge (x.trans inf_le_left) (y.trans inf_le_left) +
  mixedEdge sY (T.connector i) (x.trans inf_le_left) (x.trans inf_le_right) -
  mixedEdge sY (T.connector j) (y.trans inf_le_left) (y.trans inf_le_right)

theorem correction_res (h : P ≤ O) :
    deRhamSecRes sY h 2 (T.correction x y) = T.correction (h.trans x) (h.trans y) := by
  unfold correction
  rw [map_sub, map_add, map_sub, source_res, edge_res, mixedEdge_res, mixedEdge_res]

theorem correction_independent : T.correction x y = T.correction x' y' := by
  have ep := T.source_diff (x.trans inf_le_right) (y.trans inf_le_right)
    (x'.trans inf_le_right) (y'.trans inf_le_right)
  have et := F.change_edge (x.trans inf_le_left) (y.trans inf_le_left)
    (x'.trans inf_le_left) (y'.trans inf_le_left)
  have ei := mixedEdge_diff sY (T.connector i) (x.trans inf_le_left) (x.trans inf_le_right)
    (x'.trans inf_le_left) (x'.trans inf_le_right)
  have ej := mixedEdge_diff sY (T.connector j) (y.trans inf_le_left) (y.trans inf_le_right)
    (y'.trans inf_le_left) (y'.trans inf_le_right)
  unfold correction
  rw [eq_add_of_sub_eq ep, eq_add_of_sub_eq et, eq_add_of_sub_eq ei, eq_add_of_sub_eq ej]
  abel

end Correction

section Patching

variable {q : ℕ} (α : Fin (q + 1) → Fin F.V.m)

def tile (β : Fin (q + 1) → Choice) : Y.Opens := ⨅ n, T.both (α n) (β n)

theorem tile_le (β : Fin (q + 1) → Choice) (n : Fin (q + 1)) :
    T.tile α β ≤ T.both (α n) (β n) := iInf_le _ _

theorem tile_inter (β : Fin (q + 1) → Choice) : T.tile α β ≤ F.V.inter α :=
  le_iInf fun n => (T.tile_le α β n).trans (T.both_le _ _)

theorem tile_covers : ⨆ β, T.tile α β = F.W ⊓ F.V.inter α := by
  refine le_antisymm (iSup_le fun β => le_inf ?_ (T.tile_inter α β)) ?_
  · exact (T.tile_le α β 0).trans ((le_iSup _ _).trans ((T.both_covers _).le.trans inf_le_left))
  intro y hy
  have he : ∀ n, ∃ u, y ∈ T.both (α n) u := by
    intro n
    apply Opens.mem_iSup.mp
    rw [T.both_covers]
    exact ⟨hy.1, opensInter_le _ α n hy.2⟩
  choose β hβ using he
  exact Opens.mem_iSup.mpr ⟨β, (mem_opensInter (fun n => T.both (α n) (β n)) id y).mpr hβ⟩

variable [Y.IsSeparated] [CharZero K] [IsLocallyNoetherian Y]

theorem glue (w : ∀ β, deRhamSec sY (T.tile α β) 2)
    (hw : ∀ β γ (U : Y.Opens) (h : U ≤ T.tile α β) (k : U ≤ T.tile α γ),
      deRhamSecRes sY h 2 (w β) = deRhamSecRes sY k 2 (w γ)) :
    ∃! z : deRhamSec sY (F.V.inter α) 2, ∀ β, deRhamSecRes sY (T.tile_inter α β) 2 z = w β := by
  let e := (Fintype.equivFin (Fin (q + 1) → Choice)).symm
  have ha (β) : IsAffineOpen (T.tile α β) :=
    IsAffineOpen.iInf fun n =>
      ((F.V.isAffine (α n)).basicOpen _).inf ((F.V.isAffine (α n)).basicOpen _)
  have hc : ⨆ n, T.tile α (e n) = F.W ⊓ F.V.inter α := by
    rw [Equiv.iSup_comp, T.tile_covers]
  obtain ⟨z, hz, hu⟩ := atlas_extends sY (F.V.inter_isAffine α) (T.tile α ∘ e)
    (fun n => ha (e n)) 2 F.I F.W F.complement (opensInter_le _ α 0) (F.chart _)
    hc (fun n => T.tile_inter α (e n)) (fun n => w (e n)) (fun n m => hw (e n) (e m))
  refine ⟨z, fun β => ?_, fun a b => hu a (fun n => b (e n))⟩
  obtain ⟨n, rfl⟩ := e.surjective β
  exact hz n

theorem ext_tiles {z z' : deRhamSec sY (F.V.inter α) 2}
    (he : ∀ β, deRhamSecRes sY (T.tile_inter α β) 2 z =
      deRhamSecRes sY (T.tile_inter α β) 2 z') : z = z' :=
  (T.glue α (fun β => deRhamSecRes sY (T.tile_inter α β) 2 z) (by
    intro β γ U h k; rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply])).unique
    (fun _ => rfl) (fun β => (he β).symm)

end Patching

variable [X.IsSeparated] [Y.IsSeparated] [CharZero K] [IsLocallyNoetherian Y]

theorem extend_pair (α : Fin 2 → Fin F.V.m) :
    ∃! z : deRhamSec sY (F.V.inter α) 2,
      ∀ β, deRhamSecRes sY (T.tile_inter α β) 2 z =
        T.correction (T.tile_le α β 0) (T.tile_le α β 1) := by
  refine T.glue α _ ?_
  intro β γ U h k
  rw [T.correction_res, T.correction_res]
  exact T.correction_independent _ _ _ _

def cochain : cechObj sY F.V.open_ 2 1 := fun α ↦ (T.extend_pair α).exists.choose

theorem cochain_res (α : Fin 2 → Fin F.V.m) (h : O ≤ F.V.inter α)
    (hi : O ≤ T.both (α 0) u) (hj : O ≤ T.both (α 1) v) :
    deRhamSecRes sY h 2 (T.cochain α) = T.correction hi hj := by
  let β : Fin 2 → Choice := ![u,v]
  have hl : O ≤ T.tile α β := by
    apply le_iInf
    intro n
    fin_cases n
    · exact hi
    · exact hj
  have he := congrArg (deRhamSecRes sY hl 2) ((T.extend_pair α).exists.choose_spec β)
  rw [deRhamSecRes_comp_apply, T.correction_res] at he
  exact he

variable [IsLocallyNoetherian X]

/-- A change of the two equations has no effect on the coherent class
of the pulled incidence row. -/
theorem boundary :
    pullRow hf F.V G.V T.label T.le 2 2 G.twoForms - F.twoForms =
      cechDiff sY F.V.open_ 2 1 T.cochain := by
  funext α
  apply T.ext_tiles α
  intro β
  let h := T.tile_inter α β
  let z := T.tile_le α β
  let H := inter_le F.V.open_ G.V.open_ T.label T.le α
  change deRhamSecRes sY h 2
      (deRhamMap (secPullback hf H) 2 (G.twoForms (T.label ∘ α)) - F.twoForms α) =
    deRhamSecRes sY h 2 (∑ i : Fin 3, (-1 : ℤ)^i.val • deRhamSecRes sY
      (opensInter_le_face F.V.open_ α i) 2 (T.cochain (α ∘ i.succAbove)))
  have old' (n : Fin 3) : T.tile α β ≤ f ⁻¹ᵁ G.domain (T.label (α n)) (β n).2 :=
    (z n).trans (inf_le_right.trans (T.old_le _ _))
  have new' (n : Fin 3) : T.tile α β ≤ F.domain (α n) (β n).1 := (z n).trans inf_le_left
  rw [map_sub, deRhamSecRes_secPullback hf le_rfl h (h.trans H) H, deRhamSecRes_id,
    LinearMap.id_apply, G.pull_two hf _ (h.trans H) (old' 0) (old' 1) (old' 2),
    F.resTwo α h (new' 0) (new' 1) (new' 2), map_sum, Fin.sum_univ_three]
  simp only [map_zsmul, deRhamSecRes_comp_apply]
  rw [T.cochain_res (α ∘ (0 : Fin 3).succAbove) _ (z 1) (z 2),
    T.cochain_res (α ∘ (1 : Fin 3).succAbove) _ (z 0) (z 2),
    T.cochain_res (α ∘ (2 : Fin 3).succAbove) _ (z 0) (z 1)]
  change _ = (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _
  rw [one_zsmul, neg_one_zsmul, one_zsmul]
  change _ = T.correction (z 1) (z 2) + -T.correction (z 0) (z 2) + T.correction (z 0) (z 1)
  unfold correction source
  simp only [Function.comp_apply]
  abel

end Transport

variable [X.IsSeparated] [Y.IsSeparated] [CharZero K] [IsLocallyNoetherian X]
  [IsLocallyNoetherian Y]

/-- Include any intervening refinement of the original incidence atlas. -/
theorem pull_refined_boundary (G : Atlas sX) (F : Atlas sY)
    {R : FinAffineCover X} (ρ : Refinement G.V R)
    (d : Fin F.V.m → Fin R.m) (hd : ∀ i, F.V.open_ i ≤ f ⁻¹ᵁ R.open_ (d i))
    (h : ∀ i, F.I.ideal ⟨F.V.open_ i, F.V.isAffine i⟩ =
      Ideal.span (Set.range (secPullback hf ((hd i).trans (f.preimage_mono (ρ.le_open (d i)))) ∘
        G.generators (ρ.index (d i))))) :
    ∃ y, pullRow hf F.V R d hd 2 2 (G.refinedTwo ρ) - F.refinedTwo (Refinement.id F.V) =
      cechDiff sY F.V.open_ 2 1 y := by
  let T : Transport hf G F :=
    ⟨ρ.index ∘ d, fun i => (hd i).trans (f.preimage_mono (ρ.le_open (d i))), h⟩
  refine ⟨T.cochain, ?_⟩
  have he : pullRow hf F.V R d hd 2 2 (G.refinedTwo ρ) =
      pullRow hf F.V G.V T.label T.le 2 2 G.twoForms := by
    funext α
    have e := deRhamSecRes_secPullback hf (ρ.inter_le (d ∘ α)) (le_refl (F.V.inter α))
      (inter_le F.V.open_ R.open_ d hd α)
      (inter_le F.V.open_ G.V.open_ T.label T.le α) 2 (G.twoForms (T.label ∘ α))
    rw [deRhamSecRes_id, LinearMap.id_apply] at e
    exact e.symm
  rw [he, refinedTwo, Refinement.cochainMap_id]
  exact T.boundary

end CycleQ2IncidenceSupported.Atlas
end

/-!
## Pulling back differential charts

On affine opens the ideal of the transformed closed immersion is
generated by the images of its old generators. A formally étale map
of the ambient rings also preserves the adapted cotangent basis.
-/

noncomputable section
namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2ClosedGraphSupport (complement)
open CycleQ2SurfaceAtlasClass (mem_complement_iff)

private theorem pushout_kernel {A B S C : CommRingCat.{0}} {a : A ⟶ B} {b : A ⟶ S}
    {c : B ⟶ C} {d : S ⟶ C} (sq : IsPushout a b c d) (hs : Function.Surjective a.hom) :
    RingHom.ker d.hom = (RingHom.ker a.hom).map b.hom := by
  let q := Ideal.Quotient.mk ((RingHom.ker a.hom).map b.hom)
  have hq : RingHom.ker a.hom ≤ RingHom.ker (q.comp b.hom) := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem b.hom hx)
  let l := a.hom.liftOfSurjective hs ⟨q.comp b.hom, hq⟩
  have w : a ≫ CommRingCat.ofHom l = b ≫ CommRingCat.ofHom q :=
    CommRingCat.hom_ext (a.hom.liftOfSurjective_comp hs _)
  let m := sq.desc _ _ w
  have hm : d ≫ m = CommRingCat.ofHom q := sq.inr_desc _ _ w
  apply le_antisymm
  · intro s hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (congrArg (fun k => CommRingCat.Hom.hom k s) hm).symm.trans
      ((congrArg m.hom hz).trans (map_zero _))
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change (b ≫ d).hom x = 0
    rw [← sq.w]
    exact (congrArg c.hom hx).trans (map_zero _)

variable {K : Type} [Field K] {X Y Z T : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {f : Y ⟶ X} {g : T ⟶ Y} {w : T ⟶ Z} {j : Z ⟶ X}
  [IsClosedImmersion j] [IsClosedImmersion g]
  {U : Y.Opens} {V : X.Opens}

/-- The affine ideal of a closed immersion commutes with arbitrary base change. -/
theorem ideal_pullback (sq : IsPullback w g j f)
    (hV : IsAffineOpen V) (hU : IsAffineOpen U) (h : U ≤ f ⁻¹ᵁ V) :
    g.ker.ideal ⟨U, hU⟩ = (j.ker.ideal ⟨V, hV⟩).map (f.appLE V U h).hom := by
  have hle : g ⁻¹ᵁ U ≤ w ⁻¹ᵁ (j ⁻¹ᵁ V) := by
    change g ⁻¹ᵁ U ≤ (w ≫ j) ⁻¹ᵁ V
    rw [sq.w]
    exact g.preimage_mono h
  have he : g ⁻¹ᵁ U = w ⁻¹ᵁ (j ⁻¹ᵁ V) ⊓ g ⁻¹ᵁ U := (inf_eq_right.mpr hle).symm
  have hp := (isIso_pushoutSection_iff sq h le_rfl he).mp
    (isIso_pushoutSection_of_isAffineOpen sq h le_rfl he hV hU (hV.preimage j))
  simp only [Scheme.Hom.appLE_eq_app] at hp
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  exact pushout_kernel hp (j.app_surjective V hV)

variable (hf : f ≫ sX = sY)

omit [IsClosedImmersion g] in
include hf in
private theorem pull_chart {I : X.IdealSheafData} (d : DifferentialChart sX I 0 V)
    (hU : IsAffineOpen U) (h : U ≤ f ⁻¹ᵁ V) (het : (f.appLE V U h).hom.FormallyEtale)
    (hi : g.ker.ideal ⟨U, hU⟩ = (I.ideal ⟨V, d.isAffine⟩).map (f.appLE V U h).hom) :
    Nonempty (DifferentialChart sY g.ker 0 U) := by
  let A := Sec sX V
  let B := Sec sY U
  let φ : A →ₐ[K] B := secPullback hf h
  let : Algebra A B := φ.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun k ↦ (φ.commutes k).symm)
  let : Algebra.FormallyEtale A B := het
  refine ⟨⟨hU, φ ∘ d.generators, ?_, ?_⟩⟩
  · rw [hi, d.ideal_eq]
    exact (Ideal.map_span φ.toRingHom (Set.range d.generators)).trans
      (congrArg Ideal.span (Set.range_comp φ d.generators).symm)
  · obtain ⟨r, b, hb⟩ := d.coordinates
    refine ⟨r, (b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B),
      fun k => ?_⟩
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, hb, KaehlerDifferential.map_D]
    rfl

open CycleQ2IncidenceCupGlobal (Subordinate)
open CycleQ2MarkedFilteredPullback (pullRow)

variable [X.IsSeparated] [Y.IsSeparated] [CharZero K] [IsLocallyNoetherian X]
  [IsLocallyNoetherian Y]

/-- The row of the pulled-back incidence class may be computed with the
new atlas chosen over the formally étale affine cover. -/
theorem pullback_of_formallyEtale (G : Atlas sX) (hj : j.ker = G.I) (sq : IsPullback w g j f)
    {R : FinAffineCover X} (ρ : Refinement G.V R)
    (B : FinAffineCover Y) (d : Fin B.m → Fin R.m) (hd : Subordinate f B R d)
    (het : ∀ i, (f.appLE (G.V.open_ (ρ.index (d i))) (B.open_ i)
      ((hd i).trans (f.preimage_mono (ρ.le_open (d i))))).hom.FormallyEtale) :
    ∃ (F : Atlas sY) (C : FinAffineCover Y) (μ : Refinement F.V C)
      (e : Fin C.m → Fin R.m) (he : Subordinate f C R e),
      g.ker = F.I ∧ ∃ y, pullRow hf C R e he 2 2 (G.refinedTwo ρ) - F.refinedTwo μ =
        cechDiff sY C.open_ 2 1 y := by
  let l := ρ.index ∘ d
  have h : ∀ i, B.open_ i ≤ f ⁻¹ᵁ G.V.open_ (l i) :=
    fun i => (hd i).trans (f.preimage_mono (ρ.le_open (d i)))
  have hi (i) : g.ker.ideal ⟨B.open_ i, B.isAffine i⟩ =
      (G.I.ideal ⟨G.V.open_ (l i), G.V.isAffine (l i)⟩).map (f.appLE _ _ (h i)).hom := by
    rw [← hj]
    exact ideal_pullback sq _ _ (h i)
  have charts : ∀ i, B.open_ i ≤ CycleQ2ClosedGraphSupport.complement g ∨
      Nonempty (DifferentialChart sY g.ker 0 (B.open_ i)) := by
    intro i
    rcases G.chart (l i) with hW | ⟨c⟩
    · left
      intro y hy
      rintro ⟨z, rfl⟩
      have hw := (G.complement _).mp (hW (h i hy))
      rw [← hj] at hw
      have hcomp := (mem_complement_iff j _).mpr hw
      exact hcomp ⟨w z, congrArg (fun k : T ⟶ X => k z) sq.w⟩
    · exact .inr (pull_chart hf (Classical.choice c) (B.isAffine i) (h i) (het i) (hi i))
  let F : Atlas sY :=
    ⟨g.ker, CycleQ2ClosedGraphSupport.complement g, B, charts, mem_complement_iff g⟩
  refine ⟨F, B, Refinement.id B, d, hd, rfl,
    pull_refined_boundary hf G F ρ d hd (fun i => ?_)⟩
  change g.ker.ideal ⟨B.open_ i, B.isAffine i⟩ = _
  rw [hi i, atlas_ideal sX G.I G.V G.W G.chart G.complement]
  let φ := secPullback hf (h i)
  exact (Ideal.map_span φ.toRingHom (Set.range (G.generators (l i)))).trans
    (congrArg Ideal.span (Set.range_comp φ (G.generators (l i))).symm)

end CycleQ2IncidenceSupported.Atlas
end

/-!
## The incidence atlas over the split generic point

Restrict the ambient cover to one affine neighbourhood of the time
point. The new affine rings are obtained by base change along a
localization followed by a separable extension.
-/

noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported
open scoped TensorProduct

section Pullback

private theorem formallyEtale_of_etale {A B : Type} [CommRing A] [CommRing B]
    {f : A →+* B} (h : f.Etale) : f.FormallyEtale := by
  let := f.toAlgebra
  let : Algebra.Etale A B := h
  exact Algebra.Etale.formallyEtale

private theorem formallyEtale_pushout {A B S C : CommRingCat.{0}} {a : A ⟶ B} {b : A ⟶ S}
    {c : B ⟶ C} {d : S ⟶ C} (sq : IsPushout a b c d) (h : b.hom.FormallyEtale) :
    c.hom.FormallyEtale := by
  let := a.hom.toAlgebra
  let := b.hom.toAlgebra
  let := c.hom.toAlgebra
  let := d.hom.toAlgebra
  let := (c.hom.comp a.hom).toAlgebra
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A S C := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  let : Algebra.IsPushout A B S C := CommRingCat.isPushout_iff_isPushout.mp sq
  let : Algebra.FormallyEtale A S := h
  exact Algebra.FormallyEtale.of_equiv (Algebra.IsPushout.equiv A B S C)

variable {Z Y X C : Scheme.{0}} {q : Y ⟶ Z} {f : Y ⟶ X} {e : Z ⟶ C} {p : X ⟶ C}
  {W : C.Opens} (sq : IsPullback q f e p)
  (hW : IsAffineOpen W) (he : ⊤ ≤ e ⁻¹ᵁ W)
  (het : (e.appLE W ⊤ he).hom.FormallyEtale)

include sq hW het in
private theorem pullback_app {U : X.Opens} (hU : IsAffineOpen U) (h : U ≤ p ⁻¹ᵁ W)
    [IsAffine Z] : (f.app U).hom.FormallyEtale := by
  have hu : f ⁻¹ᵁ U = f ⁻¹ᵁ U ⊓ q ⁻¹ᵁ ⊤ := by simp
  have hp := (isIso_pushoutSection_iff sq.flip he h hu).mp
    (isIso_pushoutSection_of_isAffineOpen sq.flip he h hu hW (isAffineOpen_top _) hU)
  rw [Scheme.Hom.appLE_eq_app] at hp
  exact formallyEtale_pushout hp het

private theorem restrict_app {V U : X.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (h : U ≤ V) (happ : (f.app U).hom.FormallyEtale) :
    (f.appLE V (f ⁻¹ᵁ U) (f.preimage_mono h)).hom.FormallyEtale := by
  have hr := formallyEtale_of_etale (Scheme.Hom.etale_appLE (𝟙 X) hV hU h)
  have eq := Scheme.Hom.appLE_comp_appLE f (𝟙 X) V U (f ⁻¹ᵁ U) h le_rfl
  simp only [Scheme.Hom.appLE_eq_app, Category.comp_id] at eq
  rw [← eq, CommRingCat.hom_comp]
  exact hr.comp happ

private theorem affine_inf {V : X.Opens} (hV : IsAffineOpen V) (p : X ⟶ C)
    [C.IsSeparated] (hW : IsAffineOpen W) : IsAffineOpen (V ⊓ p ⁻¹ᵁ W) := by
  let : IsAffine V.toScheme := hV
  let : IsAffineHom (V.ι ≫ p) := IsAffineHom.of_comp _ (terminal.from C)
  have h := (hW.preimage (V.ι ≫ p)).image_of_isOpenImmersion V.ι
  rwa [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι] at h

include sq hW het in
private theorem pullback_cover [IsAffine Z] [C.IsSeparated] (R A : FinAffineCover X)
    (ρ : Refinement A R) :
    ∃ (B : FinAffineCover Y) (d : Fin B.m → Fin R.m) (hd : Subordinate f B R d),
      ∀ i, (f.appLE (A.open_ (ρ.index (d i))) (B.open_ i)
        ((hd i).trans (f.preimage_mono (ρ.le_open (d i))))).hom.FormallyEtale := by
  let U (i) := R.open_ i ⊓ p ⁻¹ᵁ W
  have hU (i) : IsAffineOpen (U i) := affine_inf (R.isAffine i) p hW
  let : IsAffineHom e := IsAffineHom.of_comp _ (terminal.from C)
  let : IsAffineHom f := MorphismProperty.of_isPullback sq inferInstance
  have cover : ⨆ i, f ⁻¹ᵁ U i = ⊤ := by
    unfold U
    rw [← Scheme.Hom.preimage_iSup, ← iSup_inf_eq, R.covers, top_inf_eq,
      ← Scheme.Hom.comp_preimage, ← sq.w, Scheme.Hom.comp_preimage, top_unique he,
      Scheme.Hom.preimage_top]
  let B : FinAffineCover Y := ⟨R.m, fun i => f ⁻¹ᵁ U i, fun i => (hU i).preimage f, cover⟩
  refine ⟨B, id, fun i => f.preimage_mono (show U i ≤ R.open_ i from inf_le_left), fun i => ?_⟩
  exact restrict_app (A.isAffine _) (hU i) (inf_le_left.trans (ρ.le_open i))
    (pullback_app sq hW he het (hU i) inf_le_right)

end Pullback

open CycleQ2CurveGenericSections (GenericField generic_mem)
open CycleQ2IncidenceBoundaryGenericFiber (fromGeneric)
open CycleQ2AffineResidueEvaluation (specBase)

section GenericTime
variable {k : Type} [Field k] {C : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of k)) (E : Type) [Field E] [Algebra (GenericField c) E]
  [Algebra.IsSeparable (GenericField c) E]
local notation "L" => GenericField c

private theorem formallyEtale_of_iso {A B : CommRingCat.{0}} (u : A ⟶ B) [IsIso u] :
    u.hom.FormallyEtale :=
  formallyEtale_of_etale (.of_bijective (ConcreteCategory.bijective_of_isIso u))

private theorem specApp {A B : Type} [Field A] [Field B] [Algebra A B]
    [Algebra.IsSeparable A B] (h : ⊤ ≤ specBase A B ⁻¹ᵁ ⊤) :
    ((specBase A B).appLE ⊤ ⊤ h).hom.FormallyEtale := by
  have eq : (specBase A B).appLE ⊤ ⊤ h =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ CommRingCat.ofHom (algebraMap A B) ≫
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    exact (specBase A B).appLE_eq_app
  have alg : (algebraMap A B).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_isSeparable A B)
  rw [eq, CommRingCat.hom_comp, CommRingCat.hom_comp]
  exact (formallyEtale_of_iso _).comp (alg.comp (formallyEtale_of_iso _))

private theorem genericApp {W : C.Opens} (hW : IsAffineOpen W) [Nonempty W]
    (h : ⊤ ≤ fromGeneric c ⁻¹ᵁ W) :
    ((fromGeneric c).appLE W ⊤ h).hom.FormallyEtale := by
  have eq : (fromGeneric c).appLE W ⊤ h =
      C.germToFunctionField W ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).inv := by
    have hw := generic_mem W
    change (C.fromSpecStalk (genericPoint C)).appLE W ⊤ h = _
    erw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hw, Category.assoc, Category.assoc,
      ← Functor.map_comp]
  let : IsFractionRing Γ(C,W) C.functionField :=
    functionField_isFractionRing_of_isAffineOpen C W hW
  have alg : (C.germToFunctionField W).hom.FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isLocalization (Rₘ := C.functionField) (nonZeroDivisors Γ(C,W)))
  rw [eq]
  exact alg.comp (formallyEtale_of_iso (Scheme.ΓSpecIso (CommRingCat.of L)).inv)

private theorem genericTime {W : C.Opens} (hW : IsAffineOpen W) [Nonempty W] :
    ∃ h : ⊤ ≤ (specBase L E ≫ fromGeneric c) ⁻¹ᵁ W,
      ((specBase L E ≫ fromGeneric c).appLE W ⊤ h).hom.FormallyEtale := by
  have hu : ⊤ ≤ fromGeneric c ⁻¹ᵁ W := generic_le c (𝟙 C) (fromGeneric c) (Category.comp_id _) W
  have he := le_preimage_top (specBase L E) ⊤
  refine ⟨he.trans ((specBase L E).preimage_mono hu), ?_⟩
  rw [← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ hu he, CommRingCat.hom_comp]
  exact (genericApp c hW hu).comp (specApp he)

end GenericTime

open CycleQ2IncidenceAtlasClass (testEmbedding testOpen_isSeparated)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)
open CycleQ2GeometricHodgeThreefold (threefold toBase)

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated
local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  [IsIntegral C]

local notation "Q" => productBase (j ≫ c) ambientToField
local notation "G" => incidenceAtlas V t r c hc j a ha hs
local notation "L" => GenericField c
local notation "d" => pullback.fst (j ≫ c) ambientToField

local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let := CycleQ2IncidenceAtlasClass.productBase_smooth c j
  let : Smooth (Q) := SmoothOfRelativeDimension.smooth 4 (Q)
  exact LocallyOfFiniteType.isLocallyNoetherian (Q)

variable (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)
  (E : Type) [Field E] [Algebra genericField E] [Algebra (GenericField c) E]
  [IsScalarTower genericField (GenericField c) E] [Algebra.IsSeparable (GenericField c) E]

local notation "φ" => extendedCoeff E
local notation "s" => toBase (φ)
local notation "sX" => (s) ≫ specBase genericField E
local notation "P" => monicProduct E
local notation "fₑ" => fromSplit c j v hv E (P)
local notation "hf" => fromSplit_base c j v hv E (P)

local instance : SmoothOfRelativeDimension 3 (toBase (extendedCoeff E)) := extended_smooth E
local instance : IsLocallyNoetherian (threefold (extendedCoeff E)) := by
  let : Smooth (s) := SmoothOfRelativeDimension.smooth 3 (s)
  exact LocallyOfFiniteType.isLocallyNoetherian (s)

/-- Over a separable splitting field, the pullback of the actual incidence atlas
agrees with the atlas of the base-changed immersion in coherent cohomology. -/
theorem atlasPullback : AtlasPullback V t r c hc j a ha hs v hv E := by
  intro Y' g _ w sq R ρ
  let : C.IsSeparated := testOpen_isSeparated c (𝟙 C)
  have hj : IsPullback (d) (𝟙 _) j ((d) ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  have cart := (marked_ambient_square c j v hv E).paste_vert hj
  rw [Category.comp_id, Category.assoc, hv] at cart
  obtain ⟨W, hW, hm, _⟩ := exists_isAffineOpen_mem_and_subset
    (show _root_.genericPoint C ∈ (⊤ : C.Opens) from trivial)
  let : Nonempty W := ⟨⟨_, hm⟩⟩
  obtain ⟨he, het⟩ := genericTime c E hW
  obtain ⟨B, l, hl, hl'⟩ := pullback_cover cart hW he het R (G).V ρ
  exact Atlas.pullback_of_formallyEtale (hf) (G)
    (testEmbedding_ker V t r c hc j a ha hs) sq ρ B l hl hl'

end CycleQ2IncidenceCupGlobal
end
