import Proposal.IncidenceMarkedDegree

/-!
# Change of equations for the incidence class under pullback

The two affine atlases may use different generators of the same ideal.
On each punctured chart a transition compares their logarithmic symbols.
The difference of edges, corrected at both ends by those transitions,
extends uniquely to the whole intersection. Its boundary on triples is
the difference of the two ambient rows.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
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

#print axioms CycleQ2IncidenceSupported.Atlas.Transport.boundary
#print axioms CycleQ2IncidenceSupported.Atlas.pull_refined_boundary
