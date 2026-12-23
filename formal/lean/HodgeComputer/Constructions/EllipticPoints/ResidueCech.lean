import HodgeComputer.Constructions.CechDeRham.Complex
import Mathlib.Tactic.NormNum

/-! # Double-pole classes on the finite affine Čech cover

Adapted from the cycle-q2 contribution, GeometricDoublePoleCech.lean
and GeometricDoublePoleCechAssembly.lean. The total degree here is four,
so the vertical sign in the vertex column is positive.
-/
noncomputable section
namespace EllipticPoints.Cech

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

universe u
variable {K : Type u} [CommRing K] {T : Scheme.{u}}
  (s : T ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover T)

private abbrev B := cechDeRhamBicomplex s V

/-- A residue cocycle for a double pole has a vertex four-form and an edge three-form. -/
def cochain (r : cechObj s V.open_ 4 0) (q : cechObj s V.open_ 3 1) :
    (cechDeRhamBicomplex s V).totObj 4 :=
  (B s V).totSingle (rfl : 4 + 0 = 4) r + (B s V).totSingle (rfl : 3 + 1 = 4) q

theorem closed (r : cechObj s V.open_ 4 0) (q : cechObj s V.open_ 3 1)
    (hdr : cechDeRhamDH s V 4 0 r = 0)
    (hrq : cechDeRhamDH s V 3 1 q = -cechDiff s V.open_ 4 0 r)
    (hface : cechDiff s V.open_ 3 1 q = 0) :
    (cechDeRhamComplex s V).d 4 (cochain s V r q) = 0 := by
  change (B s V).totD 4 (cochain s V r q) = 0
  funext p k h
  have hh : p + k = 5 := h.down
  have cases : (p = 0 ∧ k = 5) ∨ (p = 1 ∧ k = 4) ∨ (p = 2 ∧ k = 3) ∨
      (p = 3 ∧ k = 2) ∨ (p = 4 ∧ k = 1) ∨ (p = 5 ∧ k = 0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [KBicomplex.totD_zero_succ]
    change cechDiff s V.open_ 0 4 (0+0) = 0
    simp
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 0 4 (0+0) + (-1 : ℤ)^1 • cechDiff s V.open_ 1 3 (0+0) = 0
    simp
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 1 3 (0+0) + (-1 : ℤ)^2 • cechDiff s V.open_ 2 2 (0+0) = 0
    simp
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 2 2 (0+0) + (-1 : ℤ)^3 • cechDiff s V.open_ 3 1 (0+q) = 0
    simp [hface]
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 3 1 (0+q) + (-1 : ℤ)^4 • cechDiff s V.open_ 4 0 (r+0) = 0
    norm_num [hrq]
  · rw [KBicomplex.totD_succ_zero]
    change cechDeRhamDH s V 4 0 (r+0) = 0
    simpa using hdr

def globalClass [T.IsSeparated] (hT : Nonempty (FinAffineCover T))
    (r : cechObj s V.open_ 4 0) (q : cechObj s V.open_ 3 1)
    (hdr : cechDeRhamDH s V 4 0 r = 0)
    (hrq : cechDeRhamDH s V 3 1 q = -cechDiff s V.open_ 4 0 r)
    (hface : cechDiff s V.open_ 3 1 q = 0) : H_dR s hT 4 :=
  H_dR_equiv s hT V 4 ((cechDeRhamComplex s V).mkH 4 (cochain s V r q)
    (closed s V r q hdr hrq hface))

section Pullback
variable {X : Scheme.{u}} {sx : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ T}
  (hf : f ≫ s = sx) (U : FinAffineCover X) (i : Fin V.m)
  (hi : ∀ j, U.open_ j ≤ f ⁻¹ᵁ V.open_ i)

include hi in
theorem vertex_le (α : Fin 1 → Fin U.m) :
    U.inter α ≤ f ⁻¹ᵁ V.inter (fun _ : Fin 1 => i) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage]
  simp only [FinAffineCover.inter, mem_opensInter] at hx ⊢
  exact fun _ => hi (α 0) (hx 0)

/-- If all source opens map to one chart, a normalized edge vanishes under
pullback. The restriction is represented by that chart's vertex alone. -/
theorem pullback_cochain (r : cechObj s V.open_ 4 0) (q : cechObj s V.open_ 3 1)
    (hdiag : q (fun _ => i) = 0) (a : deRhamSec sx ⊤ 4)
    (ha : ∀ α : Fin 1 → Fin U.m,
      deRhamMap (secPullback hf (vertex_le V U i hi α)) 4 (r (fun _ => i)) =
        deRhamMap (secRes sx (show U.inter α ≤ ⊤ from le_top)) 4 a) :
    (pullbackChainMap hf U V (fun _ => i) hi).f 4 (cochain s V r q) =
      (cechDeRhamAug sx U).f 4 a := by
  funext p k h α
  have hh : p + k = 4 := h.down
  have cases : (p = 0 ∧ k = 4) ∨ (p = 1 ∧ k = 3) ∨ (p = 2 ∧ k = 2) ∨
      (p = 3 ∧ k = 1) ∨ (p = 4 ∧ k = 0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change deRhamMap _ 0 (0 + 0) = 0
    simp
  · change deRhamMap _ 1 (0 + 0) = 0
    simp
  · change deRhamMap _ 2 (0 + 0) = 0
    simp
  · change deRhamMap _ 3 (0 + q (fun _ => i)) = 0
    simp [hdiag]
  · change deRhamMap _ 4 (r (fun _ => i) + 0) = _
    rw [add_zero]
    exact ha α

/-- The same chart evaluation in the cover-independent cohomology used by
the supported-kernel proof. -/
theorem pullback_globalClass [X.IsSeparated] [T.IsSeparated]
    (hX : Nonempty (FinAffineCover X)) (hT : Nonempty (FinAffineCover T))
    (r : cechObj s V.open_ 4 0) (q : cechObj s V.open_ 3 1)
    (hdr : cechDeRhamDH s V 4 0 r = 0)
    (hrq : cechDeRhamDH s V 3 1 q = -cechDiff s V.open_ 4 0 r)
    (hface : cechDiff s V.open_ 3 1 q = 0)
    (hdiag : q (fun _ => i) = 0) (a : deRhamSec sx ⊤ 4)
    (hda : deRhamDiff K (Sec sx ⊤) 4 a = 0)
    (ha : ∀ α : Fin 1 → Fin U.m,
      deRhamMap (secPullback hf (vertex_le V U i hi α)) 4 (r (fun _ => i)) =
        deRhamMap (secRes sx (show U.inter α ≤ ⊤ from le_top)) 4 a) :
    H_dR_pullback hf hX hT 4 (globalClass s V hT r q hdr hrq hface) =
      H_dR_equiv sx hX U 4 ((cechDeRhamAug sx U).mapH 4
        ((deRhamComplex K (Sec sx ⊤)).mkH 4 a hda)) := by
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hT U V (fun _ => i) hi]
  simp only [globalClass, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  congr 1
  have eqClass {x y : (cechDeRhamComplex sx U).obj 4}
      (hx : (cechDeRhamComplex sx U).d 4 x = 0) (hy : (cechDeRhamComplex sx U).d 4 y = 0)
      (h : x = y) : (cechDeRhamComplex sx U).mkH 4 x hx = (cechDeRhamComplex sx U).mkH 4 y hy := by
    subst y
    rfl
  exact eqClass _ _ (pullback_cochain s V hf U i hi r q hdiag a ha)

end Pullback

/-- Compatible vertex four-forms and oriented edge three-forms. The equations are
stated directly on arbitrary smaller opens so they apply to each Čech face. -/
structure ResidueSections where
  vertex (i : Fin V.m) (W : T.Opens) (hi : W ≤ V.open_ i) : deRhamSec s W 4
  edge (i j : Fin V.m) (W : T.Opens) (hi : W ≤ V.open_ i) (hj : W ≤ V.open_ j) :
    deRhamSec s W 3
  vertex_res (i) {W U : T.Opens} (hi : W ≤ V.open_ i) (h : U ≤ W) :
    deRhamSecRes s h 4 (vertex i W hi) = vertex i U (h.trans hi)
  edge_res (i j) {W U : T.Opens} (hi : W ≤ V.open_ i) (hj : W ≤ V.open_ j) (h : U ≤ W) :
    deRhamSecRes s h 3 (edge i j W hi hj) = edge i j U (h.trans hi) (h.trans hj)
  vertex_closed (i W hi) : deRhamDiff K (Sec s W) 4 (vertex i W hi) = 0
  edge_diff (i j W hi hj) : deRhamDiff K (Sec s W) 3 (edge i j W hi hj) =
    vertex i W hi - vertex j W hj
  triangle (i j k W hi hj hk) : edge j k W hj hk - edge i k W hi hk + edge i j W hi hj = 0

namespace ResidueSections

variable {s V} (R : ResidueSections s V)

def vertices : cechObj s V.open_ 4 0 :=
  fun α => R.vertex (α 0) (V.inter α) (opensInter_le _ α 0)

def edges : cechObj s V.open_ 3 1 :=
  fun α => R.edge (α 0) (α 1) (V.inter α) (opensInter_le _ α 0) (opensInter_le _ α 1)

theorem d_vertices : cechDeRhamDH s V 4 0 R.vertices = 0 := by
  funext α
  exact R.vertex_closed _ _ _

theorem d_edges : cechDeRhamDH s V 3 1 R.edges = -cechDiff s V.open_ 4 0 R.vertices := by
  funext α
  change deRhamDiff _ _ _ (R.edge _ _ _ _ _) = -(∑ k : Fin 2, (-1 : ℤ)^k.val •
    deRhamSecRes s (opensInter_le_face V.open_ α k) 4 (R.vertices (α ∘ k.succAbove)))
  rw [R.edge_diff, Fin.sum_univ_two]
  simp only [vertices, R.vertex_res]
  change _ = -((1 : ℤ) • R.vertex (α 1) _ _ + (-1 : ℤ) • R.vertex (α 0) _ _)
  simp [sub_eq_add_neg]

theorem δ_edges : cechDiff s V.open_ 3 1 R.edges = 0 := by
  funext α
  change (∑ k : Fin 3, (-1 : ℤ)^k.val • deRhamSecRes s
    (opensInter_le_face V.open_ α k) 3 (R.edges (α ∘ k.succAbove))) = 0
  rw [Fin.sum_univ_three]
  simp only [edges, R.edge_res]
  change (1 : ℤ) • R.edge (α 1) (α 2) _ _ _ + (-1 : ℤ) • R.edge (α 0) (α 2) _ _ _ +
    (1 : ℤ) • R.edge (α 0) (α 1) _ _ _ = 0
  simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using
    R.triangle (α 0) (α 1) (α 2) (V.inter α) (opensInter_le _ α 0)
      (opensInter_le _ α 1) (opensInter_le _ α 2)

theorem diagonal (i : Fin V.m) (W : T.Opens) (hi : W ≤ V.open_ i) :
    R.edge i i W hi hi = 0 := by
  simpa using R.triangle i i i W hi hi hi

def cohomologyClass [T.IsSeparated] (hT : Nonempty (FinAffineCover T)) : H_dR s hT 4 :=
  globalClass s V hT R.vertices R.edges R.d_vertices R.d_edges R.δ_edges

variable {X : Scheme.{u}} {sx : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ T}
  (hf : f ≫ s = sx) (i : Fin V.m) (hi : (⊤ : X.Opens) ≤ f ⁻¹ᵁ V.open_ i)

/-- The four-form on the source obtained by pulling back the vertex
on a single chart through which the morphism factors. -/
def pullbackVertex : deRhamSec sx ⊤ 4 :=
  deRhamMap (secPullback hf hi) 4 (R.vertex i (V.open_ i) le_rfl)

theorem pullbackVertex_closed :
    deRhamDiff K (Sec sx ⊤) 4 (R.pullbackVertex hf i hi) = 0 := by
  rw [pullbackVertex, ← deRhamMap_diff, R.vertex_closed, map_zero]

/-- Restriction of the assembled class to a morphism into a single chart.
Its representative on the source is the pullback of that chart's vertex. -/
theorem pullback_cohomologyClass [X.IsSeparated] [T.IsSeparated] (U : FinAffineCover X)
    (hX : Nonempty (FinAffineCover X)) (hT : Nonempty (FinAffineCover T)) :
    H_dR_pullback hf hX hT 4 (R.cohomologyClass hT) =
      H_dR_equiv sx hX U 4 ((cechDeRhamAug sx U).mapH 4
        ((deRhamComplex K (Sec sx ⊤)).mkH 4 (R.pullbackVertex hf i hi)
          (R.pullbackVertex_closed hf i hi))) := by
  let hc (j : Fin U.m) : U.open_ j ≤ f ⁻¹ᵁ V.open_ i := le_top.trans hi
  refine pullback_globalClass s V hf U i hc hX hT R.vertices R.edges R.d_vertices R.d_edges
    R.δ_edges (R.diagonal _ _ _) _ _ ?_
  intro α
  let hY := opensInter_le V.open_ (fun _ : Fin 1 => i) 0
  let hX' : U.inter α ≤ (⊤ : X.Opens) := le_top
  let hα := vertex_le V U i hc α
  have hcomp : (secPullback hf hα).comp (secRes s hY) =
      (secRes sx hX').comp (secPullback hf hi) := by
    ext a
    change (T.presheaf.map _ ≫ f.appLE _ _ _).hom a =
      (f.appLE _ _ _ ≫ X.presheaf.map _).hom a
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  change deRhamMap (secPullback hf hα) 4 (R.vertex i _ hY) =
    deRhamMap (secRes sx hX') 4 (deRhamMap (secPullback hf hi) 4 (R.vertex i _ _))
  rw [← R.vertex_res i (le_refl (V.open_ i)) hY]
  change deRhamMap (secPullback hf hα) 4 (deRhamMap (secRes s hY) 4 _) = _
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, hcomp, deRhamMap_comp]
  rfl

end ResidueSections
end EllipticPoints.Cech
