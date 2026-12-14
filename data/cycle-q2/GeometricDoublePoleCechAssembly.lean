import Proposal.GeometricDoublePoleCech

/-! # Assembly of vertex and edge sections into a degree-three de Rham class -/

noncomputable section
namespace CycleQ2DoublePoleCech

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

universe u
variable {K : Type u} [CommRing K] {T : Scheme.{u}}
  (s : T ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover T)

/-- Compatible vertex three-forms and oriented edge two-forms. The equations are
stated directly on arbitrary smaller opens so they apply to each Čech face. -/
structure ResidueSections where
  vertex (i : Fin V.m) (W : T.Opens) (hi : W ≤ V.open_ i) : deRhamSec s W 3
  edge (i j : Fin V.m) (W : T.Opens) (hi : W ≤ V.open_ i) (hj : W ≤ V.open_ j) :
    deRhamSec s W 2
  vertex_res (i) {W U : T.Opens} (hi : W ≤ V.open_ i) (h : U ≤ W) :
    deRhamSecRes s h 3 (vertex i W hi) = vertex i U (h.trans hi)
  edge_res (i j) {W U : T.Opens} (hi : W ≤ V.open_ i) (hj : W ≤ V.open_ j) (h : U ≤ W) :
    deRhamSecRes s h 2 (edge i j W hi hj) = edge i j U (h.trans hi) (h.trans hj)
  vertex_closed (i W hi) : deRhamDiff K (Sec s W) 3 (vertex i W hi) = 0
  edge_diff (i j W hi hj) : deRhamDiff K (Sec s W) 2 (edge i j W hi hj) =
    vertex j W hj - vertex i W hi
  triangle (i j k W hi hj hk) : edge j k W hj hk - edge i k W hi hk + edge i j W hi hj = 0

namespace ResidueSections

variable {s V} (R : ResidueSections s V)

def vertices : cechObj s V.open_ 3 0 :=
  fun α => R.vertex (α 0) (V.inter α) (opensInter_le _ α 0)

def edges : cechObj s V.open_ 2 1 :=
  fun α => R.edge (α 0) (α 1) (V.inter α) (opensInter_le _ α 0) (opensInter_le _ α 1)

theorem d_vertices : cechDeRhamDH s V 3 0 R.vertices = 0 := by
  funext α
  exact R.vertex_closed _ _ _

theorem d_edges : cechDeRhamDH s V 2 1 R.edges = cechDiff s V.open_ 3 0 R.vertices := by
  funext α
  change deRhamDiff _ _ _ (R.edge _ _ _ _ _) = ∑ k : Fin 2, (-1 : ℤ)^k.val •
    deRhamSecRes s (opensInter_le_face V.open_ α k) 3 (R.vertices (α ∘ k.succAbove))
  rw [R.edge_diff, Fin.sum_univ_two]
  simp only [vertices, R.vertex_res]
  change _ = (1 : ℤ) • R.vertex (α 1) _ _ + (-1 : ℤ) • R.vertex (α 0) _ _
  simp [sub_eq_add_neg]

theorem δ_edges : cechDiff s V.open_ 2 1 R.edges = 0 := by
  funext α
  change (∑ k : Fin 3, (-1 : ℤ)^k.val • deRhamSecRes s
    (opensInter_le_face V.open_ α k) 2 (R.edges (α ∘ k.succAbove))) = 0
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

def cohomologyClass [T.IsSeparated] (hT : Nonempty (FinAffineCover T)) : H_dR s hT 3 :=
  globalClass s V hT R.vertices R.edges R.d_vertices R.d_edges R.δ_edges

variable {X : Scheme.{u}} {sx : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ T}
  (hf : f ≫ s = sx) (i : Fin V.m) (hi : (⊤ : X.Opens) ≤ f ⁻¹ᵁ V.open_ i)

/-- The three-form on the source obtained by pulling back the vertex
on a single chart through which the morphism factors. -/
def pullbackVertex : deRhamSec sx ⊤ 3 :=
  deRhamMap (secPullback hf hi) 3 (R.vertex i (V.open_ i) le_rfl)

theorem pullbackVertex_closed :
    deRhamDiff K (Sec sx ⊤) 3 (R.pullbackVertex hf i hi) = 0 := by
  rw [pullbackVertex, ← deRhamMap_diff, R.vertex_closed, map_zero]

/-- Restriction of the assembled class to a morphism into a single chart.
Its representative on the source is the pullback of that chart's vertex. -/
theorem pullback_cohomologyClass [X.IsSeparated] [T.IsSeparated] (U : FinAffineCover X)
    (hX : Nonempty (FinAffineCover X)) (hT : Nonempty (FinAffineCover T)) :
    H_dR_pullback hf hX hT 3 (R.cohomologyClass hT) =
      H_dR_equiv sx hX U 3 ((cechDeRhamAug sx U).mapH 3
        ((deRhamComplex K (Sec sx ⊤)).mkH 3 (R.pullbackVertex hf i hi)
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
  change deRhamMap (secPullback hf hα) 3 (R.vertex i _ hY) =
    deRhamMap (secRes sx hX') 3 (deRhamMap (secPullback hf hi) 3 (R.vertex i _ _))
  rw [← R.vertex_res i (le_refl (V.open_ i)) hY]
  change deRhamMap (secPullback hf hα) 3 (deRhamMap (secRes s hY) 3 _) = _
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, hcomp, deRhamMap_comp]
  rfl

end ResidueSections
end CycleQ2DoublePoleCech

#print axioms CycleQ2DoublePoleCech.ResidueSections.cohomologyClass

#print axioms CycleQ2DoublePoleCech.ResidueSections.pullback_cohomologyClass
