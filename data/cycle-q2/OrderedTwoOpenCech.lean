import Proposal.GeometricCechSectionComparison
import Proposal.TwoChartCokernelBaseChange
import Mathlib.Tactic

/-!
# The original ordered two-open row and its signed cokernel

This construction uses the published SectionData row on every ordered
tuple, including repeated vertices. Evaluation at the ordered edge (1,0)
has boundary r₀(a) - r₁(b), matching TwoChartCokernelBaseChange.
No affine acyclicity, sheaf-cohomology comparison, or geometric base-change
statement is assumed by this row calculation.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2OrderedTwoOpenCech

open AlgebraicGeometry HodgeComputer.CechDeRham

universe u v
variable {R : Type u} [CommRing R] {X : Scheme.{v}}
    (F : SectionData R X) (U : Fin 2 → X.Opens) (p : ℕ)

def row : KComplex R :=
  KComplex.ofNat (F.cochains U p) (F.faceDiff U p)
    (F.faceDiff_comp_faceDiff U p)

private theorem le_pair {W : X.Opens} {i j : Fin 2}
    (hi : W ≤ U i) (hj : W ≤ U j) : W ≤ opensInter U ![i,j] := by
  apply le_iInf
  intro k
  fin_cases k
  · exact hi
  · exact hj

def edge (c : F.cochains U p 1) (i j : Fin 2) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) : F.obj W p :=
  F.res (le_pair U hi hj) p (c ![i,j])

theorem edge_res (c : F.cochains U p 1) (i j : Fin 2)
    {W V : X.Opens} (h : W ≤ V) (hi : V ≤ U i) (hj : V ≤ U j) :
    F.res h p (edge F U p c i j V hi hj) =
      edge F U p c i j W (h.trans hi) (h.trans hj) :=
  F.comp h (le_pair U hi hj) p _

private theorem res_same {W : X.Opens} (h : W ≤ W) (x : F.obj W p) :
    F.res h p x = x := F.identity W p x

theorem edge_on_tuple (c : F.cochains U p 1) (α : Fin 2 → Fin 2) :
    edge F U p c (α 0) (α 1) (opensInter U α)
      (opensInter_le U α 0) (opensInter_le U α 1) = c α := by
  have hα : ![α 0,α 1] = α := by funext j; fin_cases j <;> rfl
  unfold edge
  rw [F.res_congr U c hα _ (le_refl (opensInter U α))]
  exact F.identity _ _ _

/-- The genuine three-term ordered cocycle equation after restricting all
three faces to any common open. -/
theorem edge_cocycle (c : F.cochains U p 1) (hc : F.faceDiff U p 1 c = 0)
    (i j k : Fin 2) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    edge F U p c j k W hj hk - edge F U p c i k W hi hk +
      edge F U p c i j W hi hj = 0 := by
  let α : Fin 3 → Fin 2 := ![i,j,k]
  have hW : W ≤ opensInter U α := by
    apply le_iInf
    intro a
    fin_cases a
    · exact hi
    · exact hj
    · exact hk
  have he := congrArg (fun z : F.cochains U p 2 => F.res hW p (z α)) hc
  change F.res hW p
    (∑ a : Fin 3, (-1 : ℤ)^a.val •
      F.res (opensInter_le_face U α a) p (c (α ∘ a.succAbove))) = F.res hW p 0 at he
  simp only [map_sum, map_zsmul, F.comp, map_zero] at he
  rw [Fin.sum_univ_three] at he
  have face (a : Fin 3) (b d : Fin 2) (hab : α ∘ a.succAbove = ![b,d])
      (hb : W ≤ U b) (hd : W ≤ U d) :
      F.res (hW.trans (opensInter_le_face U α a)) p (c (α ∘ a.succAbove)) =
        edge F U p c b d W hb hd :=
    F.res_congr U c hab _ _
  rw [face 0 j k (by funext a; fin_cases a <;> rfl) hj hk,
    face 1 i k (by funext a; fin_cases a <;> rfl) hi hk,
    face 2 i j (by funext a; fin_cases a <;> rfl) hi hj] at he
  simpa only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    neg_one_sq, one_zsmul, neg_one_zsmul, sub_eq_add_neg] using he

theorem edge_diagonal (c : F.cochains U p 1) (hc : F.faceDiff U p 1 c = 0)
    (i : Fin 2) (W : X.Opens) (hi : W ≤ U i) :
    edge F U p c i i W hi hi = 0 := by
  have h := edge_cocycle F U p c hc i i i W hi hi hi
  simpa only [sub_self, zero_add] using h

theorem edge_reverse (c : F.cochains U p 1) (hc : F.faceDiff U p 1 c = 0)
    (i j : Fin 2) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) :
    edge F U p c i j W hi hj = -edge F U p c j i W hj hi := by
  have h := edge_cocycle F U p c hc i j i W hi hj hi
  rw [edge_diagonal F U p c hc, sub_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Orientation (1,0) gives the sign of the existing two-chart cokernel. -/
def evaluate : F.cochains U p 1 →ₗ[R] F.obj (U 0 ⊓ U 1) p where
  toFun c := edge F U p c 1 0 (U 0 ⊓ U 1) inf_le_right inf_le_left
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

/-- Repeated edges are forced to vanish, and the two opposite edges are
negatives. Thus one value determines the full original ordered cocycle. -/
theorem cocycle_eq_zero (c : F.cochains U p 1) (hc : F.faceDiff U p 1 c = 0)
    (hvalue : evaluate F U p c = 0) : c = 0 := by
  have h10 (W : X.Opens) (h1 : W ≤ U 1) (h0 : W ≤ U 0) :
      edge F U p c 1 0 W h1 h0 = 0 := by
    have h := congrArg (F.res (le_inf h0 h1) p) hvalue
    change F.res (le_inf h0 h1) p
      (edge F U p c 1 0 (U 0 ⊓ U 1) inf_le_right inf_le_left) =
        F.res (le_inf h0 h1) p 0 at h
    rwa [edge_res, map_zero] at h
  have hall (i j : Fin 2) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) :
      edge F U p c i j W hi hj = 0 := by
    fin_cases i <;> fin_cases j
    · exact edge_diagonal F U p c hc 0 W hi
    · rw [edge_reverse F U p c hc]
      change -edge F U p c 1 0 W hj hi = 0
      rw [h10 W hj hi, neg_zero]
    · exact h10 W hi hj
    · exact edge_diagonal F U p c hc 1 W hi
  funext α
  rw [← edge_on_tuple F U p c α]
  exact hall _ _ _ _ _

end CycleQ2OrderedTwoOpenCech

#print axioms CycleQ2OrderedTwoOpenCech.cocycle_eq_zero
