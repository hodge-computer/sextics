import HodgeComputer.Constructions.DoubleOctic.Generic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Retaining one nonboundary direction

The kernel of the tangent map at a general presentation has dimension
19. Choose 19 of the original coordinates restricting to coordinates on
that kernel. Fix all but one, choosing the free coordinate to detect a
nonboundary velocity. This leaves one parameter in the generic fiber.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Slice

open Module LinearMap DoubleOctic.Rank DoubleOctic.Presentation DoubleOctic.Labels DoubleOctic.Euler
noncomputable section

variable {L : Type*} [Field L]

theorem coordinates {ι : Type*} [Fintype ι] (S : Submodule L (ι → L))
    {n : ℕ} (h : finrank L S = n) :
    ∃ (j : Fin n → ι) (e : (Fin n → L) ≃ₗ[L] S), ∀ v i, (e v).val (j i) = v i := by
  classical
  let p (i : ι) : Dual L S := (LinearMap.proj i).comp S.subtype
  have ht : ⊤ ≤ Submodule.span L (Set.range p) := by
    apply top_le_iff.mpr
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! hn
    exact hz (Subtype.ext (funext fun i => hn (p i) (Set.mem_range_self i)))
  let b := Basis.ofSpan ht
  let b' := finBasisOfFinrankEq L (Dual L S) (Subspace.dual_finrank_eq.trans h)
  let a := b.reindex (b.indexEquiv b')
  have ha : Set.range a ⊆ Set.range p := by
    rw [Basis.range_reindex]
    exact Basis.ofSpan_subset ht
  choose j hj using (fun i => ha (Set.mem_range_self i))
  let e : (Fin n → L) ≃ₗ[L] S := (a.constr L).trans (evalEquiv L S).symm
  refine ⟨j, e, fun v i => ?_⟩
  change p (j i) ((evalEquiv L S).symm ((a.constr L) v)) = v i
  rw [hj, apply_evalEquiv_symm_apply, Basis.constr_basis]

/-- One of the coordinate velocities avoids the boundary space. -/
theorem choose_axis {ι : Type*} {n : ℕ} {S B : Submodule L (ι → L)}
    (e : (Fin n → L) ≃ₗ[L] S) (h : ∃ z ∈ S, z ∉ B) :
    ∃ i, (e (Pi.single i 1)).val ∉ B := by
  obtain ⟨z, hz, hn⟩ := h
  by_contra! hbad
  apply hn
  let u := e.symm ⟨z, hz⟩
  have he := congrArg (S.subtype.comp e.toLinearMap) ((Pi.basisFun L (Fin n)).sum_repr u)
  rw [map_sum] at he
  have hu : (S.subtype.comp e.toLinearMap) u = z := congrArg Subtype.val (e.apply_symm_apply _)
  rw [← hu, ← he]
  apply B.sum_mem
  intro i _
  rw [map_smul, Pi.basisFun_apply]
  exact B.smul_mem _ (hbad i)

abbrev Base := Oct ⊕ Fin 18

def total (Y : Fin 5 → Poly L) (j : Fin 18 → Axis) (v : Axis → L) : Base → L :=
  Sum.elim (tangent Y v) (fun i => v (j i))

theorem slice (Y : Fin 5 → Poly L) (hY : Function.Surjective (tangent Y)) :
    ∃ (j : Fin 18 → Axis) (z : Axis → L), Function.Surjective (total Y j) ∧
      total Y j z = 0 ∧ ¬ Boundary Y (forms column z) := by
  have hs : finrank L (ker (tangent Y)) = 19 := by
    have hd := finrank_range_add_finrank_ker (tangent Y)
    rw [range_eq_top.mpr hY, finrank_top, finrank_pi, count_oct, finrank_pi, count_axis] at hd
    omega
  obtain ⟨j, e, he⟩ := coordinates _ hs
  obtain ⟨i, hi⟩ := choose_axis e (motion Y)
  refine ⟨j ∘ i.succAbove, (e (Pi.single i 1)).val, ?_, ?_, fun h => hi (boundary_range _ _ h)⟩
  · intro w
    obtain ⟨v, hv⟩ := hY (fun k => w (.inl k))
    let p := fun k => w (.inr k) - v (j (i.succAbove k))
    let u : Fin 19 → L := i.insertNth (α := fun _ => L) 0 p
    refine ⟨v + (e u).val, funext fun k => ?_⟩
    cases k with
    | inl k =>
      change tangent Y (v + (e u).val) k = _
      rw [map_add, mem_ker.mp (e u).property, add_zero, hv]
    | inr k =>
      change v (j (i.succAbove k)) + (e u).val (j (i.succAbove k)) = _
      rw [he, show u (i.succAbove k) = p k from Fin.insertNth_apply_succAbove ..]
      exact add_sub_cancel _ _
  · funext k
    cases k with
    | inl k =>
      exact congrFun (mem_ker.mp (e (Pi.single i 1)).property) k
    | inr k =>
      change (e (Pi.single i 1)).val (j (i.succAbove k)) = 0
      rw [he, Pi.single_eq_of_ne (i.succAbove_ne k)]

end
end DoubleOctic.Slice
