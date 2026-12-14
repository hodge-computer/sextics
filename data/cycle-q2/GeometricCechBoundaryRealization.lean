import Proposal.GeometricFiniteCechHOneRefinement
import HodgeComputer.Constructions.CechDeRham.Local

/-! Realization of a native Čech boundary as a sheaf coboundary on the same opens.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory Opposite AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech
open CycleQ2FiniteCechDescent

variable {K : Type} [CommRing K] {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
  {m : ℕ} (U : Fin m → X.Opens) (p : ℕ) (F : AbSheaf X)
  (realize : ∀ W : X.Opens, deRhamSec s W p →+ Sections F W)
  (natural : ∀ {V W : X.Opens} (h : W ≤ V) (x : deRhamSec s V p),
    res F h (realize V x) = realize W (deRhamSecRes s h p x))

private def verts (i : Fin m) : Fin 1 → Fin m := fun _ => i
private def sides (i j : Fin m) : Fin 2 → Fin m := ![i,j]

private theorem one_le (i : Fin m) : U i ≤ opensInter U (verts i) :=
  le_iInf fun _ => le_rfl

private theorem two_le (i j : Fin m) : U i ⊓ U j ≤ opensInter U (sides i j) := by
  apply le_iInf
  intro k
  fin_cases k
  · exact inf_le_left
  · exact inf_le_right

/-- The sheaf-valued edge sections obtained from the native two-index row. -/
abbrev realizedRow (z : cechObj s U p 1) : One F U := fun i j =>
  res F (two_le U i j) (realize _ (z (sides i j)))

include natural in
/-- Realizing the native zero-cochain gives a primitive of the realized boundary. -/
theorem realized_boundary_primitive (x : cechObj s U p 0) :
    ∃ b : CycleQ2FiniteCechDescent.Zero F U, ∀ i j W hi hj,
      res F hj (b j) - res F hi (b i) =
      edgeValue F U (realizedRow s U p F realize (cechDiff s U p 0 x)) i j W hi hj := by
  refine ⟨fun i => res F (one_le U i) (realize _ (x (verts i))), ?_⟩
  intro i j W hi hj
  unfold edgeValue realizedRow
  simp only [natural]
  rw [show cechDiff s U p 0 x (sides i j) =
    deRhamSecRes s (opensInter_le_face U (sides i j) 0) p (x ((sides i j) ∘ (0 : Fin 2).succAbove)) -
    deRhamSecRes s (opensInter_le_face U (sides i j) 1) p (x ((sides i j) ∘ (1 : Fin 2).succAbove)) by
      simp [cechDiff, Fin.sum_univ_two, sub_eq_add_neg]
      rfl]
  simp only [map_sub, deRhamSecRes_comp_apply]
  congr 1
  · apply congrArg (realize W)
    apply deRhamSecRes_cech_congr
    funext k
    fin_cases k
    rfl
  · apply congrArg (realize W)
    apply deRhamSecRes_cech_congr
    funext k
    fin_cases k
    rfl

variable {ι : Type} (V : ι → X.Opens) (ρ : ι → Fin m) (refines : ∀ i, V i ≤ U (ρ i))

include natural in
/-- A row that becomes cohomologous to a nonboundary after realization and
refinement was a nonboundary on the native cover. -/
theorem nonboundary_of_realized_comparison (z : cechObj s U p 1) (c : One F V)
    (nonzero : ¬ ∃ b : CycleQ2FiniteCechDescent.Zero F V, ∀ i j W hi hj,
      res F hj (b j) - res F hi (b i) = edgeValue F V c i j W hi hj)
    (g : CycleQ2FiniteCechDescent.Zero F V)
    (hg : ∀ i j W hi hj, edgeValue F V c i j W hi hj =
      edgeValue F U (realizedRow s U p F realize z) (ρ i) (ρ j) W
        (hi.trans (refines i)) (hj.trans (refines j)) + (res F hj (g j) - res F hi (g i))) :
    ¬ ∃ x, cechDiff s U p 0 x = z := by
  rintro ⟨x, rfl⟩
  obtain ⟨b, hb⟩ := realized_boundary_primitive s U p F realize natural x
  apply nonzero
  refine ⟨fun i => res F (refines i) (b (ρ i)) + g i, ?_⟩
  intro i j W hi hj
  rw [hg, ← hb]
  rw [map_add, map_add, CycleQ2GeometricSheafLocalIso.res_comp F (refines j) hj,
    CycleQ2GeometricSheafLocalIso.res_comp F (refines i) hi]
  abel

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.realized_boundary_primitive
#print axioms CycleQ2RelativeColumn.nonboundary_of_realized_comparison
