import Proposal.GeometricFiniteCechHOneRefinement
import Proposal.GeometricFiniteCechOneAdditivity

/-! A change of local two-forms on a finite cover preserves the derived Hodge class.
The measured edge values also furnish the cocycle condition for the new representative.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace CycleQ2MarkedHodgeGauge
open CategoryTheory TopologicalSpace CycleQ2GeometricSheafLocalIso CycleQ2InjectiveCech
  CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent CycleQ2FiniteCechOneAdditivity CycleQ2FiniteCechHOne
variable {X : TopCat.{0}} {ι : Type} {F : AbSheaf X} (U : ι → Opens X)
local instance : HasExt.{1} (AbSheaf X) := HasExt.standard _
variable (G : Zero F U)

def correction : One F U := fun i j => res F inf_le_right (G j) - res F inf_le_left (G i)

/-- An edge sum written first vertex minus second is the Čech differential
of the negative vertex cochain. -/
theorem sum_eq_correction_neg (a b : One F U)
    (h : ∀ i j, a i j + b i j = res F inf_le_left (G i) - res F inf_le_right (G j)) :
    a + b = correction U (-G) := by
  funext i j
  change a i j + b i j = res F inf_le_right (-(G j)) - res F inf_le_left (-(G i))
  rw [map_neg, map_neg, neg_sub_neg]
  exact h i j

theorem correction_closed : IsOneCocycle F U (correction U G) := by
  intro i j k W hi hj hk
  simp only [correction,map_sub,res_comp]
  abel

theorem closed_of_edges {c p : One F U} (hc : IsOneCocycle F U c)
    (h : p = c + correction U G) : IsOneCocycle F U p :=
  h ▸ (oneCocycles U).add_mem hc (correction_closed U G)

theorem class_eq_of_edges [Fintype ι] (hU : (⨆ i, U i) = ⊤)
    {c p : One F U} (hc : IsOneCocycle F U c) (h : p = c + correction U G) :
    cechOneClass U hU p (closed_of_edges U G hc h) = cechOneClass U hU c hc := by
  subst p
  have hz : cechOneClass U hU (correction U G) (correction_closed U G) = 0 := by
    apply cechOneClass_eq_zero_of_primitive U hU _ _ G
    intro i j W hi hj
    simp only [edgeValue,correction,map_sub,res_comp]
  rw [cechOneClass_add U hU c _ hc (correction_closed U G),hz,add_zero]

/-- If the sum has a vertex primitive, the moving cochain is closed and
its degree-one class is the negative of the signed graph class. -/
theorem class_eq_neg_of_sum [Fintype ι] (hU : (⨆ i, U i) = ⊤)
    (c g : One F U) (hg : IsOneCocycle F U g) (h : c + g = correction U G) :
    ∃ hc : IsOneCocycle F U c, cechOneClass U hU c hc = -cechOneClass U hU g hg := by
  have he : c = -g + correction U G := by rw [← h]; abel
  have hn : IsOneCocycle F U (-g) := (oneCocycles (F := F) U).neg_mem hg
  refine ⟨closed_of_edges U G hn he, (class_eq_of_edges U G hU hn he).trans ?_⟩
  exact (cechOneClassHom (F := F) U hU).map_neg ⟨g, hg⟩

end CycleQ2MarkedHodgeGauge
#print axioms CycleQ2MarkedHodgeGauge.class_eq_of_edges
#print axioms CycleQ2MarkedHodgeGauge.class_eq_neg_of_sum
