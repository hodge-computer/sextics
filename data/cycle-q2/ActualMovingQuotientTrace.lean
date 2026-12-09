import Proposal.ActualMovingPoleVanishing
import Proposal.GeometricLiteralMovingQuotientTrace

/-! The existing scalar trace is injective on the actual moving residue
quotient, because the preceding actual pole-sheaf cohomology vanishes.
Development source: compilation and independent kernel replay are pending. -/

set_option autoImplicit false
noncomputable section
namespace CycleQ2ActualMovingPoleVanishing

open CategoryTheory CategoryTheory.Abelian
open CycleQ2SeedSectionAffineInjective

local instance : HasExt.{1}
    (CycleQ2GeometricSheafLocalIso.AddSheaf CycleQ2SeedProjectiveImageCocycle.Surface) :=
  HasExt.standard _

/-- The published scalar trace detects every class in the actual moving residue quotient. -/
theorem residueTrace_injective (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i) :
    Function.Injective (CycleQ2LiteralMovingQuotientTrace.residueTrace t ht) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, hy⟩ :=
    (CycleQ2LiteralMovingQuotientTrace.residueTrace_eq_zero_iff t ht x).mp hx
  have hz : y = 0 := (movingPole_hOne t ht).elim _ _
  rw [hz, Ext.zero_comp] at hy
  exact hy.symm

end CycleQ2ActualMovingPoleVanishing
end

#print axioms CycleQ2ActualMovingPoleVanishing.residueTrace_injective
