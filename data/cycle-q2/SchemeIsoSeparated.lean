import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Separatedness transported along an actual scheme isomorphism, with
the composition factors provided explicitly before specialization.
Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2SchemeIsoSeparated
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

theorem target {X Y : Scheme.{u}} [X.IsSeparated] (e : X ≅ Y) : Y.IsSeparated := by
  refine ⟨?_⟩
  have hi : IsSeparated e.inv := IsSeparated.isSeparated_of_mono e.inv
  have ht : IsSeparated (terminal.from X) :=
    Scheme.IsSeparated.isSeparated_terminal_from
  have hc : IsSeparated (e.inv ≫ terminal.from X) :=
    IsSeparated.stableUnderComposition.comp_mem e.inv (terminal.from X) hi ht
  exact (terminal.comp_from e.inv) ▸ hc

end CycleQ2SchemeIsoSeparated
end

#print axioms CycleQ2SchemeIsoSeparated.target
