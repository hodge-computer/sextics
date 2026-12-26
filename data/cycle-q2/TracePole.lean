import Proposal.MovingPencil
import Proposal.PoleCoefficient

/-! Descend a rational primitive of a simple pole by normalized trace.
Prepared with OpenAI Codex. -/

noncomputable section
namespace CycleJet

open ResidueCalculus

theorem trace_pole {K L : Type} [Field K] [CharZero K] [Field L]
    [Algebra K L] [FiniteDimensional K L]
    (D : Fin 5 → Derivation ℤ K K) (a b : K)
    (hs : ∃ w : Fin 5 → L,
      fieldDivergence (fun i => extendFiniteDerivation (D i)) w =
        algebraMap K L a / algebraMap K L b) :
    ∃ V : Fin 5 → K, fieldDivergence D V = a / b := by
  obtain ⟨w, hw⟩ := hs
  rw [← map_div₀] at hw
  obtain ⟨V, _, hV⟩ := AmbientCurve.descend D (fun i => extendFiniteDerivation (D i))
    (fun i => extendFiniteDerivation_apply (D i)) Empty.elim (a / b) w (fun i => i.elim) hw
  exact ⟨V, hV⟩

end CycleJet
end
