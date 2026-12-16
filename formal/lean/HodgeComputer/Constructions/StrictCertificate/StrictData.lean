import HodgeComputer.Constructions.StrictCertificate.Cut

/-!
# The strict equations over a field

The normal and zero-divergence equations with a homogeneous denominator
constant in the chosen direction. Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.Strict

open StrictCertificate.Axis StrictCertificate.Division HodgeTestbed

variable {k : Type*} [Field k]

def Solution (F A : P k) : Prop :=
  ∃ (j : ℕ) (E : P k) (R : I → P k), Fixed (axis k) E ∧ E.IsHomogeneous j ∧
    (∀ i, (R i).IsHomogeneous (j+1)) ∧ directional F R = A*E ∧
    divergenceNumerator E R = 0

end StrictCertificate.Strict
end
