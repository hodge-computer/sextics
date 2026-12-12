import HodgeComputer.Constructions.CechDeRham.Local

/-!
# Degree-zero forms and their actual pullbacks

The original exterior-power equivalence identifies ordinary zero-forms
with their coefficient algebra, naturally for the original deRhamMap.

Prepared with OpenAI ChatGPT assistance. Development elaboration and
independent kernel replay are recorded separately from full verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2DeRhamZeroCarrier

open HodgeComputer.CechDeRham

universe u v
variable {K : Type u} [CommRing K] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]

def coefficientEquiv : deRhamModule K A 0 ≃ₗ[K] A :=
  (exteriorPower.zeroEquiv A (KaehlerDifferential K A)).restrictScalars K

theorem coefficient_pullback (f : A →ₐ[K] B) (ω : deRhamModule K A 0) :
    coefficientEquiv (deRhamMap f 0 ω) = f (coefficientEquiv ω) := by
  change exteriorPower.zeroEquiv B (KaehlerDifferential K B) (deRhamMap f 0 ω) =
    f (exteriorPower.zeroEquiv A (KaehlerDifferential K A) ω)
  have hω : ω ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A 0)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have he : deRhamMap f 0 (exteriorPower.ιMulti A 0 v) =
        exteriorPower.ιMulti B 0 Fin.elim0 := by
      apply Subtype.ext
      change deRhamAlgMap f (ExteriorAlgebra.ιMulti A 0 v) =
        ExteriorAlgebra.ιMulti B 0 Fin.elim0
      simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil, map_one]
    rw [he, exteriorPower.zeroEquiv_ιMulti, exteriorPower.zeroEquiv_ιMulti, map_one]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    rw [deRhamMap_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul, hx]

end CycleQ2DeRhamZeroCarrier
end

#print axioms CycleQ2DeRhamZeroCarrier.coefficient_pullback
