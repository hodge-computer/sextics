import HodgeComputer.Constructions.CechDeRham.Local
import Proposal.GeometricWeightedPoleThree

/-! # The native rational restriction is the shared de Rham pullback -/

noncomputable section

namespace CycleQ2NativeFieldRestriction

open HodgeComputer.CechDeRham
open CycleQ2WeightedRationalRestriction (oneForm evaluate)
open CycleQ2GeometricExteriorSheaf (exteriorMap exteriorMap_wedge)
open CycleQ2UniversalWeightedDeRham (K W)

variable {A : Type} [CommRing A] [Algebra K A] (φ : A →ₐ[K] W)

private theorem ιMulti_succ' {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (p : ℕ) (v : Fin (p + 1) → M) :
    ExteriorAlgebra.ιMulti R (p + 1) v =
      ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R p (Fin.tail v) := by
  simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]

private theorem map_ιMulti (p : ℕ) (v : Fin p → KaehlerDifferential K A) :
    deRhamAlgMap φ (ExteriorAlgebra.ιMulti A p v) =
      ExteriorAlgebra.ιMulti W p (fun i => oneForm φ (v i)) := by
  induction p with
  | zero => simp [ExteriorAlgebra.ιMulti_apply]
  | succ n ih =>
    rw [ιMulti_succ', ιMulti_succ', map_mul, deRhamAlgMap_ι, ih]
    rfl

/-- The semilinear rational restriction of any exterior form agrees with
the map on ordinary relative forms in the shared Čech complex. -/
theorem deRhamMap_eq_evaluate (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap φ p ω = evaluate φ p ω := by
  have hω : ω ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A p)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [evaluate, exteriorMap_wedge]
    exact Subtype.ext (map_ιMulti φ p v)
  | zero => exact (deRhamMap φ p).map_zero.trans (evaluate φ p).map_zero.symm
  | add x y _ _ hx hy =>
    exact ((deRhamMap φ p).map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans
      ((evaluate φ p).map_add x y).symm)
  | smul a x _ hx =>
    exact (deRhamMap_smul φ p a x).trans ((congrArg (φ a • ·) hx).trans
      ((evaluate φ p).map_smulₛₗ a x).symm)

end CycleQ2NativeFieldRestriction

#print axioms CycleQ2NativeFieldRestriction.deRhamMap_eq_evaluate
