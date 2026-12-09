import Proposal.CechColumnPullback

/-!
# Bounds on the original fixed column before geometric specialization

The ordinary column-action kernel and the public fixed-column carrier are
definitionally equal. This theorem records the whole finite-rank conclusion
in the generic scheme context, avoiding repeated concrete carrier reduction.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2CechColumnFiniteBound
open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
    {s : X ⟶ Spec (CommRingCat.of K)} {g : X ⟶ X}
    (hs : g ≫ s = s) (U : FinAffineCover X)
    (hU : ∀ i, U.open_ i ≤ g ⁻¹ᵁ U.open_ i)

theorem finite_finrank_le (p : ℕ) (q : ℤ) (n : ℕ)
    (hb : Module.Finite K
        (LinearMap.ker ((CycleQ2CechColumnPullback.columnAction hs U hU p).mapH q - LinearMap.id)) ∧
      Module.finrank K
        (LinearMap.ker ((CycleQ2CechColumnPullback.columnAction hs U hU p).mapH q - LinearMap.id)) ≤ n) :
    Module.Finite K (CycleQ2CechFixedH3Dimension.FixedColumn hs U hU p q) ∧
      Module.finrank K (CycleQ2CechFixedH3Dimension.FixedColumn hs U hU p q) ≤ n := hb

theorem finite_finrank_zero (p : ℕ) (q : ℤ)
    (hb : Module.Finite K
        (LinearMap.ker ((CycleQ2CechColumnPullback.columnAction hs U hU p).mapH q - LinearMap.id)) ∧
      Module.finrank K
        (LinearMap.ker ((CycleQ2CechColumnPullback.columnAction hs U hU p).mapH q - LinearMap.id)) = 0) :
    Module.Finite K (CycleQ2CechFixedH3Dimension.FixedColumn hs U hU p q) ∧
      Module.finrank K (CycleQ2CechFixedH3Dimension.FixedColumn hs U hU p q) = 0 := hb

end CycleQ2CechColumnFiniteBound
end
#print axioms CycleQ2CechColumnFiniteBound.finite_finrank_le
#print axioms CycleQ2CechColumnFiniteBound.finite_finrank_zero
