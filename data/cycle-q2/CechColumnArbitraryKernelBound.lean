import Proposal.CechColumnPullback

/-!
# Dimension bounds for invariant Čech columns

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Bounds on the original fixed column before geometric specialization

The ordinary column-action kernel and the public fixed-column carrier are
definitionally equal. This theorem records the whole finite-rank conclusion
in the generic scheme context, avoiding repeated concrete carrier reduction.
-/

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

/-! Transport a fixed-kernel bound through explicit equalities of the
original complex and action. The bound hypothesis keeps its own complex
carrier throughout specialization. Prepared with OpenAI ChatGPT assistance. -/
noncomputable section
namespace CycleQ2CechColumnArbitraryKernelBound
open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
    {s : X ⟶ Spec (CommRingCat.of K)} {g : X ⟶ X}
    (hs : g ≫ s = s) (U : FinAffineCover X)
    (hU : ∀ i, U.open_ i ≤ g ⁻¹ᵁ U.open_ i)

/-- All carrier changes occur before a geometric complex is substituted. -/
theorem finite_finrank_le (p : ℕ) (C : KComplex.{u, u} K)
    (hC : C = cechCohomComplex s U.open_ p)
    (a : KChainMap C C)
    (ha : HEq a (CycleQ2CechColumnPullback.columnAction hs U hU p))
    (q : ℤ) (n : ℕ)
    (hb : Module.Finite K (LinearMap.ker (a.mapH q - LinearMap.id)) ∧
      Module.finrank K (LinearMap.ker (a.mapH q - LinearMap.id)) ≤ n) :
    Module.Finite K (CycleQ2CechFixedH3Dimension.FixedColumn hs U hU p q) ∧
      Module.finrank K (CycleQ2CechFixedH3Dimension.FixedColumn hs U hU p q) ≤ n := by
  subst C
  have ha' : a = CycleQ2CechColumnPullback.columnAction hs U hU p := eq_of_heq ha
  subst a
  exact CycleQ2CechColumnFiniteBound.finite_finrank_le hs U hU p q n hb

/-- The zero-rank version retains the same original complex and action. -/
theorem finite_finrank_zero (p : ℕ) (C : KComplex.{u, u} K)
    (hC : C = cechCohomComplex s U.open_ p)
    (a : KChainMap C C)
    (ha : HEq a (CycleQ2CechColumnPullback.columnAction hs U hU p))
    (q : ℤ)
    (hb : Module.Finite K (LinearMap.ker (a.mapH q - LinearMap.id)) ∧
      Module.finrank K (LinearMap.ker (a.mapH q - LinearMap.id)) = 0) :
    Module.Finite K (CycleQ2CechFixedH3Dimension.FixedColumn hs U hU p q) ∧
      Module.finrank K (CycleQ2CechFixedH3Dimension.FixedColumn hs U hU p q) = 0 := by
  subst C
  have ha' : a = CycleQ2CechColumnPullback.columnAction hs U hU p := eq_of_heq ha
  subst a
  exact CycleQ2CechColumnFiniteBound.finite_finrank_zero hs U hU p q hb

end CycleQ2CechColumnArbitraryKernelBound

end
