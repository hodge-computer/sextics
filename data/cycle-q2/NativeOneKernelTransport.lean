import Proposal.NativeConormalEquivariance
import Proposal.CechColumnArbitraryKernelBound

/-!
# Transport the original fixed one-form kernel

The complex and action are identified before choosing a cohomological
degree. This retains the original ordinary and public column carriers.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeOneKernelTransport

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2NativeConormalEquivariance (oneChain)
open CycleQ2NativeFixedDeRham (FixedColumn)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)

omit [CharZero K] in
/-- Equality of the original complexes, before taking any cohomology. -/
theorem complex_eq : CycleQ2NativeConormalCech.oneFormComplex φ =
    cechCohomComplex (CycleQ2GeometricHodgeThreefold.toBase φ)
      (CycleQ2NativeFixedDeRham.coordinateCover φ h).open_ 1 := rfl

/-- Equality of the actual ordinary chain action with the public action. -/
theorem action_heq : HEq (oneChain φ h z hz)
    (CycleQ2CechColumnPullback.columnAction
      (K := K) (X := threefold φ) (s := CycleQ2GeometricHodgeThreefold.toBase φ)
      (g := (CycleQ2GenericOrbitAction.modelIso φ z hz).hom)
      (CycleQ2GenericOrbitAction.model_over φ z hz)
      (CycleQ2NativeFixedDeRham.coordinateCover φ h)
      (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 1) := HEq.rfl

/-- Transport a bound while retaining the literal native fixed kernel. -/
theorem finite_finrank_le (q : ℤ) (n : ℕ)
    (hb : Module.Finite K (LinearMap.ker ((oneChain φ h z hz).mapH q - LinearMap.id)) ∧
      Module.finrank K (LinearMap.ker ((oneChain φ h z hz).mapH q - LinearMap.id)) ≤ n) :
    Module.Finite K (FixedColumn φ h z hz 1 q) ∧
      Module.finrank K (FixedColumn φ h z hz 1 q) ≤ n := by
  exact CycleQ2CechColumnArbitraryKernelBound.finite_finrank_le
    (K := K) (X := threefold φ) (s := CycleQ2GeometricHodgeThreefold.toBase φ)
    (g := (CycleQ2GenericOrbitAction.modelIso φ z hz).hom)
    (CycleQ2GenericOrbitAction.model_over φ z hz)
    (CycleQ2NativeFixedDeRham.coordinateCover φ h)
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 1
    (CycleQ2NativeConormalCech.oneFormComplex φ) (complex_eq φ h)
    (oneChain φ h z hz) (action_heq φ h z hz) q n hb

end CycleQ2NativeOneKernelTransport

#print axioms CycleQ2NativeOneKernelTransport.finite_finrank_le
