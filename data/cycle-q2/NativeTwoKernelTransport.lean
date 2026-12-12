import Proposal.NativeCanonicalTwoAction
import Proposal.OrderThreeTwistedCharacter
import Proposal.CechColumnArbitraryKernelBound

/-! Transport the original fixed two-form kernel while its cohomological
degree remains symbolic. The source and target are the original ordinary
and public column carriers. Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeTwoKernelTransport

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2NativeCanonicalTwoAction (twoAction)
open CycleQ2NativeFixedDeRham (FixedColumn)
open CycleQ2OrderThreeTwistedCharacter (Fixed)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)

omit [CharZero K] in
/-- The original ordinary complex agrees before any cohomological degree
is chosen. -/
theorem complex_eq : CycleQ2NativeCanonicalTwoCech.twoFormComplex φ =
    cechCohomComplex (CycleQ2GeometricHodgeThreefold.toBase φ)
      (CycleQ2NativeFixedDeRham.coordinateCover φ h).open_ 2 := rfl

/-- Equality of the original chain actions precedes all cohomology. -/
theorem action_heq : HEq (twoAction φ z hz h)
    (CycleQ2CechColumnPullback.columnAction
      (K := K) (X := threefold φ) (s := CycleQ2GeometricHodgeThreefold.toBase φ)
      (g := (CycleQ2GenericOrbitAction.modelIso φ z hz).hom)
      (CycleQ2GenericOrbitAction.model_over φ z hz)
      (CycleQ2NativeFixedDeRham.coordinateCover φ h)
      (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 2) := HEq.rfl

/-- The public carrier agrees with the original ordinary fixed kernel in
every symbolic integer degree. -/
theorem finite_finrank_le (q : ℤ) (n : ℕ)
    (hb : Module.Finite K (Fixed ((twoAction φ z hz h).mapH q)) ∧
      Module.finrank K (Fixed ((twoAction φ z hz h).mapH q)) ≤ n) :
    Module.Finite K (FixedColumn φ h z hz 2 q) ∧
      Module.finrank K (FixedColumn φ h z hz 2 q) ≤ n := by
  exact CycleQ2CechColumnArbitraryKernelBound.finite_finrank_le
    (K := K) (X := threefold φ) (s := CycleQ2GeometricHodgeThreefold.toBase φ)
    (g := (CycleQ2GenericOrbitAction.modelIso φ z hz).hom)
    (CycleQ2GenericOrbitAction.model_over φ z hz)
    (CycleQ2NativeFixedDeRham.coordinateCover φ h)
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 2
    (CycleQ2NativeCanonicalTwoCech.twoFormComplex φ) (complex_eq φ h)
    (twoAction φ z hz h) (action_heq φ h z hz) q n hb

end CycleQ2NativeTwoKernelTransport

#print axioms CycleQ2NativeTwoKernelTransport.finite_finrank_le
