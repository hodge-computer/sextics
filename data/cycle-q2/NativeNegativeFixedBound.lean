import Proposal.NativeNegativeFixedRaw
import Proposal.NativeOneKernelTransport

/-!
# The negative fixed-column bound on the public carrier

The actual conormal/trace injection and its thirty-three coordinates are
proved in the raw module. This wrapper records the original public column.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeNegativeFixedBound

open AlgebraicGeometry CategoryTheory MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)
open CycleQ2GenericOrbitAction (model_over)
open CycleQ2NativeFixedDeRham (FixedColumn coordinateCover coordinateCover_stable)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

include hg in
/-- The checked generic column equivalence transports the bound to the literal
public fixed-column carrier without expanding the geometric section complex. -/
theorem finite_finrank_le (hz1 : z ≠ 1)
    (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1))) :
    Module.Finite K (FixedColumn φ h z hz 1 2) ∧
      Module.finrank K (FixedColumn φ h z hz 1 2) ≤ 33 := by
  exact CycleQ2NativeOneKernelTransport.finite_finrank_le φ h z hz 2 33
    (finite_finrank_le_native φ h z hz hg hz1 hd)

end CycleQ2NativeNegativeFixedBound

#print axioms CycleQ2NativeNegativeFixedBound.fixedPairing_injective
#print axioms CycleQ2NativeNegativeFixedBound.fixedPairing_covariant
#print axioms CycleQ2NativeNegativeFixedBound.characterPairing_injective
#print axioms CycleQ2NativeNegativeFixedBound.finite_finrank_le
