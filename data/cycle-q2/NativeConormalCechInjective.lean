import Proposal.NativeConormalCechInjection
import Proposal.NativeOrderedTopComparison

/-!
# Finiteness of the ordinary one-form H² after actual conormal injection

The injection is developed separately so checking it does not require the
native top-quotient trace comparison. This module preserves the original
finite-dimensionality conclusion on the same ordinary Čech carrier.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2SmoothConormalCech

open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)
open CycleQ2NativeConormalCech

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- Finite dimensionality is obtained on the actual ordinary one-form
column, through the original conormal map and the finite Laurent top row. -/
theorem oneForm_hTwo_finite (h : IsUnit (φ vertexCoefficient)) :
    Module.Finite K ((oneFormComplex φ).H 2) := by
  letI := CycleQ2NativeOrderedTopComparison.negative_hThree_finite φ h 6
  exact Module.Finite.of_injective (delta2 φ hg) (delta2_injective φ hg h)


end CycleQ2SmoothConormalCech

#print axioms CycleQ2SmoothConormalCech.oneForm_hTwo_finite
