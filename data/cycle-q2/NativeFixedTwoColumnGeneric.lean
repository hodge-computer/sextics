import Proposal.NativeFixedTwoColumnRaw
import Proposal.NativeTwoKernelTransport

/-! The original geometric comparison and universal character frame bound
the actual fixed two-form column over any characteristic-zero field with
its original gradient and frame certificates. Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeFixedTwoColumnGeneric
open AlgebraicGeometry CategoryTheory MvPolynomial Module
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2NativeCanonicalPolynomialLinear (classMap classMap_surjective classMap_jacobianProduct)
open CycleQ2NativeCanonicalPolynomialAction (classMap_pull)
open CycleQ2NativeCanonicalTwoAction (twoAction)
open CycleQ2NativeFixedDeRham (FixedColumn)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
    CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)
  (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1) (hz1 : z ≠ 1)

local instance modelSeparated : (threefold φ).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

include hg hz1 in
/-- Original gradient/frame certificates suffice for the actual fixed column. -/
theorem finite_finrank_le (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1))) :
    Module.Finite K (FixedColumn φ h z hz 2 1) ∧
      Module.finrank K (FixedColumn φ h z hz 2 1) ≤ 33 := by
  exact CycleQ2NativeTwoKernelTransport.finite_finrank_le φ h z hz 1 33
    (CycleQ2NativeFixedTwoColumnRaw.finite_finrank_le φ hg h z hz hz1 hd)

end CycleQ2NativeFixedTwoColumnGeneric

#print axioms CycleQ2NativeFixedTwoColumnGeneric.finite_finrank_le
