import Proposal.NativeFixedTwoColumnGeneric
import Proposal.NativeGenericJacobianFrameImage
import Proposal.NativeGenericPositiveCertificates

/-!
# Thirty-three generators for the actual generic fixed two-form H¹ column

All geometry and covariance are discharged by the original chart and
normal-sequence constructions. The original universal character-one frame
then spans the literal fixed column. The coefficient field and coefficient
map remain exactly the geometric monic generic ones.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeFixedTwoColumn

open MvPolynomial Module
open HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericNativeCanonicalTwoHOne (chartGradientUnit vertexUnit)
open CycleQ2NativeCanonicalPolynomialLinear (classMap classMap_surjective classMap_jacobianProduct)
open CycleQ2NativeCanonicalPolynomialAction (classMap_pull)
open CycleQ2NativeCanonicalTwoAction (twoAction)
open CycleQ2NativeFixedDeRham (FixedColumn)
open CycleQ2NativeGenericJacobianFrameImage (frame_unit)

/-- The literal fixed H¹(Ω²) column over the original generic field is finite
and has dimension at most 33. No geometric comparison is a premise. -/
theorem finite_finrank_le (z : K) (hz : z ^ 3 = 1) (hz1 : z ≠ 1) :
    Module.Finite K (FixedColumn coeff vertexUnit z hz 2 1) ∧
      Module.finrank K (FixedColumn coeff vertexUnit z hz 2 1) ≤ 33 := by
  exact CycleQ2NativeFixedTwoColumnGeneric.finite_finrank_le
    coeff chartGradientUnit vertexUnit z hz hz1 (frame_unit 6 1)

end CycleQ2NativeFixedTwoColumn

#print axioms CycleQ2NativeFixedTwoColumn.finite_finrank_le
