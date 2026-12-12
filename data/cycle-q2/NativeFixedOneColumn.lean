import Proposal.NativeNegativeFixedBound
import Proposal.NativeGenericJacobianFrameImage
import Proposal.NativeGenericPositiveCertificates

/-!
# The actual generic fixed one-form H² column has dimension at most 33

The field, family, coefficient map, and fixed column are the original ones.
The original generic gradient and frame certificates discharge all remaining
algebraic premises of the actual conormal-trace comparison.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeFixedOneColumn

open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericNativeCanonicalTwoHOne (chartGradientUnit vertexUnit)
open CycleQ2NativeFixedDeRham (FixedColumn)
open CycleQ2NativeGenericJacobianFrameImage (frame_unit)

/-- No geometric comparison is a premise of this actual generic fixed-column bound. -/
theorem finite_finrank_le (z : K) (hz : z ^ 3 = 1) (hz1 : z ≠ 1) :
    Module.Finite K (FixedColumn coeff vertexUnit z hz 1 2) ∧
      Module.finrank K (FixedColumn coeff vertexUnit z hz 1 2) ≤ 33 :=
  CycleQ2NativeNegativeFixedBound.finite_finrank_le coeff vertexUnit z hz chartGradientUnit
    hz1 (frame_unit 6 1)

end CycleQ2NativeFixedOneColumn

#print axioms CycleQ2NativeFixedOneColumn.finite_finrank_le
