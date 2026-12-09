import Proposal.NativeCanonicalTwoHOne
import Proposal.NativeGenericPositiveCertificates

/-!
# The two-form H¹ surjection on the actual monic generic coefficient field

SOURCE-ONLY: elaboration and independent kernel replay are pending.

This module specializes the general actual ordered-column construction.
The original gradient and vertex-unit certificates discharge its geometric
conditions. No literal-fiber smoothness or cohomology comparison is used.
The general module does not import this incidence-field specialization.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2GenericNativeCanonicalTwoHOne

open HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff gradientOpen_unit)
open CycleQ2NativeCanonicalTwoCech (normalComplex twoFormComplex)

/-- The actual generic normal-kernel H¹ maps onto the actual shared ordinary
two-form H¹; both geometric certificates are discharged. -/
def contractionHOne :=
  CycleQ2NativeCanonicalTwoHOne.contractionHOne coeff chartGradientUnit

theorem contractionHOne_surjective : Function.Surjective contractionHOne :=
  CycleQ2NativeCanonicalTwoHOne.contractionHOne_surjective
    coeff chartGradientUnit vertexUnit

/-- A closed actual-generic construction, with no added geometric or
cohomological premises. Its source is the original H⁰(O(6)) ordered row. -/
def fromPositive :=
  CycleQ2NativeCanonicalTwoHOne.fromPositive coeff chartGradientUnit

theorem fromPositive_surjective : Function.Surjective fromPositive :=
  CycleQ2NativeCanonicalTwoHOne.fromPositive_surjective
    coeff chartGradientUnit vertexUnit

theorem fromPositive_normal_image
    (x : (CycleQ2NativePositiveNormalConnecting.rawComplex coeff).H 0) :
    fromPositive
      ((CycleQ2NativePositiveNormalConnecting.normalChain coeff).mapH 0 x) = 0 :=
  CycleQ2NativeCanonicalTwoHOne.fromPositive_normal_image coeff chartGradientUnit x

end CycleQ2GenericNativeCanonicalTwoHOne

#print axioms CycleQ2GenericNativeCanonicalTwoHOne.contractionHOne_surjective
#print axioms CycleQ2GenericNativeCanonicalTwoHOne.fromPositive_surjective
#print axioms CycleQ2GenericNativeCanonicalTwoHOne.fromPositive_normal_image
