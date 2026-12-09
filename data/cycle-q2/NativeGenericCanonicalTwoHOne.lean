import Proposal.NativeCanonicalTwoHOne
import Proposal.GenericMonicGradientCertificate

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

private theorem chartGradientUnit (i : Fin 4) :
    Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap coeff i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F coeff i)))) = ⊤ :=
  CycleQ2GeometricHodgeThreefold.chartGradient_span coeff gradientOpen_unit i

private theorem vertexUnit :
    IsUnit (coeff CycleQ2GeometricHodgeThreefold.vertexCoefficient) := by
  rw [CycleQ2MonicGenericAmbientChart.genericCoeff_vertex]
  exact isUnit_one

/-- The actual generic normal-kernel H¹ maps onto the actual shared ordinary
two-form H¹; both geometric certificates are discharged. -/
def contractionHOne : (normalComplex coeff).H 1 →ₗ[K] (twoFormComplex coeff).H 1 :=
  CycleQ2NativeCanonicalTwoHOne.contractionHOne coeff chartGradientUnit

theorem contractionHOne_surjective : Function.Surjective contractionHOne :=
  CycleQ2NativeCanonicalTwoHOne.contractionHOne_surjective
    coeff chartGradientUnit vertexUnit

/-- A closed actual-generic construction, with no added geometric or
cohomological premises. Its source is the original H⁰(O(6)) ordered row. -/
def fromPositive : (CycleQ2NativePositiveNormalConnecting.positiveComplex coeff).H 0 →ₗ[K]
    (twoFormComplex coeff).H 1 :=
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
