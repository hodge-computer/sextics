import Proposal.NativeConormalCechInjective
import Proposal.NativeGenericConormalFaces

/-!
# The ordered conormal connecting map of the actual monic generic threefold

SOURCE-ONLY: elaboration and independent kernel replay are pending.

The small geometric construction uses the original explicit chart-gradient
certificate. Here the published gradientOpen_unit discharges that condition
for the actual generic coefficient field, without a replacement cohomology.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2GenericConormalCech

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff gradientOpen_unit)
open CycleQ2NativeConormalCech
open CycleQ2HodgeCotangentEulerSheaf (ambient conormalMap normalComponent)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

private theorem chartGradientUnit (i : Fin 4) :
    Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap coeff i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F coeff i)))) = ⊤ :=
  CycleQ2GeometricHodgeThreefold.chartGradient_span coeff gradientOpen_unit i

def delta2 : (oneFormComplex coeff).H 2 →ₗ[K] (negativeComplex coeff).H 3 :=
  CycleQ2SmoothConormalCech.delta2 coeff chartGradientUnit

theorem delta2_kernel :
    LinearMap.ker delta2 = LinearMap.range ((toOneChain coeff).mapH 2) :=
  CycleQ2SmoothConormalCech.delta2_kernel coeff chartGradientUnit

theorem conormal_after_delta2 (x : (oneFormComplex coeff).H 2) :
    (conormalChain coeff).mapH 3 (delta2 x) = 0 :=
  CycleQ2SmoothConormalCech.conormal_after_delta2 coeff chartGradientUnit x

theorem gradient_after_delta2 (j : Fin 5) (x : (oneFormComplex coeff).H 2) :
    (moduleHomChain coeff (normalComponent coeff j)).mapH 3 (delta2 x) = 0 :=
  CycleQ2SmoothConormalCech.gradient_after_delta2 coeff chartGradientUnit j x

theorem delta2_injective : Function.Injective delta2 :=
  CycleQ2SmoothConormalCech.delta2_injective coeff chartGradientUnit (by
    rw [CycleQ2MonicGenericAmbientChart.genericCoeff_vertex]
    exact isUnit_one)

end CycleQ2GenericConormalCech

#print axioms CycleQ2GenericConormalCech.delta2
#print axioms CycleQ2GenericConormalCech.delta2_kernel
#print axioms CycleQ2GenericConormalCech.gradient_after_delta2
#print axioms CycleQ2GenericConormalCech.delta2_injective
