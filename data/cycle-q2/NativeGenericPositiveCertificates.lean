import Proposal.GenericMonicGradientCertificate

/-! Actual generic chart-gradient and vertex certificates for the original
coefficient point. Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2GenericNativeCanonicalTwoHOne
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff gradientOpen_unit)
theorem chartGradientUnit (i : Fin 4) :
    Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap coeff i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F coeff i)))) = ⊤ :=
  CycleQ2GeometricHodgeThreefold.chartGradient_span coeff gradientOpen_unit i

theorem vertexUnit :
    IsUnit (coeff CycleQ2GeometricHodgeThreefold.vertexCoefficient) := by
  rw [CycleQ2MonicGenericAmbientChart.genericCoeff_vertex]
  exact isUnit_one


end CycleQ2GenericNativeCanonicalTwoHOne
#print axioms CycleQ2GenericNativeCanonicalTwoHOne.chartGradientUnit
#print axioms CycleQ2GenericNativeCanonicalTwoHOne.vertexUnit
