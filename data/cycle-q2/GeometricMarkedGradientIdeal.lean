import Proposal.GeometricMarkedPivotAlgebra

/-! The four homogeneous gradient opens cover each affine weight-one chart of the marked threefold.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
namespace CycleQ2MarkedGradientCover
open AlgebraicGeometry MvPolynomial CycleQ2LiteralAbelJacobiContraction CycleQ2MarkedPivotAlgebra
  CycleQ2LiteralAbelJacobiEquations CycleQ2IncidenceChartDerivatives CycleQ2LiteralAmbientChartJacobian
  CycleQ2LiteralThreefoldKodairaSpencer
open CycleQ2LiteralThreefoldChartLift (q)
def den (i : Fin 4) (a : Option (Fin 3)) : T i := (q i) (pivotDerivative i a (seedF i))

theorem homogeneous_span (i : Fin 4) : Ideal.span (Set.range (den i)) = ⊤ := by
  let I := Ideal.span (Set.range (den i))
  have h (a : Option (Fin 3)) : den i a ∈ I := Ideal.subset_span ⟨a,rfl⟩
  have hnormal : q i (pderiv none (seedF i)) ∈ I := by
    simpa [den,pivotDerivative,shiftDerivative] using h none
  apply top_unique
  rw [← derivatives_span_top i]
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  have hh := (I.sub_mem (h a) (I.mul_mem_left (q i (shiftDerivative i a)) hnormal))
  simpa [den,pivotDerivative, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
    map_mul,map_add,add_sub_cancel_right,derivative] using hh

theorem affine_cover (i : Fin 4) :
    (⨆ a, PrimeSpectrum.basicOpen (den i a)) = ⊤ :=
  PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (homogeneous_span i)

end CycleQ2MarkedGradientCover
#print axioms CycleQ2MarkedGradientCover.affine_cover
