import Proposal.GeometricMarkedMovingTest

/-! First-order lifts of the marked sextic for the original double-pole numerator.
The homogeneous pivot derivative compensates for the shift in the weight-two coordinate.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
namespace CycleQ2MarkedPivotAlgebra
open MvPolynomial CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartDerivatives
open CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralAbelJacobiContraction
open CycleQ2LiteralThreefoldChartLift (q Jet)
open CycleQ2LiteralThreefoldKodairaSpencer (test)
abbrev P := ChartPolynomial ℂ

variable {S : Type*} [CommRing S] [Algebra ℂ S]
/-- Translation in the original homogeneous pivot, expressed after the triangular shift. -/
def pivotDerivative (i : Fin 4) (a : Option (Fin 3)) : Derivation ℂ P P :=
  pderiv a + shiftDerivative (S := ℂ) i a • (pderiv none : Derivation ℂ P P)

theorem derivative_dehomogenize (i : Fin 4) (a : Option (Fin 3)) (p : MvPolynomial (Fin 5) ℂ) :
    pivotDerivative i a (dehomogenize i p) = dehomogenize i (pderiv (chartIndex i a) p) :=
  (dehomogenize_pderiv_chartIndex i a p).symm

variable (i : Fin 4) (a : Option (Fin 3)) (point : T i →ₐ[ℂ] S) (u : S)

abbrev chartEval := point.comp (q i)

def jet : P →ₐ[ℂ] Jet S where
  toFun p := (chartEval i point p, u * chartEval i point (test i) * chartEval i point (pivotDerivative i a p))
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · exact map_add _ _ _
    · change _ * chartEval i point (pivotDerivative i a (p+q)) = _ + _
      rw [map_add, map_add, mul_add]
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · exact map_mul _ _ _
    · change _ * chartEval i point (pivotDerivative i a (p*q)) =
        chartEval i point p * (_ * chartEval i point (pivotDerivative i a q)) +
        (_ * chartEval i point (pivotDerivative i a p)) * chartEval i point q
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul]
      ring
  commutes' c := by
    apply TrivSqZeroExt.ext
    · exact (chartEval i point).commutes c
    · change _ * chartEval i point (pivotDerivative i a (C c)) = 0
      rw [show pivotDerivative i a (C c) = 0 from (pivotDerivative i a).map_algebraMap c, map_zero, mul_zero]

theorem jet_aeval : aeval (fun b => jet i a point u (X b)) = jet i a point u :=
  (aeval_unique _).symm

theorem seed_eq : dehomogenize i (CycleQ2IncidenceEquations.smoothF (57 : ℂ) Complex.I) = seedF i := by
  unfold seedF
  rw [CycleQ2IncidenceChartSeedFiber.literal_pointEquationF]

/-- The jet satisfies the literal deformed sextic equation on the specified pivot open. -/
theorem jet_equation (hu : u * chartEval i point (pivotDerivative i a (seedF i)) = 1) : jet i a point u (seedF i) =
    (TrivSqZeroExt.inr 1 : Jet S) * jet i a point u (test i) := by
  apply TrivSqZeroExt.ext
  · change point (q i (seedF i)) = 0 * _
    rw [show q i (seedF i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _)), map_zero, zero_mul]
  · change u * chartEval i point (test i) * chartEval i point (pivotDerivative i a (seedF i)) =
      0 * _ + 1 * chartEval i point (test i)
    rw [zero_mul, one_mul, zero_add, mul_right_comm, hu, one_mul]
/-- Reduction of the full jet gives the original map on the marked affine chart. -/
theorem jet_reduces (p : P) : (jet i a point u p).fst = chartEval i point p := rfl

/-- In unshifted coordinates only the homogeneous pivot moves. -/
theorem velocity (j : Fin 5) :
    (jet i a point u (dehomogenize (S := ℂ) i (X j))).snd =
      if j = chartIndex i a then u * chartEval i point (test i) else 0 := by
  change u * chartEval i point (test i) * chartEval i point (pivotDerivative i a (dehomogenize i (X j))) = _
  rw [derivative_dehomogenize]
  by_cases h : j = chartIndex i a
  · subst j; simp
  · simp [h, pderiv_X_of_ne h]

end CycleQ2MarkedPivotAlgebra
#print axioms CycleQ2MarkedPivotAlgebra.jet_equation
#print axioms CycleQ2MarkedPivotAlgebra.velocity

namespace CycleQ2LiteralThreefoldChartLift
open MvPolynomial CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralAbelJacobiContraction
open CycleQ2LiteralThreefoldKodairaSpencer (test)
open CycleQ2MarkedPivotAlgebra (jet pivotDerivative chartEval)
open CycleQ2IncidenceDehomogenizedChart (dehomogenize)
open CycleQ2IncidenceChartDerivatives (chartIndex)

/-- First-order affine coordinates satisfying the original deformed equation. -/
structure Lift (i : Fin 4) (S : Type*) [CommRing S] [Algebra ℂ S] where
  x : Option (Fin 3) → Jet S
  equation : aeval x (seedF i) = (TrivSqZeroExt.inr 1 : Jet S) * aeval x (test i)

variable {S : Type*} [CommRing S] [Algebra ℂ S]
variable (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S) (u : S)
variable (hu : u * chartEval i f (pivotDerivative i a (seedF i)) = 1)

/-- A lift in the original chart, normalized by the derivative of a homogeneous variable. -/
def homogeneousPivot : Lift i S where
  x b := jet i a f u (X b)
  equation := by
    rw [CycleQ2MarkedPivotAlgebra.jet_aeval]
    exact CycleQ2MarkedPivotAlgebra.jet_equation i a f u hu

/-- Reading a homogeneous coordinate in the original chart recovers its single-pivot velocity. -/
theorem homogeneousPivot_velocity (j : Fin 5) :
    (aeval (homogeneousPivot i a f u hu).x (dehomogenize (S := ℂ) i (X j))).snd =
      if j = chartIndex i a then u * chartEval i f (test i) else 0 := by
  change (aeval (fun b => jet i a f u (X b)) _).snd = _
  rw [CycleQ2MarkedPivotAlgebra.jet_aeval]
  exact CycleQ2MarkedPivotAlgebra.velocity i a f u j

end CycleQ2LiteralThreefoldChartLift
#print axioms CycleQ2LiteralThreefoldChartLift.homogeneousPivot
#print axioms CycleQ2LiteralThreefoldChartLift.homogeneousPivot_velocity
