import Proposal.FermatJacobianHiggsForms
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus

/-! # The double-pole residue of the first upper monomial -/

noncomputable section

namespace CycleQ2MarkedDoublePole

open MvPolynomial
open CycleQ2FermatJacobian (exponent)
open CycleQ2FermatHiggs (basisMonomial)

variable {R : Type} [CommRing R]

/-- In the matrix enumeration the first upper numerator is \(x_2x_3^3w\). -/
theorem first_monomial :
    weightedHomogeneousComponent ![1, 1, 1, 1, 2] 6
      (monomial (exponent (basisMonomial 0)) (1 : R)) = X 2 * X 3 ^ 3 * X 4 := by
  classical
  have e : exponent (basisMonomial 0) =
      Finsupp.single 2 1 + Finsupp.single 3 3 + Finsupp.single 4 1 := by
    change exponent ![0, 0, 1, 3, 1] = _
    ext i
    fin_cases i <;> norm_num [exponent, Finsupp.single_apply, Fin.ext_iff]
  rw [e, weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial _ _ _
    (by simp [Finsupp.weight_single]))]
  rw [X_pow_eq_monomial]
  simp only [X, monomial_mul_monomial, mul_one]

/-- Setting \(x_0=1\) gives the numerator in the chart order \((x_1,x_2,x_3,w)\). -/
theorem first_chart :
    aeval (Fin.cases 1 (X : Fin 4 → MvPolynomial (Fin 4) R))
      (weightedHomogeneousComponent ![1, 1, 1, 1, 2] 6 (monomial (exponent (basisMonomial 0)) (1 : R))) =
      X 1 * X 2 ^ 3 * X 3 := by
  rw [first_monomial]
  simp
  rfl

/-- One normal derivative for the double pole gives the negative Hessian term,
with the cube of the normal derivative of the equation in the denominator. -/
theorem first_normal_coefficient {W : Type*} [Field W]
    (v : MvPolynomial (Fin 4) R →+* W) (f : MvPolynomial (Fin 4) R) :
    let p := X 1 * X 2 ^ 3 * X 3
    v (pderiv 0 f * pderiv 0 p - p * pderiv 0 (pderiv 0 f)) / (v (pderiv 0 f)) ^ 3 =
      -(v p * v (pderiv 0 (pderiv 0 f))) / (v (pderiv 0 f)) ^ 3 := by
  have hp : pderiv 0 (X 1 * X 2 ^ 3 * X 3 : MvPolynomial (Fin 4) R) = 0 := by
    norm_num [Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply, Fin.ext_iff]
  dsimp only
  rw [hp, mul_zero, zero_sub, map_neg, map_mul]

end CycleQ2MarkedDoublePole

#print axioms CycleQ2MarkedDoublePole.first_chart
#print axioms CycleQ2MarkedDoublePole.first_normal_coefficient
