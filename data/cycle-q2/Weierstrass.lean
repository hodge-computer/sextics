import HodgeComputer.Constructions.PolynomialCurves.WeightedDegree
import HodgeComputer.Constructions.PolynomialCurves.WeightedIntegration

/-!
# Integration on the moving Weierstrass equation

Only the two passive parameters v and h belong to the coefficient field.
The degree bound 24 in weights of sum 25 suffices at every pole order.
The invariant formulas follow the paired cubic construction of `cycle-three`.
Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace CycleJet.Weierstrass

open AmbientCurve MvPolynomial ResidueCalculus VariableLevels

variable {k : Type*} [Field k]

/-- In coordinate order p, q, m, X, Y, the discriminant calculation gives
the short equation Y² − X³ − P X − Q. -/
def equation (v h : k) : MvPolynomial (Fin 5) k :=
  let p := X 0
  let q := X 1
  let m := X 2
  let a := p^6 + m^2
  let b := q^6 + m^2
  let c := 1 + C v^6
  let d := m*p*q*C (2⁻¹ : k)
  let e := q^3*C v*C (2⁻¹ : k)
  let f := p*C v*C (2⁻¹ : k)
  let S := a*e^2*f + b*d*f^2 + c*d^2*e
  let M := a*b*e*f^2 + a*c*d*e^2 + b*c*d^2*f
  let P := m*S + C h*((9*a*b*c-m*d*e*f)*C (2⁻¹ : k)) - C h^4*C (48⁻¹ : k)
  let Q := -(27*a^2*b^2*c^2 + m*(4*a^2*c*e^3 + 4*a*b^2*f^3 + 6*a*b*c*d*e*f +
    4*b*c^2*d^3) - m^2*d^2*e^2*f^2)*C (4⁻¹ : k) +
    C h*m*M - C h^2*m*S*C (12⁻¹ : k) +
    C h^3*(5*a*b*c*C (8⁻¹ : k) + m*d*e*f*C (24⁻¹ : k)) + C h^6*C (864⁻¹ : k)
  X 4^2 - X 3^3 - P*X 3 - Q

def weights : Fin 5 → ℕ := ![1,1,3,8,12]

theorem degree (v h : k) : (equation v h).weightedTotalDegree weights ≤ 24 := by
  unfold equation
  apply le_trans
  · with_reducible repeat' first
      | apply Degree.mul | apply Degree.pow | apply Degree.add | apply Degree.sub
      | apply Degree.neg | apply Degree.coord | apply Degree.constant
      | apply Degree.one | apply Degree.numeral
  · decide

/-- Polynomial numerators are unrestricted and the same tangent primitive
can be scaled to any power of the level. -/
theorem integrate [CharZero k] (v h : k) (A : MvPolynomial (Fin 5) k) (j : ℕ) :
    ∃ V : Fin 5 → FieldOf k 5, fieldDivergence (spatial k (FieldOf k 5)) V =
      algebraMap _ (FieldOf k 5) A / algebraMap _ (FieldOf k 5) (equation v h) ^ j := by
  have hw : 24 < ∑ i, weights i := by decide
  exact pole _ _ _ (weighted_tangent weights _ (lt_of_le_of_lt (degree v h) hw) A) j

end CycleJet.Weierstrass
end
