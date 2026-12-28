import HodgeComputer.Constructions.PolynomialCurves.AmbientPullback
import HodgeComputer.Constructions.PolynomialCurves.WeightedDegree
import HodgeComputer.Constructions.PolynomialCurves.WeightedIntegration
import Mathlib.Tactic.FinCases

/-!
# Integration on one sheet of the cubic

Only h and the slope d are parameters. Moving y together with x, z and t
gives weight sum seven for the sextic, so the variable-level theorem applies.
Prepared with OpenAI Codex assistance for benediamond.
-/

noncomputable section
namespace TripleDeckDP
open AmbientCurve MvPolynomial ResidueCalculus VariableLevels

variable {K : Type} [Field K]

def level (h d x y z t : K) : K :=
  x^6 + y^6 + z^3 + (1-(d+d⁻¹)*h^3)*t^2 + (5/7)*(x*y^3*z + x*y*z^2 + x*z*t) +
    ((5/7)^2*d^2/(1-d^2)^2*(x^4+y^4) + -((5/7)^2*d*(1+d^2)/(1-d^2)^2)*x^2*y^2)*z

private def equation (h d : K) : MvPolynomial (Fin 4) K :=
  let x := X 0
  let y := X 1
  let z := X 2
  let t := X 3
  x^6 + y^6 + z^3 + C (1-(d+d⁻¹)*h^3)*t^2 + C (5/7)*(x*y^3*z + x*y*z^2 + x*z*t) +
    (C ((5/7)^2*d^2/(1-d^2)^2)*(x^4+y^4) + C (-((5/7)^2*d*(1+d^2)/(1-d^2)^2))*x^2*y^2)*z

private theorem integrate [CharZero K] (h d : K) (A : MvPolynomial (Fin 4) K) :
    ∃ v : Fin 4 → FieldOf K 4, fieldDivergence (spatial K (FieldOf K 4)) v =
      algebraMap _ (FieldOf K 4) A / algebraMap _ (FieldOf K 4) (equation h d)^2 := by
  apply pole
  refine weighted_tangent ![1,1,2,3] _ ?_ _
  unfold equation
  apply lt_of_le_of_lt
  · with_reducible repeat' first
      | apply Degree.mul | apply Degree.pow | apply Degree.add
      | apply Degree.coord | apply Degree.constant
  · decide

/-- Substitute the four moving coordinates. Include the factor 1/(36d) in the density. -/
theorem integrate_sheet [CharZero K] (D : Fin 6 → Derivation ℤ K K) (x : Fin 6 → K)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0) :
    ∃ w : Fin 4 → K, fieldDivergence ![D 0, D 1, D 2, D 3] w =
      (x 0^3 * x 2 / (36*x 5)) / (level (x 4) (x 5) (x 0) (x 1) (x 2) (x 3))^2 := by
  let E : Fin 4 → Derivation ℤ K K := ![D 0, D 1, D 2, D 3]
  let b : Fin 4 → K := ![x 0, x 1, x 2, x 3]
  let h : constants E := ⟨x 4, fun i => by fin_cases i <;> simp [E, hx]⟩
  let d : constants E := ⟨x 5, fun i => by fin_cases i <;> simp [E, hx]⟩
  have hb (i j) : E i (b j) = if j = i then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [E, b, hx]
  have hw := substitute (constants E).subtype b E (fun i c => c.property i) hb
    (X 0^3 * X 2 * C ((36*d)⁻¹)) (equation h d) 2 (integrate h d _)
  simp only [equation, eval₂Hom_X', eval₂Hom_C, map_mul, map_pow, map_add, map_div₀,
    map_inv₀, map_neg, map_sub, map_one, map_ofNat] at hw
  rw [div_eq_mul_inv (x 0^3 * x 2)]
  exact hw

end TripleDeckDP
