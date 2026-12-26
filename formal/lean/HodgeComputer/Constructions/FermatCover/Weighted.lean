import HodgeComputer.Constructions.PolynomialCurves.WeightedDegree
import HodgeComputer.Constructions.PolynomialCurves.WeightedIntegration
import HodgeComputer.Constructions.FermatCover.Ambient

/-!
# Weighted integration on the Fermat quotient

The coefficient of the ternary deformation is arbitrary, including zero.
The split sextic is due to `fqlx` and its deformation to `hodgepodgeconjecture`.
Prepared with OpenAI Codex assistance for `benediamond`.
-/

noncomputable section

namespace FermatCover.Ambient
open MvPolynomial AmbientCurve VariableLevels ResidueCalculus DoubleOctic.Legal

def weightedEquation {k : Type*} [CommRing k] (d a b : k) : Poly k :=
  let x : Fin 5 → Poly k := X
  x 0^6 + x 1^6 + x 2^6 + x 4 * (C a * x 0^3 * x 1 + C b * x 1^3 * x 2) +
    x 3^3 - 3 * x 3 * x 4^2 + C d * (x 0^5 * x 1 + 2 * x 1^5 * x 2 + x 2^5 * x 0)

/-- The density can be any polynomial over the field of constants. -/
theorem weighted_exact {k : Type*} [Field k] [CharZero k] (d a b : k) (U : Poly k) :
    Exact (weightedEquation d a b) U := by
  apply pole
  refine weighted_tangent ![1,1,1,2,2] _ ?_ _
  unfold weightedEquation
  dsimp only
  apply lt_of_le_of_lt
  · with_reducible repeat' first
      | apply Degree.mul | apply Degree.pow | apply Degree.add | apply Degree.sub
      | apply Degree.coord | apply Degree.constant | apply Degree.numeral
  · decide

def deformedSextic (d : ℂ) : R :=
  physicalSextic .split + C d * (X 0^5 * X 1 + 2 * X 1^5 * X 2 + X 2^5 * X 0)

theorem deformedSextic_zero : deformedSextic 0 = physicalSextic .split := by
  simp [deformedSextic]

theorem deformedSextic_homogeneous (d : ℂ) : (deformedSextic d).IsHomogeneous 6 := by
  have h (i j : Fin 6) : (X (R := ℂ) i^5 * X j).IsHomogeneous 6 :=
    (isHomogeneous_X_pow i 5).mul (isHomogeneous_X ℂ j)
  have h2 : ((2 : R) * X 1^5 * X 2).IsHomogeneous 6 := by
    rw [mul_assoc]
    exact (show (2 : R).IsHomogeneous 0 from by
      simpa only [map_ofNat] using isHomogeneous_C (Fin 6) (2 : ℂ)).mul (h 1 2)
  exact (physicalSextic_isHomogeneous .split).add <|
    (isHomogeneous_C _ d).mul (((h 0 1).add h2).add (h 2 0))

section Univariate
open Polynomial
local notation "C'" => Polynomial.C
local notation "t" => Polynomial.X

/-- The deformation vanishes in the Eisenstein specialization of the split sextic. -/
theorem deformedSextic_prime (d : ℂ) : Prime (deformedSextic d) := by
  let u : Fin 5 → Poly ℂ := MvPolynomial.X
  let H := C' (MvPolynomial.C d * u 0) * t^5 + C' (MvPolynomial.C d * u 1^5) * t +
    C' (2 * MvPolynomial.C d * u 0^5 * u 1)
  have h : finSuccEquiv ℂ 5 (deformedSextic d) = physicalPolynomial .split + H := by
    have he : Fin.cases (t : Polynomial (Poly ℂ)) (fun j => C' (MvPolynomial.X j)) =
        ![t, C' (u 0), C' (u 1), C' (u 2), C' (u 3), C' (u 4)] := by
      funext i
      fin_cases i <;> rfl
    rw [deformedSextic, map_add, physicalSextic_univariate]
    congr 1
    simp [H, finSuccEquiv_apply, he, map_ofNat]
    ring
  have hm : (physicalPolynomial .split + H).Monic := by
    unfold physicalPolynomial H
    rw [add_assoc]
    apply monic_X_pow_add
    compute_degree
    norm_num
  have hi : Complex.I^6 = (-1 : ℂ) := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
    norm_num
  apply Irreducible.prime
  apply (MulEquiv.irreducible_iff (finSuccEquiv ℂ 5)).mp
  rw [h]
  apply hm.irreducible_of_irreducible_map (eisensteinSixthSpecialization Complex.I)
  rw [Polynomial.map_add, physicalPolynomial_specialization .split Complex.I hi]
  have hH : H.map (eisensteinSixthSpecialization Complex.I) = 0 := by
    simp [H, u, eisensteinSixthSpecialization]
  rw [hH, add_zero]
  exact irreducible_power_add_constant ((t + 1)^6 - 1 : ℂ[X])
    (by simp [coeff_X_add_one_pow]) (by norm_num [coeff_X_add_one_pow, Polynomial.coeff_one]) 6 (by decide)

end Univariate

/-- Integrate the single quotient polynomial family to certify the entire deformation. -/
theorem deformed_certificate (d : ℂ) :
    HodgeComputer.HasCertificate (deformedSextic d) 1 (X 0^3 * X 3^3) := by
  apply certificate (deformedSextic_homogeneous d) (deformedSextic_prime d)
  intro L _ _ p φ hc
  let e : p.constants := ⟨φ d, by
    intro i
    fin_cases i <;> simp [Chart.E, Chart.radial_apply, _root_.smul_apply, hc]⟩
  refine ⟨weightedEquation e p.α p.β, ?_, weighted_exact _ _ _ _⟩
  simp [Chart.eval, weightedEquation, deformedSextic, physicalSextic, Chart.z,
    Chart.S, Chart.P, Chart.α, Chart.β, e]
  have ha : p.x 3 = p.a * p.T := (div_mul_cancel₀ _ p.nonzero).symm
  have hb : p.x 5 = p.b * p.T := (div_mul_cancel₀ _ p.nonzero).symm
  linear_combination p.root - p.x 0^3 * p.x 1 * p.x 4 * ha - p.x 1^3 * p.x 2 * p.x 4 * hb

end FermatCover.Ambient
