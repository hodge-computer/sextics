import Proposal.HigherPoleTransport
import HodgeComputer.Constructions.EllipticCompanions.ProductChart
import HodgeComputer.Constructions.ResidueCalculus.HomogeneousField
import HodgeComputer.Constructions.ResidueCalculus.HypersurfaceDomain

/-!
Physical chart for the exact split-ternary-q2 target.
The coordinate, derivation, and Jacobian arguments reuse the shared
`EllipticCompanions.ProductChart` and `EllipticCompanions.ProductSplitting`
machinery extracted from the accepted `crossed-ternary-asymmetric` construction
of `1337isnot1337`. The chart, exact target, and pole-two field here are
target-specific. Prepared with OpenAI Codex assistance for contributor `fqlx`.
No certificate existence is asserted without the weighted-divergence input.
-/

noncomputable section
namespace SplitTernaryPhysical

open MvPolynomial ResidueCalculus
open EllipticCompanions.ProductSplitting
open EllipticCompanions.ProductChart
open scoped BigOperators

abbrev Poly := EllipticCompanions.ProductChart.Poly
abbrev M := EllipticCompanions.ProductChart.M
abbrev Base := EllipticCompanions.ProductSplitting.Base
abbrev BaseField := EllipticCompanions.ProductSplitting.F
abbrev P2 := EllipticCompanions.ProductSplitting.P2
abbrev baseD := EllipticCompanions.ProductSplitting.baseD
abbrev baseD_polynomial := EllipticCompanions.ProductSplitting.baseD_polynomial

abbrev θ : Poly →+* M := EllipticCompanions.ProductChart.θ (Equiv.refl (Fin 6))
abbrev θ_injective := EllipticCompanions.ProductChart.θ_injective (Equiv.refl (Fin 6))
abbrev θ_C := EllipticCompanions.ProductChart.θ_C (Equiv.refl (Fin 6))
abbrev coordinate := EllipticCompanions.ProductChart.coordinate
abbrev coordinate_ne_zero := EllipticCompanions.ProductChart.coordinate_ne_zero
abbrev chartD := EllipticCompanions.ProductChart.chartD
abbrev chartD_coordinate := EllipticCompanions.ProductChart.chartD_coordinate
abbrev baseIndex := EllipticCompanions.ProductChart.baseIndex
abbrev baseRingMap := EllipticCompanions.ProductChart.baseRingMap
abbrev baseRingMap_C := EllipticCompanions.ProductChart.baseRingMap_C
abbrev baseRingMap_X := EllipticCompanions.ProductChart.baseRingMap_X
abbrev baseValue := EllipticCompanions.ProductChart.baseValue
abbrev baseValue_polynomial := EllipticCompanions.ProductChart.baseValue_polynomial
abbrev chartD_baseValue := EllipticCompanions.ProductChart.chartD_baseValue
abbrev chartD_lambda_base := EllipticCompanions.ProductChart.chartD_lambda_base
abbrev baseIndex_ne_lambda := EllipticCompanions.ProductChart.baseIndex_ne_lambda
abbrev baseIndex_ne_radial := EllipticCompanions.ProductChart.baseIndex_ne_radial
abbrev physicalD := EllipticCompanions.ProductChart.physicalD (Equiv.refl (Fin 6))
abbrev physicalD_θ := EllipticCompanions.ProductChart.physicalD_θ (Equiv.refl (Fin 6))
abbrev physicalVector := EllipticCompanions.ProductChart.physicalVector (Equiv.refl (Fin 6))
abbrev physicalVector_directional := EllipticCompanions.ProductChart.physicalVector_directional (Equiv.refl (Fin 6))
abbrev physicalVector_divergence := EllipticCompanions.ProductChart.physicalVector_divergence (Equiv.refl (Fin 6))

lemma θ_X (i : Fin 6) : θ (X i) =
    ![coordinate 5 * coordinate 0, coordinate 5 * coordinate 1, coordinate 5,
      coordinate 5 * coordinate 4 * coordinate 2, coordinate 5 * coordinate 4 * coordinate 3,
      coordinate 5 * coordinate 4] i := by
  simpa using EllipticCompanions.ProductChart.θ_X (Equiv.refl (Fin 6)) i

local instance : Algebra ℤ M := Ring.toIntAlgebra _

/-- The exact left ternary, with `c = 5/7`. -/
def leftTernary {R : Type*} [CommRing R] (c x a y : R) : R :=
  x ^ 6 + c * x ^ 5 * a + c * x ^ 2 * a ^ 3 * y + 3 * c * x * y ^ 5 + a ^ 6 + 2 * c * a ^ 5 * y + y ^ 6

/-- The exact right ternary; its asymmetric coefficients differ from the left. -/
def rightTernary {R : Type*} [CommRing R] (c x a y : R) : R :=
  x ^ 6 + 2 * c * x ^ 5 * a + 2 * c * x ^ 3 * a * y ^ 2 + c * x * y ^ 5 + a ^ 6 + 3 * c * a ^ 5 * y + y ^ 6

def physicalF : Poly :=
  leftTernary (C (5 / 7 : ℂ)) (X 0) (X 1) (X 2) +
    rightTernary (C (5 / 7 : ℂ)) (X 3) (X 4) (X 5)

def physicalA : Poly := X 0 ^ 4 * X 1 ^ 3 * X 3 ^ 3 * X 4 ^ 2

def firstPolynomial : P2 := leftTernary (MvPolynomial.C (5 / 7 : ℂ)) (MvPolynomial.X 0) (MvPolynomial.X 1) 1
def secondPolynomial : P2 := rightTernary (MvPolynomial.C (5 / 7 : ℂ)) (MvPolynomial.X 0) (MvPolynomial.X 1) 1

def pPolynomial : Base := MvPolynomial.rename firstIndex firstPolynomial
def qPolynomial : Base := MvPolynomial.rename secondIndex secondPolynomial
def sourcePolynomial : Base := X 0 ^ 4 * X 1 ^ 3 * X 2 ^ 3 * X 3 ^ 2

abbrev p : BaseField := EllipticCompanions.ProductSplitting.p firstPolynomial
abbrev q : BaseField := EllipticCompanions.ProductSplitting.q secondPolynomial
def source : BaseField := algebraMap Base BaseField sourcePolynomial

def coefficient : M := algebraMap Poly M (C (5 / 7 : ℂ))

lemma baseValue_p : baseValue p = leftTernary coefficient (coordinate 0) (coordinate 1) 1 := by
  change baseValue (algebraMap Base BaseField pPolynomial) = _
  simp [pPolynomial, firstPolynomial, leftTernary, firstIndex, baseValue_polynomial,
    baseRingMap_C, baseRingMap_X, EllipticCompanions.ProductChart.baseIndex,
    coefficient, coordinate, map_ofNat]

lemma baseValue_q : baseValue q = rightTernary coefficient (coordinate 2) (coordinate 3) 1 := by
  change baseValue (algebraMap Base BaseField qPolynomial) = _
  simp [qPolynomial, secondPolynomial, rightTernary, secondIndex, baseValue_polynomial,
    baseRingMap_C, baseRingMap_X, EllipticCompanions.ProductChart.baseIndex,
    coefficient, coordinate, map_ofNat]

lemma baseValue_source : baseValue source = coordinate 0 ^ 4 * coordinate 1 ^ 3 * coordinate 2 ^ 3 * coordinate 3 ^ 2 := by
  simp [source, sourcePolynomial, baseValue_polynomial,
    baseRingMap_X, EllipticCompanions.ProductChart.baseIndex, coordinate]

lemma θ_F : θ physicalF = coordinate 5 ^ 6 * (baseValue p + coordinate 4 ^ 6 * baseValue q) := by
  rw [baseValue_p, baseValue_q]
  simp only [physicalF, leftTernary, rightTernary, map_add, map_mul, map_pow, map_ofNat, θ_X, θ_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change _ = coordinate 5 ^ 6 * (leftTernary coefficient (coordinate 0) (coordinate 1) 1 +
    coordinate 4 ^ 6 * rightTernary coefficient (coordinate 2) (coordinate 3) 1)
  unfold leftTernary rightTernary coefficient
  ring

lemma θ_A : θ physicalA = coordinate 5 ^ 12 * coordinate 4 ^ 5 * baseValue source := by
  rw [baseValue_source]
  simp only [physicalA, map_mul, map_pow, θ_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma firstPolynomial_ne_zero : firstPolynomial ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ))) h
  norm_num [firstPolynomial, leftTernary] at he

lemma secondPolynomial_ne_zero : secondPolynomial ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ))) h
  norm_num [secondPolynomial, rightTernary] at he

lemma p_ne_zero : p ≠ 0 :=
  EllipticCompanions.ProductSplitting.p_ne_zero firstPolynomial firstPolynomial_ne_zero

lemma q_ne_zero : q ≠ 0 :=
  EllipticCompanions.ProductSplitting.q_ne_zero secondPolynomial secondPolynomial_ne_zero

def directionalP (W : Fin 4 → BaseField) : BaseField := ∑ i, W i * baseD i p
def directionalQ (W : Fin 4 → BaseField) : BaseField := ∑ i, W i * baseD i q

def baseVelocity (W : Fin 4 → BaseField) (i : Fin 4) : M :=
  SplitTernaryHigherPole.baseCoefficient (baseValue p) (baseValue q) (coordinate 4) * baseValue (W i)

def lambdaVelocity (W : Fin 4 → BaseField) : M :=
  SplitTernaryHigherPole.vertical (baseValue p) (baseValue q) (coordinate 4)
    (baseValue source) (baseValue (directionalP W)) (baseValue (directionalQ W))

def transportedVector (W : Fin 4 → BaseField) : Fin 6 → M :=
  physicalVector (fun i => coordinate 5 ^ 6 * baseVelocity W i) (coordinate 5 ^ 6 * lambdaVelocity W)

lemma chart_strict_identity (W : Fin 4 → BaseField)
    (hw : (∑ i, baseD i (W i)) - 5 * directionalP W / (3 * p) - 4 * directionalQ W / (3 * q) = source) :
    coordinate 4 ^ 5 * baseValue source -
        2 * ((∑ i, baseVelocity W i * chartD (baseIndex i)
          (SplitTernaryHigherPole.chartEquation (baseValue p) (baseValue q) (coordinate 4))) +
          lambdaVelocity W * chartD 4
            (SplitTernaryHigherPole.chartEquation (baseValue p) (baseValue q) (coordinate 4))) +
        SplitTernaryHigherPole.chartEquation (baseValue p) (baseValue q) (coordinate 4) *
          ((∑ i, chartD (baseIndex i) (baseVelocity W i)) + chartD 4 (lambdaVelocity W) +
            2 * lambdaVelocity W / coordinate 4) = 0 := by
  apply SplitTernaryHigherPole.strict_chart_from_weighted_divergence
    (fun i => chartD (baseIndex i)) (chartD 4) (fun i => baseValue (W i))
    (baseValue p) (baseValue q) (coordinate 4) (baseValue source)
    (baseValue (directionalP W)) (baseValue (directionalQ W))
    ((map_ne_zero _).mpr p_ne_zero) ((map_ne_zero _).mpr q_ne_zero) (coordinate_ne_zero 4)
  · intro i
    simp [chartD_coordinate, Ne.symm (baseIndex_ne_lambda i)]
  · simp only [chartD_baseValue, directionalP, map_sum, map_mul]
  · simp only [chartD_baseValue, directionalQ, map_sum, map_mul]
  · have he := congrArg baseValue hw
    simpa only [map_sub, map_sum, map_mul, map_div₀, map_ofNat, chartD_baseValue] using he
  · exact chartD_lambda_base p
  · exact chartD_lambda_base q
  · simp [chartD_coordinate]
  · exact chartD_lambda_base source
  · exact chartD_lambda_base (directionalP W)
  · exact chartD_lambda_base (directionalQ W)

/-- The exact strict physical identity conditional on a weighted-divergence
primitive for the prescribed source. It does not assert existence of `W`. -/
theorem transported_strict_identity (W : Fin 4 → BaseField)
    (hw : (∑ i, baseD i (W i)) - 5 * directionalP W / (3 * p) - 4 * directionalQ W / (3 * q) = source) :
    θ physicalA - 2 * (∑ i, transportedVector W i * physicalD i (θ physicalF)) +
      θ physicalF * (∑ i, physicalD i (transportedVector W i)) = 0 := by
  have ht (i : Fin 4) : chartD (baseIndex i) (coordinate 5) = 0 := by
    simp [chartD_coordinate, Ne.symm (baseIndex_ne_radial i)]
  have ht4 : chartD 4 (coordinate 5) = 0 := by simp [chartD_coordinate]
  have hscaled (i : Fin 4) :
      (coordinate 5 ^ 6 * baseVelocity W i) * chartD (baseIndex i) (θ physicalF) =
        coordinate 5 ^ 12 * (baseVelocity W i * chartD (baseIndex i)
          (SplitTernaryHigherPole.chartEquation (baseValue p) (baseValue q) (coordinate 4))) := by
    rw [θ_F]
    change _ = coordinate 5 ^ 12 * (baseVelocity W i * chartD (baseIndex i)
      (baseValue p + coordinate 4 ^ 6 * baseValue q))
    simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, ht, mul_zero]
    ring
  have hscaled4 :
      (coordinate 5 ^ 6 * lambdaVelocity W) * chartD 4 (θ physicalF) =
        coordinate 5 ^ 12 * (lambdaVelocity W * chartD 4
          (SplitTernaryHigherPole.chartEquation (baseValue p) (baseValue q) (coordinate 4))) := by
    rw [θ_F]
    change _ = coordinate 5 ^ 12 * (lambdaVelocity W * chartD 4
      (baseValue p + coordinate 4 ^ 6 * baseValue q))
    simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, ht4, mul_zero]
    ring
  have hdiv (i : Fin 4) : chartD (baseIndex i) (coordinate 5 ^ 6 * baseVelocity W i) =
      coordinate 5 ^ 6 * chartD (baseIndex i) (baseVelocity W i) := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, ht]
  have hdiv4 : chartD 4 (coordinate 5 ^ 6 * lambdaVelocity W) =
      coordinate 5 ^ 6 * chartD 4 (lambdaVelocity W) := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, ht4]
  change θ physicalA - 2 * (∑ i, physicalVector _ _ i * physicalD i (θ physicalF)) +
    θ physicalF * (∑ i, physicalD i (physicalVector _ _ i)) = 0
  rw [physicalVector_directional, physicalVector_divergence]
  simp_rw [hscaled, hdiv]
  rw [hscaled4, hdiv4, θ_A, θ_F]
  simp only [← Finset.mul_sum]
  have he := chart_strict_identity W hw
  unfold SplitTernaryHigherPole.chartEquation at he ⊢
  linear_combination coordinate 5 ^ 12 * he

end SplitTernaryPhysical
end
