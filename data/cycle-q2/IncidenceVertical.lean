import Proposal.IncidenceMarkedDegree

/-!
# The unramified chart on the marked seed curve

On the plane X₃ = 0, the seed equations make the exceptional points
X₀ w = 0 algebraic in projective coordinates. No such point can lie on
a section with independent coefficients, because the matrix has an
active entry at every curve point.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceVertical

open MvPolynomial
open CycleQ2IncidenceDehomogenizedChart
open CycleQ2LiteralAbelJacobiBertiniMinor
open CycleQ2RelativeCurveChart
open SmoothSeedTransverse (seed entry row row_expansion)
open CycleQ2FirstOrderCurveChartFlat CycleQ2LiteralAbelJacobiSeedLiftPoints
open CycleQ2IncidenceChartSeedFiber
open CycleQ2IncidenceEquations
open CycleQ2GeometricIncidenceProj
open CycleQ2IncidenceImageLine
open CycleQ2IncidenceJacobianNaturality
open CycleQ2IncidencePolynomialJacobianBinding

variable {L : Type} [Field L] [CharZero L]

private theorem cubic_algebraic {a b u z : L} (ha : IsAlgebraic ℚ a)
    (hb : IsAlgebraic ℚ b) (hu : IsAlgebraic ℚ u) (hne : u ≠ 0)
    (h : b + a * z ^ 2 - u * z ^ 3 = 0) : IsAlgebraic ℚ z := by
  let K := algebraicClosure ℚ L
  let c : K := ⟨a, mem_algebraicClosure_iff.mpr ha⟩
  let d : K := ⟨b, mem_algebraicClosure_iff.mpr hb⟩
  let e : K := ⟨u, mem_algebraicClosure_iff.mpr hu⟩
  refine IsAlgebraic.restrictScalars ℚ (S := K)
    ⟨Polynomial.C d + Polynomial.C c * Polynomial.X ^ 2 -
      Polynomial.C e * Polynomial.X ^ 3, ?_, ?_⟩
  · intro hz
    have eq := congrArg (fun p : Polynomial K => p.coeff 3) hz
    norm_num [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at eq
    exact hne (congrArg (fun x : K => (x : L)) eq)
  · simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h

/-- Divide by X₂ on the common exceptional locus. Its vanishing would
force all four weight-one coordinates to vanish. -/
private theorem exceptional_algebraic (x : Fin 4 → L) (w u : L) (i : Fin 4) (hi : x i = 1)
    (hu : u ^ 2 = -1) (h₃ : x 3 = 0) (hex : x 0 = 0 ∨ w = 0)
    (hf : x 0 ^ 6 + x 2 ^ 6 + w ^ 3 = 0)
    (hh : x 2 ^ 3 + x 0 * x 1 ^ 2 + x 0 ^ 3 - u * x 1 ^ 3 = 0) :
    (∀ j, IsAlgebraic ℚ (x j)) ∧ IsAlgebraic ℚ w := by
  have hu₀ : u ≠ 0 := by rintro rfl; norm_num at hu
  have hua : IsAlgebraic ℚ u := IsAlgebraic.of_pow (n := 2) (by decide)
    (by rw [hu]; exact (isAlgebraic_one (R := ℚ) (A := L)).neg)
  have h₂ : x 2 ≠ 0 := by
    intro h₂
    have h₀ : x 0 = 0 := hex.elim id fun hw => by simpa [h₂, hw] using hf
    have h₁ : x 1 = 0 := by simpa [h₀, h₂, hu₀] using hh
    fin_cases i <;> simp [h₀, h₁, h₂, h₃] at hi
  have h₀ : IsAlgebraic ℚ (x 0 / x 2) := by
    rcases hex with hx | hx
    · rw [hx, zero_div]
      exact isAlgebraic_zero
    have h : (x 0 / x 2) ^ 6 = -1 := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ h₂)]
      rw [hx] at hf
      linear_combination hf
    exact IsAlgebraic.of_pow (n := 6) (by decide) (by rw [h]; exact (isAlgebraic_one (R := ℚ) (A := L)).neg)
  have h₁ : IsAlgebraic ℚ (x 1 / x 2) := by
    apply cubic_algebraic h₀ ((isAlgebraic_one (R := ℚ) (A := L)).add (h₀.pow 3)) hua hu₀
    field_simp
    linear_combination hh
  have h (j : Fin 4) : IsAlgebraic ℚ (x j / x 2) := by
    fin_cases j <;> simp [h₀, h₁, h₂, h₃, isAlgebraic_zero, isAlgebraic_one]
  have ha := h i
  rw [hi, one_div] at ha
  have h₂a : IsAlgebraic ℚ (x 2) := by simpa using ha.inv
  have hx (j) : IsAlgebraic ℚ (x j) := by simpa [h₂] using (h j).mul h₂a
  refine ⟨hx, IsAlgebraic.of_pow (n := 3) (by decide) ?_⟩
  rw [eq_neg_of_add_eq_zero_right hf]
  exact (((hx 0).pow 6).add (h₂a.pow 6)).neg

variable [Algebra ℂ L]

/-- An active row of the seed matrix gives a nontrivial relation among the
section coefficients if the chart coordinates are all algebraic. -/
private theorem not_algebraic (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (i : Fin 4)
    (a b : Fin 3) (x : Option (Fin 3) → L)
    (hr : aeval x (row i t a) = 0) (hn : aeval x (entry i a b) ≠ 0)
    (hx : ∀ j, IsAlgebraic ℚ (x j)) : False := by
  let K := algebraicClosure ℚ L
  let v : Option (Fin 3) → K := fun j => ⟨x j, mem_algebraicClosure_iff.mpr (hx j)⟩
  let u (j : Fin 3) := aeval v (dehomogenize i (rawSeedMatrix (57 : ℚ) a j))
  have hu (j) : algebraMap K L (u j) = aeval x (entry i a j) := by
    have he := congrArg (fun M => M a j) (map_rawSeedMatrix (algebraMap ℚ ℂ) (57 : ℚ))
    change map (algebraMap ℚ ℂ) (rawSeedMatrix 57 a j) =
      rawSeedMatrix ((algebraMap ℚ ℂ) 57) a j at he
    rw [map_ofNat] at he
    rw [entry, CycleQ2SeedConeSection.pointMatrixPolynomial_seed, ← he,
      ← map_dehomogenize, aeval_map_algebraMap, show x = algebraMap K L ∘ v from rfl,
      aeval_algebraMap_apply]
  let g := IsScalarTower.toAlgHom ℚ ℂ L
  have hi := ((g.algebraicIndependent_iff g.injective).mpr ht).extendScalars K
  have h : ∑ j, u j • (g ∘ t) j = 0 := by
    rw [row_expansion, map_sum] at hr
    simp only [map_mul, aeval_C] at hr
    simp only [Algebra.smul_def, hu, mul_comm (aeval x _)]
    exact hr
  apply hn
  rw [← hu, Fintype.linearIndependent_iff.mp hi.linearIndependent u h b, map_zero]

/-- Physical weight-two coordinate in the shifted affine coordinates. -/
def weightTwo (i : Fin 4) : ChartPolynomial ℂ := X none - linearCoordinate i 2 ^ 2

private theorem bad_point (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (i : Fin 4) (a b : Fin 3) (x : Option (Fin 3) → L)
    (hs : ∀ n, aeval x (dehomogenizedEquations seed i n) = 0)
    (hr : aeval x (row i t a) = 0) (hn : aeval x (entry i a b) ≠ 0)
    (h₃ : aeval x (linearCoordinate (S := ℂ) i 3) = 0)
    (hex : aeval x (linearCoordinate (S := ℂ) i 0) = 0 ∨ aeval x (weightTwo i) = 0) : False := by
  let y (j) := aeval x (linearCoordinate (S := ℂ) i j)
  let w := aeval x (weightTwo i)
  let u := algebraMap ℂ L Complex.I
  have hu : u ^ 2 = -1 := by unfold u; rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hH := hs 1
  change aeval x (dehomogenize i (pointEquationH seed)) = 0 at hH
  rw [literal_pointEquationH] at hH
  have hF := hs 0
  change aeval x (dehomogenize i (pointEquationF seed)) = 0 at hF
  rw [literal_pointEquationF, smoothF, map_add, map_mul, map_add, map_mul, hH, zero_mul,
    add_zero, CycleQ2IncidenceEquations.seedG, CycleQ2SegreSeed.seedG_expanded] at hF
  have h3 : y 3 = 0 := h₃
  have he (j : Fin 5) : aeval x (dehomogenize (S := ℂ) i (X j)) =
      ![y 0, y 1, y 2, y 3, w] j := by
    induction j using Fin.lastCases with
    | last => rw [dehomogenize_last]; rfl
    | cast j => rw [dehomogenize_castSucc]; fin_cases j <;> rfl
  simp [smoothH, smoothB, smoothA, algHom_C, he, h3] at hF hH
  obtain ⟨hy, hw'⟩ := exceptional_algebraic y w u i (by simp [y]) hu h3 hex hF hH
  apply not_algebraic t ht i a b x hr hn
  rintro (_ | j)
  · have heq : x none = w + y 2 ^ 2 := by simp [w, y, weightTwo]
    rw [heq]
    exact hw'.add ((hy 2).pow 2)
  · simpa [y] using hy (i.succAbove j)

attribute [local instance] CycleQ2RelativeCurveChartFiber.seedCurveChartCommRing

/-- On any seed chart, if X₃ vanishes then both X₀ and w are nonzero. -/
theorem seed_chart (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (i : Fin 4)
    (z : PrimeSpectrum (AffineCurveChart seed t i))
    (h₃ : polynomialMap t i (linearCoordinate i 3) ∈ z.asIdeal) :
    polynomialMap t i (linearCoordinate i 0) ∉ z.asIdeal ∧
      polynomialMap t i (weightTwo i) ∉ z.asIdeal := by
  obtain ⟨p, hp⟩ := exists_seedPivot_notMem t i z
  let : z.asIdeal.IsPrime := z.isPrime
  let L := Ideal.ResidueField (R := AffineCurveChart seed t i) z.asIdeal
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let φ : AffineCurveChart seed t i →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ _ _
  let x := polynomialPoint t i φ ∘ X
  have hz (f : ChartPolynomial ℂ) : aeval x f = 0 ↔ polynomialMap t i f ∈ z.asIdeal := by
    rw [show x = polynomialPoint t i φ ∘ X from rfl, ← aeval_unique, polynomialPoint_apply]
    exact Ideal.algebraMap_residueField_eq_zero
  rw [seedPivot, affineMatrixEntry_polynomial] at hp
  have hn : aeval x (entry i p.1 p.2) ≠ 0 := mt (hz _).mp hp
  have h := bad_point t ht i p.1 p.2 x (surface_aeval t i φ) (row_aeval t i φ p.1) hn ((hz _).mpr h₃)
  exact ⟨fun he => h (.inl ((hz _).mpr he)), fun he => h (.inr ((hz _).mpr he))⟩

open CycleQ2MarkedGradientCover (den)
open CycleQ2MarkedPivotAlgebra (pivotDerivative derivative_dehomogenize)
open CycleQ2LiteralAbelJacobiEquations (seedF)
open CycleQ2LiteralAbelJacobiContraction (toCurve)

private theorem derivative :
    pderiv (4 : Fin 5) (pointEquationF seed) = 3 * X 4 ^ 2 := by
  rw [literal_pointEquationF]
  simp [smoothF, smoothK, smoothH, smoothA, smoothB, CycleQ2IncidenceEquations.seedG,
    CycleQ2SegreSeed.seedG_expanded]

private theorem vertical :
    pivotDerivative 0 none (seedF 0) = 3 * weightTwo 0 ^ 2 := by
  rw [seedF, derivative_dehomogenize]
  change dehomogenize (S := ℂ) 0 (pderiv (4 : Fin 5) (pointEquationF seed)) = _
  rw [derivative, map_mul, map_ofNat, map_pow]
  exact congrArg (fun z : ChartPolynomial ℂ => 3 * z ^ 2) (dehomogenize_last 0)

/-- The last homogeneous partial is a unit at every seed point of
chart zero outside the X₃-open. -/
theorem seed_vertical (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (z : PrimeSpectrum (AffineCurveChart seed t 0))
    (h₃ : polynomialMap t 0 (linearCoordinate 0 3) ∈ z.asIdeal) :
    toCurve t 0 (den 0 none) ∉ z.asIdeal := by
  have hw := (seed_chart t ht 0 z h₃).2
  change polynomialMap t 0 (pivotDerivative 0 none (seedF 0)) ∉ z.asIdeal
  rw [vertical, map_mul, map_pow, map_ofNat, sq]
  refine z.isPrime.mul_notMem (z.asIdeal.notMem_of_isUnit ?_) (z.isPrime.mul_notMem hw hw)
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (3 : ℂ) ≠ 0)).map
    (algebraMap ℂ (AffineCurveChart seed t 0))

end CycleQ2IncidenceVertical
end

#print axioms CycleQ2IncidenceVertical.seed_chart
#print axioms CycleQ2IncidenceVertical.seed_vertical
