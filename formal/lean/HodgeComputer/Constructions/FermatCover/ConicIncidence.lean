import Mathlib.Algebra.Polynomial.Roots
import HodgeComputer.Constructions.FermatCover.ConicSeed
import HodgeComputer.Constructions.FermatCover.CurveFamily
import HodgeComputer.Constructions.FermatCover.CurveGradientBlocks
import HodgeComputer.Constructions.FermatCover.CurveJacobianScaling
import HodgeComputer.Constructions.FermatCover.Endpoint
import HodgeComputer.Constructions.FermatCover.FermatFields
import HodgeComputer.Constructions.ResidueCalculus.GenericIncidence

/-!
Nonsingularity of the conic Jacobian at any `ConicSeed c`, and nontriviality of
the Jacobian-localized incidence algebra over the Fermat endpoint coordinate ring.

Adapted from `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT
assistance) and `DiamondJM`'s paired-coupling specialization (with Claude Code
assistance).
-/

noncomputable section

namespace FermatCover.Jacobian

open FermatCover.Seed

theorem seed_relation {c : Coupling} (p : ConicSeed c) :
    ((p.r : ℂ) - 1) * (p.q ^ 2) ^ 2 = (p.r : ℂ) * ((p.r : ℂ) ^ 2 + (p.r : ℂ) - 1) := by
  have h1 : 1 - p.r ≠ 0 := sub_ne_zero.mpr p.r_ne_one.symm
  have h : (p.r - 1) * Seed.R p.r = p.r * (p.r ^ 2 + p.r - 1) := by
    unfold Seed.R
    field_simp
    ring
  have hc : ((p.r : ℂ) - 1) * (Seed.R p.r : ℂ) =
      (p.r : ℂ) * ((p.r : ℂ) ^ 2 + (p.r : ℂ) - 1) := by exact_mod_cast h
  rw [show (p.q ^ 2) ^ 2 = p.q ^ 4 by ring, p.q_power]
  exact hc

theorem seed_even_core {c : Coupling} (p : ConicSeed c) :
    Matrix.det (evenCore (p.r : ℂ) (p.q ^ 2)) ≠ 0 := by
  have hr : (p.r : ℂ) ≠ 0 := by exact_mod_cast p.r_ne_zero
  have hr1 : (p.r : ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr p.r_ne_one
  have hg : evenFactor (p.r : ℂ) ≠ 0 := by
    have h := p.gEven_ne_zero
    unfold Seed.gEven at h
    unfold evenFactor
    exact_mod_cast h
  exact even_core_nonsingular _ _ hr hr1 (pow_ne_zero 2 p.q_ne_zero) hg (seed_relation p)

theorem seed_odd_core {c : Coupling} (p : ConicSeed c) :
    Matrix.det (oddCore (p.r : ℂ) (p.q ^ 2)) ≠ 0 := by
  have hr : (p.r : ℂ) ≠ 0 := by exact_mod_cast p.r_ne_zero
  have hg : oddFactor (p.r : ℂ) ≠ 0 := by
    have h := p.gOdd_ne_zero
    unfold Seed.gOdd at h
    unfold oddFactor
    exact_mod_cast h
  exact odd_core_nonsingular _ _ hr hg (seed_relation p)

theorem seed_even_rows {c : Coupling} (p : ConicSeed c) (i : Fin 6) :
    evenRows (p.r : ℂ) (p.q ^ 2) i ≠ 0 := by
  have hr1 : (p.r : ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr p.r_ne_one
  fin_cases i <;> simp [evenRows, hr1, p.q_ne_zero]

theorem seed_odd_rows {c : Coupling} (p : ConicSeed c) (i : Fin 6) :
    oddRows (p.r : ℂ) (p.q ^ 2) i ≠ 0 := by
  have hr1 : (p.r : ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr p.r_ne_one
  fin_cases i <;> simp [oddRows, hr1, p.q_ne_zero]

theorem seed_even_block {c : Coupling} (p : ConicSeed c) :
    Matrix.det (evenBlock (p.r : ℂ) (p.q ^ 2)) ≠ 0 := by
  rw [evenBlock, Matrix.det_mul, Matrix.det_diagonal]
  apply mul_ne_zero _ (seed_even_core p)
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => seed_even_rows p i)

theorem seed_odd_block {c : Coupling} (p : ConicSeed c) :
    Matrix.det (oddBlock (p.r : ℂ) (p.q ^ 2)) ≠ 0 := by
  rw [oddBlock, Matrix.det_mul, Matrix.det_diagonal]
  apply mul_ne_zero _ (seed_odd_core p)
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => seed_odd_rows p i)

theorem seed_full_block {c : Coupling} (p : ConicSeed c) :
    Matrix.det (fullBlock (p.r : ℂ) (p.q ^ 2)) ≠ 0 := by
  rw [fullBlock, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero (seed_even_block p) (seed_odd_block p)

theorem seed_U {c : Coupling} (p : ConicSeed c) :
    (p.alpha * p.k) * p.q * ((p.r : ℂ) - 1) = 3 * (2 * (p.r : ℂ) - 1) := by
  have h : (p.alpha * p.k) * p.q = (Seed.a p.r : ℂ) := by
    unfold ConicSeed.alpha
    field_simp [p.q_ne_zero, p.k_ne_zero]
  rw [h]
  have h1 : 1 - p.r ≠ 0 := sub_ne_zero.mpr p.r_ne_one.symm
  have hr : Seed.a p.r * (p.r - 1) = 3 * (2 * p.r - 1) := by
    unfold Seed.a
    field_simp
    ring
  exact_mod_cast hr

theorem seed_V {c : Coupling} (p : ConicSeed c) :
    (p.second * p.k ^ 3) * p.q = 3 * (1 - 2 * (p.r : ℂ)) := by
  have h : (p.second * p.k ^ 3) * p.q = (Seed.b p.r : ℂ) := by
    rw [p.second_value]
    field_simp [p.q_ne_zero, p.k_ne_zero]
  rw [h]
  simp [Seed.b]

theorem seed_A {c : Coupling} (p : ConicSeed c) :
    ((p.r : ℂ) / p.q) * p.q = (p.r : ℂ) :=
  div_mul_cancel₀ _ p.q_ne_zero

theorem seed_Q {c : Coupling} (p : ConicSeed c) :
    ((p.r : ℂ) - 1) * p.q ^ 4 = (p.r : ℂ) * ((p.r : ℂ) ^ 2 + (p.r : ℂ) - 1) := by
  convert seed_relation p using 1
  ring

theorem seed_original_even {c : Coupling} (p : ConicSeed c) :
    Matrix.det (originalEven p.q (p.alpha * p.k) (p.second * p.k ^ 3) ((p.r : ℂ) / p.q)) ≠ 0 :=
  original_even_nonsingular _ _ _ _ _ (seed_U p) (seed_V p) (seed_A p) (seed_Q p)
    p.q_ne_zero (seed_even_block p)

theorem seed_original_odd {c : Coupling} (p : ConicSeed c) :
    Matrix.det (originalOdd p.q (p.alpha * p.k) (p.second * p.k ^ 3) ((p.r : ℂ) / p.q)) ≠ 0 :=
  original_odd_nonsingular _ _ _ _ _ (seed_U p) (seed_V p) (seed_A p) (seed_Q p)
    p.q_ne_zero (seed_odd_block p)

end FermatCover.Jacobian

namespace FermatCover.Conic

open ResidueCalculus FermatCover.Seed

def seedEndpoint : Fin 5 → ℂ := ![1, 0, 0, -1, 0]

def seedCoefficients {c : Coupling} (p : ConicSeed c) : Index → ℂ
  | Sum.inl i => ![0, 1, -p.q ^ 2, -1, (p.r : ℂ) / p.q, p.q] i
  | Sum.inr _ => 0

theorem seed_curve_values {c : Coupling} (p : ConicSeed c) :
    valueCurve p.k seedEndpoint (seedCoefficients p) =
      ![1, Polynomial.C p.k * Polynomial.X, Polynomial.X ^ 2,
        -(1 + Polynomial.C (p.q ^ 2) * Polynomial.X ^ 2 + Polynomial.X ^ 4),
        Polynomial.C ((p.r : ℂ) / p.q) * Polynomial.X + Polynomial.C p.q * Polynomial.X ^ 3] := by
  rw [valueCurve_explicit]
  funext i
  fin_cases i <;>
    simp [seedEndpoint, seedCoefficients, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem seed_system_zero {c : Coupling} (p : ConicSeed c) :
    H (Polynomial.C p.alpha) (Polynomial.C p.second)
      (valueCurve p.k seedEndpoint (seedCoefficients p)) = 0 := by
  apply Polynomial.funext
  intro t
  rw [seed_curve_values]
  simpa [H, Seed.evalH, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Polynomial.C_ofNat] using p.curve 1 t

theorem seed_equations {c : Coupling} (p : ConicSeed c) (i : Index) :
    coeffEval (seedCoefficients p) (equations p.alpha p.second p.k seedEndpoint i) = 0 := by
  rw [equations_eval, seed_system_zero]
  simp

theorem seed_gradient {c : Coupling} (p : ConicSeed c) (j : Index) :
    gradient (Polynomial.C p.alpha) (Polynomial.C p.second)
      (valueCurve p.k seedEndpoint (seedCoefficients p)) (coefficientCoordinate j) =
    sparseGradient p.q (p.alpha * p.k) (p.second * p.k ^ 3) ((p.r : ℂ) / p.q)
      (coefficientCoordinate j) := by
  rw [seed_curve_values]
  rcases j with j | j <;> fin_cases j <;>
    simp [gradient, sparseGradient, coefficientCoordinate,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Polynomial.C_ofNat] <;> ring

def seedJacobian {c : Coupling} (p : ConicSeed c) : Matrix Index Index ℂ :=
  fun i j => coeffEval (seedCoefficients p)
    (MvPolynomial.pderiv j (equations p.alpha p.second p.k seedEndpoint i))

theorem seedJacobian_entries {c : Coupling} (p : ConicSeed c) (i j : Index) :
    seedJacobian p i j =
      (sparseGradient p.q (p.alpha * p.k) (p.second * p.k ^ 3) ((p.r : ℂ) / p.q)
        (coefficientCoordinate j) * Polynomial.X ^ coefficientDegree j).coeff
          (equationDegree i) := by
  rw [seedJacobian, equations_pderiv_eval, seed_gradient]

theorem seedJacobian_blocks {c : Coupling} (p : ConicSeed c) :
    seedJacobian p = Matrix.fromBlocks
      (Jacobian.originalEven p.q (p.alpha * p.k) (p.second * p.k ^ 3) ((p.r : ℂ) / p.q))
      0 0
      (Jacobian.originalOdd p.q (p.alpha * p.k) (p.second * p.k ^ 3) ((p.r : ℂ) / p.q)) := by
  rw [← gradientCoefficientMatrix_blocks]
  ext i j
  exact seedJacobian_entries p i j

theorem seedJacobian_nonsingular {c : Coupling} (p : ConicSeed c) :
    Matrix.det (seedJacobian p) ≠ 0 := by
  rw [seedJacobian_blocks, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero (Jacobian.seed_original_even p) (Jacobian.seed_original_odd p)

section FermatIncidence

abbrev FermatCurveBase := FermatBaseRing ℂ
abbrev FermatEndpointRing := EndpointRing FermatCurveBase

def fermatEndpoint : Fin 5 → FermatEndpointRing :=
  ![endpointRoot, 0, endpointParameter 0, endpointParameter 1, endpointParameter 2]

def fermatAlpha : FermatEndpointRing :=
  algebraMap FermatCurveBase FermatEndpointRing baseAlpha

def fermatBeta : FermatEndpointRing :=
  algebraMap FermatCurveBase FermatEndpointRing baseBeta

def fermatSecond (c : Coupling) : FermatEndpointRing :=
  algebraMap FermatCurveBase FermatEndpointRing (baseSecond c)

def fermatK {c : Coupling} (p : ConicSeed c) : FermatEndpointRing :=
  algebraMap ℂ FermatEndpointRing p.k

def fermatEquations {c : Coupling} (p : ConicSeed c) : Index → Coeff FermatEndpointRing :=
  equations fermatAlpha (fermatSecond c) (fermatK p) fermatEndpoint

def fermatSeedEval {c : Coupling} (p : ConicSeed c) : FermatEndpointRing →+* ℂ :=
  (baseEval p.alpha p.baseBeta p.alpha_base_relation).comp endpointSeedEval

@[simp] theorem endpointSeedEval_coefficient {R : Type*} [CommRing R] (r : R) :
    endpointSeedEval (algebraMap R (EndpointRing R) r) = r := by
  change endpointSeedEval (AdjoinRoot.of _ (MvPolynomial.C r)) = r
  simp [endpointSeedEval]

@[simp] theorem fermatSeedEval_alpha {c : Coupling} (p : ConicSeed c) :
    fermatSeedEval p fermatAlpha = p.alpha := by
  simp [fermatSeedEval, fermatAlpha]

@[simp] theorem fermatSeedEval_beta {c : Coupling} (p : ConicSeed c) :
    fermatSeedEval p fermatBeta = p.baseBeta := by
  simp [fermatSeedEval, fermatBeta]

@[simp] theorem fermatSeedEval_second {c : Coupling} (p : ConicSeed c) :
    fermatSeedEval p (fermatSecond c) = p.second := by
  cases c <;> simp [fermatSecond, baseSecond, ConicSeed.second, fermatSeedEval]

@[simp] theorem fermatSeedEval_k {c : Coupling} (p : ConicSeed c) :
    fermatSeedEval p (fermatK p) = p.k := by
  unfold fermatK
  rw [IsScalarTower.algebraMap_apply ℂ FermatCurveBase FermatEndpointRing]
  simp [fermatSeedEval]

theorem fermatK_ne_zero {c : Coupling} (p : ConicSeed c) : fermatK p ≠ 0 := by
  intro h
  have hh := congrArg (fermatSeedEval p) h
  rw [fermatSeedEval_k, map_zero] at hh
  exact p.k_ne_zero hh

@[simp] theorem fermatEndpoint_middle : fermatEndpoint 1 = 0 := rfl

theorem fermatSeedEval_endpoint {c : Coupling} (p : ConicSeed c) :
    (fun i => fermatSeedEval p (fermatEndpoint i)) = seedEndpoint := by
  funext i
  fin_cases i <;>
    simp [fermatSeedEval, fermatEndpoint, seedEndpoint,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

theorem fermat_endpoint_equation (c : Coupling) :
    H fermatAlpha (fermatSecond c) fermatEndpoint = 0 := by
  simpa [H, fermatEndpoint] using (endpoint_relation (R := FermatCurveBase))

theorem fermatEquations_seed_eval {c : Coupling} (p : ConicSeed c) (i : Index) :
    MvPolynomial.eval₂Hom (fermatSeedEval p) (seedCoefficients p) (fermatEquations p i) = 0 := by
  rw [fermatEquations, equations_eval₂, fermatSeedEval_alpha, fermatSeedEval_second,
    fermatSeedEval_k, fermatSeedEval_endpoint, seed_system_zero]
  simp

theorem fermatEquations_seed_pderiv {c : Coupling} (p : ConicSeed c) (i j : Index) :
    MvPolynomial.eval₂Hom (fermatSeedEval p) (seedCoefficients p)
      (MvPolynomial.pderiv j (fermatEquations p i)) = seedJacobian p i j := by
  rw [fermatEquations, equations_pderiv_eval₂, fermatSeedEval_alpha,
    fermatSeedEval_second, fermatSeedEval_k, fermatSeedEval_endpoint,
    seed_gradient]
  exact (seedJacobian_entries p i j).symm

/-- The nonsingular conic gives a point of the Jacobian-localized incidence algebra. -/
theorem fermat_incidence_nontrivial {c : Coupling} (p : ConicSeed c) :
    Nontrivial (Localization.Away (squareSystemJacobian (fermatEquations p))) := by
  let : Algebra FermatEndpointRing ℂ := (fermatSeedEval p).toAlgebra
  have hx (i : Index) :
      MvPolynomial.aeval (seedCoefficients p) (fermatEquations p i) = 0 :=
    fermatEquations_seed_eval p i
  have hm : (fun i j => MvPolynomial.aeval (seedCoefficients p)
      (MvPolynomial.pderiv i (fermatEquations p j))) = (seedJacobian p).transpose := by
    funext i j
    exact fermatEquations_seed_pderiv p j i
  apply square_system_jacobian_nontrivial (fermatEquations p) (seedCoefficients p) hx
  rw [hm, Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr (seedJacobian_nonsingular p)

end FermatIncidence

end FermatCover.Conic
end
