import Proposal.SeedForm
import HodgeComputer.Constructions.ResidueCalculus.GenericIncidence

/-!
# An étale seed for the physical weighted Weierstrass pencil

Use increments around the integral lift of the finite-field path. Only
the anchored coefficient of m is nonzero at the test point. The parameters are increments in
p(0), q(0), X(0), v, the level and the deformation, in that order. Keep m(0) = 3.
-/

noncomputable section
namespace CycleWeierstrass

open Polynomial ResidueCalculus Term
open PolynomialEncoding.PolyOps

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev Base := MvPolynomial (Fin 6) ℤ
abbrev System := MvPolynomial I Base

/-- Lift each residue by its least nonnegative integer. -/
def liftSeed (k : Fin 5) : Polynomial System :=
  evalUPoly ((seedTable k).map (fun c => (c.val : System)))

def parameter (j : Fin 6) : System := MvPolynomial.C (MvPolynomial.X j)
def vParam : System := 1 + parameter 3
def level : System := parameter 4
def hParam : System := parameter 5

def displacement : Fin 5 → System := ![parameter 0, parameter 1, 0, parameter 2, 0]

def anchor (j : I) : ℕ := if j = 4 then 3 else 0
def seed (j : I) : K := anchor j
def increment (j : I) : System := MvPolynomial.X j - (anchor j : System)

def path (k : Fin 5) : Polynomial System :=
  liftSeed k + C (displacement k) +
    ∑ j : I, if k = slot j then C (increment j) * X^offset j else 0

def equations (i : I) : System := (value (C vParam) (C hParam) path model - C (20736 * level)).coeff i.val

def baseTest : Base →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) 0
def test : System →+* K := MvPolynomial.eval₂Hom baseTest seed

private theorem liftSeed_map (k : Fin 5) :
    (liftSeed k).map test = seedCurve k := by
  unfold liftSeed seedCurve
  induction seedTable k with
  | nil => simp [evalUPoly]
  | cons c tl ih =>
    simp only [List.map_cons, evalUPoly, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, ih]
    simp

private theorem test_parameter (j : Fin 6) : test (parameter j) = 0 := by
  simp [parameter, test, baseTest]

private theorem vParam_test : test vParam = 1 := by
  rw [vParam, map_add, map_one, test_parameter, add_zero]

private theorem test_variable (j : I) : test (increment j) = 0 := by
  simp [test, increment, seed]

theorem path_test (k : Fin 5) : (path k).map test = seedCurve k := by
  have hd : test (displacement k) = 0 := by
    fin_cases k <;> simp [displacement, test_parameter]
  simp [path, liftSeed_map, hd, Polynomial.map_sum, apply_ite, test_variable]

theorem test_value (a : Term) :
    (value (C vParam) (C hParam) path a).map test = value (C (1 : K)) 0 seedCurve a := by
  have h := value_map (Polynomial.mapRingHom test) (C vParam) (C hParam) path a
  change (value (C vParam) (C hParam) path a).map test =
    value ((C vParam).map test) ((C hParam).map test) (fun k => (path k).map test) a at h
  simpa only [map_C, vParam_test, hParam, test_parameter, map_zero, path_test] using h

theorem test_equations (i : I) : test (equations i) = 0 := by
  rw [equations, ← coeff_map, Polynomial.map_sub, test_value, seed_incidence, map_C]
  simp [level, test_parameter]

def onPath (j : I) := coefficientPolynomialDerivation (integerPartial (R := Base) j)

private theorem onPath_C (j : I) (a : System) :
    onPath j (C a) = C (integerPartial j a) :=
  coefficientPolynomialDerivation_C (integerPartial (R := Base) j) a

private theorem onPath_X (j : I) : onPath j X = 0 :=
  coefficientPolynomialDerivation_X (integerPartial (R := Base) j)

private theorem onPath_lift (j : I) (k : Fin 5) : onPath j (liftSeed k) = 0 := by
  unfold liftSeed
  induction seedTable k with
  | nil => simp [evalUPoly]
  | cons c tl ih =>
    simp only [List.map_cons, evalUPoly, map_add, onPath_C,
      Derivation.leibniz, onPath_X, ih, smul_eq_mul,
      Derivation.map_natCast, map_zero, mul_zero, add_zero]

private theorem onPath_value (j : I) (k : Fin 5) :
    onPath j (path k) = if k = slot j then X^offset j else 0 := by
  have hd : integerPartial j (displacement k) = 0 := by
    fin_cases k <;> simp [displacement, parameter]
  have hu (i : I) : integerPartial (R := Base) j (increment i) =
      if i = j then 1 else 0 := by simp [increment, Pi.single_apply]
  have h (i : I) :
      onPath j (if k = slot i then C (increment i) * X^offset i else 0) =
        if i = j then (if k = slot j then X^offset j else 0) else 0 := by
    by_cases hij : i = j
    · subst i
      by_cases hk : k = slot j <;>
        simp only [hk, ↓reduceIte, Derivation.leibniz, Derivation.leibniz_pow,
          smul_eq_mul, onPath_C, hu, onPath_X, smul_zero,
          mul_zero, mul_one, zero_add, map_one, map_zero]
    · by_cases hk : k = slot i <;>
        simp only [hk, hij, ↓reduceIte, Derivation.leibniz, Derivation.leibniz_pow,
          smul_eq_mul, onPath_C, hu, onPath_X, smul_zero,
          mul_zero, add_zero, map_zero]
  rw [path, map_add, map_add, onPath_lift, map_sum]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add]
  rw [onPath_C, hd, map_zero, zero_add]

theorem partial_equations (i j : I) :
    MvPolynomial.pderiv j (equations i) =
      (value (C vParam) (C hParam) path (partialAt (slot j) model) * X^offset j).coeff i.val := by
  have hv : onPath j (C vParam) = 0 := by rw [onPath_C]; simp [vParam, parameter]
  have hh : onPath j (C hParam) = 0 := by rw [onPath_C]; simp [hParam, parameter]
  have hl : onPath j (C (20736 * level)) = 0 := by
    rw [onPath_C, show (20736 : System) = MvPolynomial.C (20736 : Base) by simp [map_ofNat], level, parameter,
      ← map_mul, integerPartial_C, map_zero]
  have h := value_deriv (onPath j) (C vParam) (C hParam) path (slot j) (X^offset j)
    hv hh (onPath_value j) model
  change (onPath j (value (C vParam) (C hParam) path model - C (20736 * level))).coeff i.val = _
  rw [map_sub, hl, sub_zero]
  exact congrArg (fun p : Polynomial System => p.coeff i.val) h

theorem jacobian_binding (i j : I) :
    test (MvPolynomial.pderiv j (equations i)) = jacobian i j := by
  rw [partial_equations, ← coeff_map, Polynomial.map_mul, test_value, seed_gradient,
    Polynomial.map_pow, Polynomial.map_X, coeff_mul_X_pow', evalUPoly_coeff]
  rfl

theorem test_jacobian :
    IsUnit (Matrix.det (fun i j => test (MvPolynomial.pderiv i (equations j)))) := by
  have h : (fun i j => test (MvPolynomial.pderiv i (equations j))) = jacobian.transpose := by
    funext i j
    exact jacobian_binding j i
  rw [h, Matrix.det_transpose]
  exact unit_det

theorem nonempty_seed : Nontrivial (SquareEtaleRing equations) := by
  let : Algebra Base K := baseTest.toAlgebra
  exact square_system_jacobian_nontrivial equations seed test_equations test_jacobian

end CycleWeierstrass
