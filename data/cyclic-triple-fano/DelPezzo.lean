import HodgeComputer.Constructions.ResidueCalculus.GenericIncidence
import HodgeComputer.Constructions.DoubleOctic.PoleReduction
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Weighted Taylor directions on the degree-one del Pezzo quotient

The ambient coordinates are ordered Y₀,Y₁,X₀,X₁,Y₂,X₂.
Keep X₁ fixed and vary X₀, the squared Y-scale and X₂³ by jets
of orders one, two and three. The linear perturbation has zero
weight for simultaneous radial rescaling of Y and inverse rescaling
of its squared scale.

Prepared with OpenAI Codex assistance, using the normalized trace
construction of fqlx and the cyclic quotient of rbajaj5.
-/

noncomputable section
namespace CyclicTriple.Directions
open Polynomial ResidueCalculus

abbrev I := Fin 6
abbrev Aux := MvPolynomial I ℂ
abbrev Base := MvPolynomial I Aux
abbrev K := FractionRing Base
def coupling : Base := MvPolynomial.C (MvPolynomial.C (5/7 : ℂ))
def param (i : I) : Base := if i = 0 then 0 else MvPolynomial.C (MvPolynomial.X i)

variable {R S : Type*} [CommRing R] [CommRing S]

def form (k : R) (x : I → R) (a s z t : R) : R :=
  z^2 + k*(a^3 + (a*x 1*x 4 + x 3*x 0*x 1)*s)*z +
  (a^6 + x 3^6 + (x 0^6 + x 1^6 + x 4^6)*s^3 +
    k*(a^3*x 3*x 0*x 1*s + (a^2*x 0*x 1*x 4^2 + a*x 3*x 1^3*x 4)*s^2)) +
  t*x 0^4*a*s^2

def da (k : R) (x : I → R) (a s z t : R) : R :=
  k*(3*a^2 + x 1*x 4*s)*z + 6*a^5 +
  k*(3*a^2*x 3*x 0*x 1*s + (2*a*x 0*x 1*x 4^2 + x 3*x 1^3*x 4)*s^2) +
  t*x 0^4*s^2

def ds (k : R) (x : I → R) (a s z t : R) : R :=
  k*(a*x 1*x 4 + x 3*x 0*x 1)*z +
  3*(x 0^6 + x 1^6 + x 4^6)*s^2 +
  k*(a^3*x 3*x 0*x 1 + (a^2*x 0*x 1*x 4^2 + a*x 3*x 1^3*x 4)*2*s) +
  2*t*x 0^4*a*s

def dz (k : R) (x : I → R) (a s z _t : R) : R :=
  2*z + k*(a^3 + (a*x 1*x 4 + x 3*x 0*x 1)*s)

theorem differentiate (D : Derivation ℤ R R) (k : R) (x : I → R) (a s z t e : R)
    (hk : D k = 0) (hx : D (x 0) = e*x 0) (hy : D (x 1) = e*x 1)
    (hb : D (x 3) = 0) (hz : D (x 4) = e*x 4) :
    D (form k x a s z t) = da k x a s z t * D a +
      ds k x a s z t * (D s + 2*e*s) + dz k x a s z t * D z +
      x 0^4*a*s^2 * D t := by
  simp only [form, da, ds, dz, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul, hk, hx, hy, hb, hz]
  ring

def ca (x u : I → R) : R[X] := C (x 2) + C (u 0)*X
def cs (u : I → R) : R[X] := 1 + C (u 1)*X + C (u 2)*X^2
def cz (x u : I → R) : R[X] := C (x 5)^3 + C (u 3)*X + C (u 4)*X^2 + C (u 5)*X^3

def path (k : R) (x u : I → R) : R[X] :=
  form (C k) (fun i => C (x i)) (ca x u) (cs u) (cz x u) X

def ga (k : R) (x u : I → R) : R[X] :=
  da (C k) (fun i => C (x i)) (ca x u) (cs u) (cz x u) X
def gs (k : R) (x u : I → R) : R[X] :=
  ds (C k) (fun i => C (x i)) (ca x u) (cs u) (cz x u) X
def gz (k : R) (x u : I → R) : R[X] :=
  dz (C k) (fun i => C (x i)) (ca x u) (cs u) (cz x u) X

def columns (A B Z : R[X]) : I → R[X] :=
  ![A*X, B*X, B*X^2, Z*X, Z*X^2, Z*X^3]

def jac (A B Z : R[X]) : Matrix I I R :=
  fun i j => (columns A B Z j).coeff (i.val+1)

def J (k : R) (x u : I → R) : Matrix I I R :=
  jac (ga k x u) (gs k x u) (gz k x u)

theorem degreeA (k : R) (x u : I → R) : (ga k x u).natDegree ≤ 5 := by
  unfold ga da ca cs cz
  compute_degree

theorem degreeS (k : R) (x u : I → R) : (gs k x u).natDegree ≤ 4 := by
  unfold gs ds ca cs cz
  compute_degree

theorem degreeZ (k : R) (x u : I → R) : (gz k x u).natDegree ≤ 3 := by
  unfold gz dz ca cs cz
  compute_degree

theorem first (k : R) (x u : I → R) :
    (path k x u).coeff 1 = da k x (x 2) 1 (x 5^3) 0 * u 0 +
      ds k x (x 2) 1 (x 5^3) 0 * u 1 + dz k x (x 2) 1 (x 5^3) 0 * u 3 +
      x 0^4*x 2 := by
  have hc (r : R) : timePolynomialDerivation (C r) = 0 := by simp
  have h := differentiate timePolynomialDerivation (C k) (fun i => C (x i))
    (ca x u) (cs u) (cz x u) X 0 (hc _) ((hc _).trans (zero_mul _).symm)
    ((hc _).trans (zero_mul _).symm) (hc _) ((hc _).trans (zero_mul _).symm)
  change timePolynomialDerivation (path k x u) =
    ga k x u * timePolynomialDerivation (ca x u) +
      gs k x u * (timePolynomialDerivation (cs u) + 2*0*cs u) +
      gz k x u * timePolynomialDerivation (cz x u) +
      C (x 0)^4 * ca x u * cs u^2 * timePolynomialDerivation X at h
  have h' := congrArg (constantCoeff : R[X] →+* R) h
  change constantCoeff (timePolynomialDerivation (path k x u)) = _ at h'
  rw [timePolynomialDerivation_apply, constantCoeff_apply, coeff_derivative] at h'
  simp only [ga, gs, gz, da, ds, dz, ca, cs, cz, timePolynomialDerivation_apply,
    derivative_mul, derivative_pow, derivative_C, derivative_X, derivative_one,
    map_add, map_one, map_mul, map_pow, map_ofNat,
    zero_mul, mul_zero, zero_add, add_zero, mul_one] at h'
  simpa [da, ds, dz] using h'

def motion (D : Derivation ℤ R R) (u : I → R) (e : R) : I → R :=
  ![D (u 0), D (u 1) + 2*e*u 1, D (u 2) + 2*e*u 2,
    D (u 3), D (u 4), D (u 5)]

theorem motion_poly (D : Derivation ℤ R R) (k : R) (x u : I → R) (e : R)
    (hk : D k = 0) (hx : D (x 0) = e*x 0) (hy : D (x 1) = e*x 1)
    (hb : D (x 3) = 0) (hz : D (x 4) = e*x 4) :
    coefficientPolynomialDerivation D (path k x u) =
      (∑ j, columns (ga k x u) (gs k x u) (gz k x u) j * C (motion D u e j)) +
      ga k x u * C (D (x 2)) + gs k x u * C (2*e) + gz k x u * C (3*x 5^2*D (x 5)) := by
  let d := coefficientPolynomialDerivation D
  have hdk : d (C k) = 0 := by simp [d, hk]
  have hdx : d (C (x 0)) = C e * C (x 0) := by simp [d, hx]
  have hdy : d (C (x 1)) = C e * C (x 1) := by simp [d, hy]
  have hdb : d (C (x 3)) = 0 := by simp [d, hb]
  have hdz : d (C (x 4)) = C e * C (x 4) := by simp [d, hz]
  have h := differentiate (coefficientPolynomialDerivation D) (C k) (fun i => C (x i))
    (ca x u) (cs u) (cz x u) X (C e) hdk hdx hdy hdb hdz
  change coefficientPolynomialDerivation D (path k x u) =
    ga k x u * d (ca x u) + gs k x u * (d (cs u) + 2*C e*cs u) +
      gz k x u * d (cz x u) + C (x 0)^4 * ca x u * cs u^2 * d X at h
  rw [h]
  simp only [Fin.sum_univ_succ, columns, motion, Matrix.cons_val_zero, Matrix.cons_val_succ, d,
    ca, cs, cz, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    coefficientPolynomialDerivation_C, coefficientPolynomialDerivation_X,
    Derivation.map_one_eq_zero, map_add, map_mul, map_pow, map_ofNat]
  ring

theorem motion_row (D : Derivation ℤ R R) (k : R) (x u : I → R) (e : R)
    (hk : D k = 0) (hx : D (x 0) = e*x 0) (hy : D (x 1) = e*x 1)
    (hb : D (x 3) = 0) (hz : D (x 4) = e*x 4) (i : I) :
    D ((path k x u).coeff (i.val+1)) = (∑ j, J k x u i j * motion D u e j) +
      (ga k x u).coeff (i.val+1) * D (x 2) + (gs k x u).coeff (i.val+1) * (2*e) +
      (gz k x u).coeff (i.val+1) * (3*x 5^2*D (x 5)) := by
  rw [← coefficientPolynomialDerivation_coeff, motion_poly D k x u e hk hx hy hb hz]
  simp only [coeff_add, finsetSum_coeff, coeff_mul_C, J, jac]

end CyclicTriple.Directions
