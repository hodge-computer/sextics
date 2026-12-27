import HodgeComputer.Constructions.ResidueCalculus.GenericIncidence
import HodgeComputer.Constructions.DoubleOctic.PoleReduction
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Weighted Taylor directions on the conic resolvent

This adapts the del Pezzo jet argument of `benediamond` in
`cyclic-triple-fano`, with OpenAI Codex assistance. Keep the coefficients
and y fixed. The moving coordinates x, z and t have weights 1, 2 and 3.
The perturbation has weight five so that multiplication by time keeps
the path at degree at most six.
-/

noncomputable section
namespace TripleDeckDP
open Polynomial ResidueCalculus

abbrev I := Fin 6

variable {R : Type*} [CommRing R]

def form (k : Fin 5 → R) (y x z t τ : R) : R :=
  x^6 + y^6 + z^3 + k 0 * (x*y^3*z + x*y*z^2 + x*z*t) + k 1*t^2 +
    (k 2*x^4 + k 3*x^2*y^2 + k 4*y^4)*z + τ*x^3*z

def da (k : Fin 5 → R) (y x z t τ : R) : R :=
  6*x^5 + k 0 * (y^3*z + y*z^2 + z*t) +
    (4*k 2*x^3 + 2*k 3*x*y^2)*z + 3*τ*x^2*z

def ds (k : Fin 5 → R) (y x z t τ : R) : R :=
  3*z^2 + k 0 * (x*y^3 + 2*x*y*z + x*t) +
    (k 2*x^4 + k 3*x^2*y^2 + k 4*y^4) + τ*x^3

def dz (k : Fin 5 → R) (_y x z t _τ : R) : R :=
  k 0*x*z + 2*k 1*t

theorem differentiate (D : Derivation ℤ R R) (k : Fin 5 → R) (y x z t τ : R)
    (hk : ∀ j, D (k j) = 0) (hy : D y = 0) :
    D (form k y x z t τ) = da k y x z t τ * D x +
      ds k y x z t τ * D z + dz k y x z t τ * D t + x^3*z * D τ := by
  simp only [form, da, ds, dz, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul, hk, hy]
  ring

def ca (v : Fin 3 → R) (u : I → R) : R[X] := C (v 0) + C (u 0)*X
def cs (v : Fin 3 → R) (u : I → R) : R[X] := C (v 1) + C (u 1)*X + C (u 2)*X^2
def cz (v : Fin 3 → R) (u : I → R) : R[X] :=
  C (v 2) + C (u 3)*X + C (u 4)*X^2 + C (u 5)*X^3

def path (k : Fin 5 → R) (y : R) (v : Fin 3 → R) (u : I → R) : R[X] :=
  form (fun j => C (k j)) (C y) (ca v u) (cs v u) (cz v u) X

def ga (k : Fin 5 → R) (y : R) (v : Fin 3 → R) (u : I → R) : R[X] :=
  da (fun j => C (k j)) (C y) (ca v u) (cs v u) (cz v u) X
def gs (k : Fin 5 → R) (y : R) (v : Fin 3 → R) (u : I → R) : R[X] :=
  ds (fun j => C (k j)) (C y) (ca v u) (cs v u) (cz v u) X
def gz (k : Fin 5 → R) (y : R) (v : Fin 3 → R) (u : I → R) : R[X] :=
  dz (fun j => C (k j)) (C y) (ca v u) (cs v u) (cz v u) X

def columns (A B Z : R[X]) : I → R[X] :=
  ![A*X, B*X, B*X^2, Z*X, Z*X^2, Z*X^3]

def jac (A B Z : R[X]) : Matrix I I R :=
  fun i j => (columns A B Z j).coeff (i.val+1)

def J (k : Fin 5 → R) (y : R) (v : Fin 3 → R) (u : I → R) : Matrix I I R :=
  jac (ga k y v u) (gs k y v u) (gz k y v u)

theorem degreeA (k : Fin 5 → R) (y : R) (v : Fin 3 → R) (u : I → R) :
    (ga k y v u).natDegree ≤ 5 := by
  unfold ga da ca cs cz
  compute_degree

theorem degreeS (k : Fin 5 → R) (y : R) (v : Fin 3 → R) (u : I → R) :
    (gs k y v u).natDegree ≤ 4 := by
  unfold gs ds ca cs cz
  compute_degree

theorem degreeZ (k : Fin 5 → R) (y : R) (v : Fin 3 → R) (u : I → R) :
    (gz k y v u).natDegree ≤ 3 := by
  unfold gz dz ca cs cz
  compute_degree

theorem first (k : Fin 5 → R) (y : R) (v : Fin 3 → R) (u : I → R) :
    (path k y v u).coeff 1 =
      da k y (v 0) (v 1) (v 2) 0 * u 0 + ds k y (v 0) (v 1) (v 2) 0 * u 1 +
      dz k y (v 0) (v 1) (v 2) 0 * u 3 + (v 0)^3*v 1 := by
  have hc (r : R) : timePolynomialDerivation (C r) = 0 := by simp
  have h := differentiate timePolynomialDerivation (fun j => C (k j))
    (C y) (ca v u) (cs v u) (cz v u) X (fun _ => hc _) (hc _)
  change timePolynomialDerivation (path k y v u) =
    ga k y v u * timePolynomialDerivation (ca v u) +
      gs k y v u * timePolynomialDerivation (cs v u) +
      gz k y v u * timePolynomialDerivation (cz v u) +
      (ca v u)^3 * cs v u * timePolynomialDerivation X at h
  have h' := congrArg (constantCoeff : R[X] →+* R) h
  change constantCoeff (timePolynomialDerivation (path k y v u)) = _ at h'
  rw [timePolynomialDerivation_apply, constantCoeff_apply, coeff_derivative] at h'
  simp only [ga, gs, gz, da, ds, dz, ca, cs, cz, timePolynomialDerivation_apply,
    derivative_mul, derivative_pow, derivative_C, derivative_X,
    map_add, map_mul, map_pow, map_ofNat, zero_mul, zero_add, mul_one] at h'
  simpa [da, ds, dz] using h'

theorem motion_poly (D : Derivation ℤ R R) (k : Fin 5 → R) (y : R)
    (v : Fin 3 → R) (u : I → R)
    (hk : ∀ j, D (k j) = 0) (hy : D y = 0) :
    coefficientPolynomialDerivation D (path k y v u) =
      (∑ j, columns (ga k y v u) (gs k y v u) (gz k y v u) j * C (D (u j))) +
      ga k y v u * C (D (v 0)) + gs k y v u * C (D (v 1)) + gz k y v u * C (D (v 2)) := by
  let d := coefficientPolynomialDerivation D
  have hdk (j : Fin 5) : d (C (k j)) = 0 := by simp [d, hk]
  have hdy : d (C y) = 0 := by simp [d, hy]
  have h := differentiate (coefficientPolynomialDerivation D) (fun j => C (k j))
    (C y) (ca v u) (cs v u) (cz v u) X hdk hdy
  change coefficientPolynomialDerivation D (path k y v u) =
    ga k y v u * d (ca v u) + gs k y v u * d (cs v u) +
      gz k y v u * d (cz v u) + (ca v u)^3 * cs v u * d X at h
  have hsum (A B Z : R[X]) :
      (∑ j, columns A B Z j * C (D (u j))) =
        ∑ j, columns A B Z j * C (![D (u 0), D (u 1), D (u 2), D (u 3), D (u 4), D (u 5)] j) := by
    apply Finset.sum_congr rfl
    intro j _
    fin_cases j <;> rfl
  rw [h, hsum]
  simp only [Fin.sum_univ_succ, columns, Matrix.cons_val_zero, Matrix.cons_val_succ, d,
    ca, cs, cz, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    coefficientPolynomialDerivation_C, coefficientPolynomialDerivation_X,
    map_add]
  ring

theorem motion_row (D : Derivation ℤ R R) (k : Fin 5 → R) (y : R)
    (v : Fin 3 → R) (u : I → R) (hk : ∀ j, D (k j) = 0) (hy : D y = 0) (i : I) :
    D ((path k y v u).coeff (i.val+1)) =
      (∑ j, J k y v u i j * D (u j)) +
      (ga k y v u).coeff (i.val+1) * D (v 0) + (gs k y v u).coeff (i.val+1) * D (v 1) +
      (gz k y v u).coeff (i.val+1) * D (v 2) := by
  rw [← coefficientPolynomialDerivation_coeff, motion_poly D k y v u hk hy]
  simp only [coeff_add, finsetSum_coeff, coeff_mul_C, J, jac]

end TripleDeckDP
