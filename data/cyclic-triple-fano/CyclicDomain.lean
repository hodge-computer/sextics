import HodgeComputer.Constructions.ResidueCalculus.HypersurfaceDomain
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
namespace CyclicTriple
open Polynomial

variable {R : Type*} [CommRing R]

/-- Monic presentation, in order Y0,Y1,X0,X1,Y2,Z (or X2). -/
def polynomial (k : R) (n m : ℕ) : (MvPolynomial (Fin 5) R)[X] :=
  X^6 + (C (MvPolynomial.C k * (MvPolynomial.X 1^3*MvPolynomial.X 2*MvPolynomial.X 0 +
    MvPolynomial.X 1^2*MvPolynomial.X 0*MvPolynomial.X 3^2 +
    MvPolynomial.X 2*MvPolynomial.X 4^m*MvPolynomial.X 0))*X +
    C (MvPolynomial.X 0^6 + MvPolynomial.X 1^6 + MvPolynomial.X 2^6 +
      MvPolynomial.X 3^6 + MvPolynomial.X 4^n + MvPolynomial.C k *
      (MvPolynomial.X 1^3*MvPolynomial.X 4^m +
       MvPolynomial.X 1*MvPolynomial.X 2*MvPolynomial.X 0^3*MvPolynomial.X 3 +
       MvPolynomial.X 1*MvPolynomial.X 4^m*MvPolynomial.X 0*MvPolynomial.X 3)))

theorem polynomial_monic (k : R) (n m : ℕ) : (polynomial k n m).Monic := by
  apply monic_X_pow_add
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by decide)
  · exact lt_of_le_of_lt degree_C_le (by decide)

def specialization (eta : R) : MvPolynomial (Fin 5) R →+* R[X] :=
  MvPolynomial.eval₂Hom C ![0, 0, X+1, 0, C eta]

theorem polynomial_specialization (k eta : R) (n m : ℕ) (heta : eta^n = -1) :
    (polynomial k n m).map (specialization eta) =
      (X : (R[X])[X])^6 + C ((X+1)^6 - 1) := by
  simp [polynomial, specialization, ← map_pow, heta, sub_eq_add_neg]

theorem polynomial_irreducible [IsDomain R] [CharZero R]
    (k eta : R) (n m : ℕ) (heta : eta^n = -1) :
    Irreducible (polynomial k n m) := by
  apply (polynomial_monic k n m).irreducible_of_irreducible_map (specialization eta)
  rw [polynomial_specialization k eta n m heta]
  exact ResidueCalculus.irreducible_power_add_constant ((X+1)^6 - 1 : R[X])
    (by simp [coeff_X_add_one_pow]) (by norm_num [coeff_X_add_one_pow, coeff_one])
    6 (by decide)

/-- Coordinate order is Y0,Y1,X0,X1,Y2,Z (or X2). -/
def hypersurface (k : R) (n m : ℕ) : MvPolynomial (Fin 6) R :=
  MvPolynomial.X 0^6 + MvPolynomial.X 1^6 + MvPolynomial.X 2^6 +
  MvPolynomial.X 3^6 + MvPolynomial.X 4^6 + MvPolynomial.X 5^n +
  MvPolynomial.C k *
    (MvPolynomial.X 2^3*MvPolynomial.X 3*MvPolynomial.X 0*MvPolynomial.X 1 +
     MvPolynomial.X 2^3*MvPolynomial.X 5^m +
     MvPolynomial.X 2^2*MvPolynomial.X 0*MvPolynomial.X 1*MvPolynomial.X 4^2 +
     MvPolynomial.X 2*MvPolynomial.X 3*MvPolynomial.X 1^3*MvPolynomial.X 4 +
     MvPolynomial.X 2*MvPolynomial.X 5^m*MvPolynomial.X 1*MvPolynomial.X 4 +
     MvPolynomial.X 3*MvPolynomial.X 5^m*MvPolynomial.X 0*MvPolynomial.X 1)

theorem hypersurface_univariate (k : R) (n m : ℕ) :
    MvPolynomial.finSuccEquiv R 5 (hypersurface k n m) = polynomial k n m := by
  have he : (Fin.cases (X : (MvPolynomial (Fin 5) R)[X]) (fun j => C (MvPolynomial.X j))) =
      ![X, C (MvPolynomial.X 0), C (MvPolynomial.X 1),
        C (MvPolynomial.X 2), C (MvPolynomial.X 3), C (MvPolynomial.X 4)] := by
    funext i
    fin_cases i <;> rfl
  simp [hypersurface, polynomial, MvPolynomial.finSuccEquiv_apply, he]
  ring

theorem hypersurface_irreducible [IsDomain R] [CharZero R]
    (k eta : R) (n m : ℕ) (heta : eta^n = -1) :
    Irreducible (hypersurface k n m) := by
  apply (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv R 5)).mp
  rw [hypersurface_univariate]
  exact polynomial_irreducible k eta n m heta

theorem physical_irreducible (k : ℂ) : Irreducible (hypersurface k 6 3) := by
  apply hypersurface_irreducible k Complex.I 6 3
  rw [show (6 : ℕ) = 2*3 by decide, pow_mul, Complex.I_sq]
  norm_num

end CyclicTriple
