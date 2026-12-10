import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeComputer.Constructions.ResidueCalculus.HypersurfaceDomain

/-!
Base hypersurface equations, Fermat curve, weighted quotient, and coupling-parameterized
physical sextic for the Fermat-cover construction.

The two supported couplings are:
- `Coupling.split`: `X₁³ X₂ Y₁ Y₂`, corresponding to `(α, β)` on the weighted quotient;
- `Coupling.paired`: `X₁³ X₂ Y₀ Y₁`, corresponding to `(α, α)` on the weighted quotient.

Adapted from `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT assistance)
and `DiamondJM`'s paired-coupling specialization (with Claude Code assistance).
-/

noncomputable section

namespace FermatCover

open Polynomial ResidueCalculus

/-- Selects the second coupling monomial of the physical sextic and the corresponding
second coupling parameter on the weighted quotient. -/
inductive Coupling
  | split
  | paired
  deriving DecidableEq, Repr

/-- The second coupling parameter `(α, β) ↦ β` for `.split` and `(α, β) ↦ α` for `.paired`. -/
def Coupling.secondFactor {R : Type*} (c : Coupling) (a b : R) : R :=
  match c with
  | .split => b
  | .paired => a

@[simp] theorem Coupling.secondFactor_split {R : Type*} (a b : R) :
    Coupling.split.secondFactor a b = b := rfl

@[simp] theorem Coupling.secondFactor_paired {R : Type*} (a b : R) :
    Coupling.paired.secondFactor a b = a := rfl

theorem Coupling.map_secondFactor {R S : Type*} (f : R → S) (c : Coupling) (a b : R) :
    f (c.secondFactor a b) = c.secondFactor (f a) (f b) := by
  cases c <;> rfl

section QuotientHypersurface

variable {R : Type*} [CommRing R]

/-- The weighted quotient equation, viewed as a monic polynomial in `X0`.
The four coefficient variables are `X1`, `X2`, `S`, and `P`, in this order. -/
def quotientPolynomial (alpha beta : R) : (MvPolynomial (Fin 4) R)[X] :=
  X^6 + (C (MvPolynomial.C alpha * MvPolynomial.X 0 * MvPolynomial.X 3) * X^3 +
    C (MvPolynomial.X 0^6 + MvPolynomial.X 1^6 +
      MvPolynomial.C beta * MvPolynomial.X 0^3 * MvPolynomial.X 1 * MvPolynomial.X 3 +
      MvPolynomial.X 2^3 - 3 * MvPolynomial.X 2 * MvPolynomial.X 3^2))

theorem quotientPolynomial_monic (alpha beta : R) :
    (quotientPolynomial alpha beta).Monic := by
  apply monic_X_pow_add
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 3 _) (by decide)
  · exact lt_of_le_of_lt degree_C_le (by decide)

/-- This specialization fixes `S`, sets `X1=X2=0`, and sets `P=1`. -/
def quotientSpecialization : MvPolynomial (Fin 4) R →+* R[X] :=
  MvPolynomial.eval₂Hom C ![0, 0, X, 1]

theorem quotientPolynomial_specialization (alpha beta : R) :
    (quotientPolynomial alpha beta).map quotientSpecialization =
      (X : (R[X])[X])^6 + C (X^3 - 3*X) := by
  simp [quotientPolynomial, quotientSpecialization]

theorem quotientPolynomial_irreducible [IsDomain R] [CharZero R]
    (alpha beta : R) : Irreducible (quotientPolynomial alpha beta) := by
  apply (quotientPolynomial_monic alpha beta).irreducible_of_irreducible_map
    quotientSpecialization
  rw [quotientPolynomial_specialization]
  exact irreducible_power_add_constant (X^3 - 3*X : R[X])
    (by simp) (by norm_num) 6 (by decide)

theorem quotientPolynomial_map {T : Type*} [CommRing T]
    (φ : R →+* T) (alpha beta : R) :
    (quotientPolynomial alpha beta).map (MvPolynomial.map φ) =
      quotientPolynomial (φ alpha) (φ beta) := by
  simp [quotientPolynomial]

/-- The affine weighted quotient is integral over every characteristic-zero
coefficient domain, including the coordinate domain of the Fermat base curve.
Unique factorization is used only after passing to the coefficient fraction
field; monicity descends domainhood back to the original coefficient ring. -/
theorem quotient_adjoinRoot_isDomain [IsDomain R] [CharZero R]
    (alpha beta : R) : IsDomain (AdjoinRoot (quotientPolynomial alpha beta)) := by
  let φ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have hmap : IsDomain (AdjoinRoot
      ((quotientPolynomial alpha beta).map (MvPolynomial.map φ))) := by
    rw [quotientPolynomial_map]
    exact AdjoinRoot.isDomain_of_prime
      (quotientPolynomial_irreducible (φ alpha) (φ beta)).prime
  let := hmap
  exact adjoinRoot_isDomain_of_monic_map (MvPolynomial.map φ)
    (MvPolynomial.map_injective φ hφ) _ (quotientPolynomial_monic alpha beta)

end QuotientHypersurface

section FermatBase

variable {R : Type*} [CommRing R]

/-- The affine Fermat-curve equation `alpha^6 + beta^6 = 1`, viewed as a
monic polynomial in `alpha` with coefficients in `R[beta]`. -/
def fermatCurvePolynomial : (R[X])[X] := X^6 + C (X^6 - 1)

theorem fermatCurvePolynomial_monic : (fermatCurvePolynomial (R := R)).Monic :=
  monic_X_pow_add_C _ (by decide)

theorem fermatCurvePolynomial_irreducible [IsDomain R] [CharZero R] :
    Irreducible (fermatCurvePolynomial (R := R)) := by
  apply (fermatCurvePolynomial_monic (R := R)).irreducible_of_irreducible_map
    (Polynomial.eval₂RingHom C (X+1))
  have he : (fermatCurvePolynomial (R := R)).map
      (Polynomial.eval₂RingHom C (X+1)) = X^6 + C ((X+1)^6 - 1) := by
    simp [fermatCurvePolynomial]
  rw [he]
  exact irreducible_power_add_constant ((X+1)^6 - 1 : R[X])
    (by simp [coeff_X_add_one_pow]) (by norm_num [coeff_X_add_one_pow, coeff_one])
    6 (by decide)

theorem fermatCurvePolynomial_map {T : Type*} [CommRing T] (φ : R →+* T) :
    (fermatCurvePolynomial (R := R)).map (Polynomial.mapRingHom φ) =
      fermatCurvePolynomial (R := T) := by
  simp [fermatCurvePolynomial]

/-- The affine Fermat-curve coordinate ring is a domain over every
characteristic-zero coefficient domain. -/
theorem fermatCurve_adjoinRoot_isDomain [IsDomain R] [CharZero R] :
    IsDomain (AdjoinRoot (fermatCurvePolynomial (R := R))) := by
  let φ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have hmap : IsDomain (AdjoinRoot
      ((fermatCurvePolynomial (R := R)).map (Polynomial.mapRingHom φ))) := by
    rw [fermatCurvePolynomial_map]
    exact AdjoinRoot.isDomain_of_prime
      (fermatCurvePolynomial_irreducible (R := FractionRing R)).prime
  let := hmap
  exact adjoinRoot_isDomain_of_monic_map (Polynomial.mapRingHom φ)
    (Polynomial.map_injective φ hφ) _ fermatCurvePolynomial_monic

end FermatBase

section WeightedQuotient

variable {R : Type*} [CommRing R]

/-- Coordinate order: `X0, X1, X2, S, P`. -/
def weightedHypersurface (alpha beta : R) : MvPolynomial (Fin 5) R :=
  MvPolynomial.X 0^6 + MvPolynomial.X 1^6 + MvPolynomial.X 2^6 +
    MvPolynomial.X 4 * (MvPolynomial.C alpha * MvPolynomial.X 0^3 * MvPolynomial.X 1 +
      MvPolynomial.C beta * MvPolynomial.X 1^3 * MvPolynomial.X 2) +
    MvPolynomial.X 3^3 - 3*MvPolynomial.X 3*MvPolynomial.X 4^2

theorem weightedHypersurface_univariate (alpha beta : R) :
    MvPolynomial.finSuccEquiv R 4 (weightedHypersurface alpha beta) =
      quotientPolynomial alpha beta := by
  have he : (Fin.cases (X : (MvPolynomial (Fin 4) R)[X]) (fun j => C (MvPolynomial.X j))) =
      ![X, C (MvPolynomial.X 0), C (MvPolynomial.X 1),
        C (MvPolynomial.X 2), C (MvPolynomial.X 3)] := by
    funext i
    fin_cases i <;> rfl
  simp [weightedHypersurface, quotientPolynomial, MvPolynomial.finSuccEquiv_apply, he,
    Polynomial.C_ofNat]
  ring

theorem weightedHypersurface_irreducible [IsDomain R] [CharZero R]
    (alpha beta : R) : Irreducible (weightedHypersurface alpha beta) := by
  apply (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv R 4)).mp
  rw [weightedHypersurface_univariate]
  exact quotientPolynomial_irreducible alpha beta

theorem weightedHypersurface_quotient_isDomain [IsDomain R] [CharZero R]
    (alpha beta : R) :
    IsDomain (MvPolynomial (Fin 5) R ⧸ Ideal.span {weightedHypersurface alpha beta}) := by
  let hdomain : IsDomain ((MvPolynomial (Fin 4) R)[X] ⧸
      Ideal.span {quotientPolynomial alpha beta}) := by
    change IsDomain (AdjoinRoot (quotientPolynomial alpha beta))
    exact quotient_adjoinRoot_isDomain alpha beta
  let e := Ideal.quotientEquiv (Ideal.span {weightedHypersurface alpha beta})
    (Ideal.span {quotientPolynomial alpha beta})
    (MvPolynomial.finSuccEquiv R 4).toRingEquiv (by
      rw [Ideal.map_span, Set.image_singleton]
      change Ideal.span {quotientPolynomial alpha beta} =
        Ideal.span {MvPolynomial.finSuccEquiv R 4 (weightedHypersurface alpha beta)}
      rw [weightedHypersurface_univariate])
  exact e.injective.isDomain e.toRingHom

end WeightedQuotient

section PhysicalSextic

variable {R : Type*} [CommRing R]

/-- The physical sextic, monic in `X0`. Coefficient variables are `X1, X2, Y0, Y1, Y2`. -/
def physicalPolynomial : Coupling → (MvPolynomial (Fin 5) R)[X]
  | .split =>
      X ^ 6 + (C (MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3) * X ^ 3 +
        C (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 + MvPolynomial.X 2 ^ 6 +
          MvPolynomial.X 3 ^ 6 + MvPolynomial.X 4 ^ 6 +
          MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4))
  | .paired =>
      X ^ 6 + (C (MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3) * X ^ 3 +
        C (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 + MvPolynomial.X 2 ^ 6 +
          MvPolynomial.X 3 ^ 6 + MvPolynomial.X 4 ^ 6 +
          MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3))

theorem physicalPolynomial_monic (c : Coupling) : (physicalPolynomial (R := R) c).Monic := by
  cases c <;>
    (apply monic_X_pow_add;
     apply lt_of_le_of_lt (degree_add_le _ _);
     apply max_lt
     · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 3 _) (by decide)
     · exact lt_of_le_of_lt degree_C_le (by decide))

theorem physicalPolynomial_specialization (c : Coupling) (eta : R) (heta : eta ^ 6 = -1) :
    (physicalPolynomial (R := R) c).map (eisensteinSixthSpecialization eta) =
      (X : (R[X])[X]) ^ 6 + C ((X + 1) ^ 6 - 1) := by
  cases c <;> simp [physicalPolynomial, eisensteinSixthSpecialization, ← map_pow, heta, sub_eq_add_neg]

theorem physicalPolynomial_irreducible [IsDomain R] [CharZero R]
    (c : Coupling) (eta : R) (heta : eta ^ 6 = -1) :
    Irreducible (physicalPolynomial (R := R) c) := by
  apply (physicalPolynomial_monic (R := R) c).irreducible_of_irreducible_map
    (eisensteinSixthSpecialization eta)
  rw [physicalPolynomial_specialization c eta heta]
  exact irreducible_sixth_add_shifted_sixth

/-- Physical sextic in coordinates `X0, X1, X2, Y0, Y1, Y2`. -/
def physicalSextic : Coupling → MvPolynomial (Fin 6) R
  | .split =>
      MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4 +
        MvPolynomial.X 1 ^ 6 + MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 * MvPolynomial.X 4 * MvPolynomial.X 5 +
        MvPolynomial.X 2 ^ 6 + MvPolynomial.X 3 ^ 6 + MvPolynomial.X 4 ^ 6 + MvPolynomial.X 5 ^ 6
  | .paired =>
      MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4 +
        MvPolynomial.X 1 ^ 6 + MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
        MvPolynomial.X 2 ^ 6 + MvPolynomial.X 3 ^ 6 + MvPolynomial.X 4 ^ 6 + MvPolynomial.X 5 ^ 6

theorem physicalSextic_univariate (c : Coupling) :
    MvPolynomial.finSuccEquiv R 5 (physicalSextic (R := R) c) =
      physicalPolynomial (R := R) c := by
  have he : (Fin.cases (X : (MvPolynomial (Fin 5) R)[X]) (fun j => C (MvPolynomial.X j))) =
      ![X, C (MvPolynomial.X 0), C (MvPolynomial.X 1),
        C (MvPolynomial.X 2), C (MvPolynomial.X 3), C (MvPolynomial.X 4)] := by
    funext i
    fin_cases i <;> rfl
  cases c <;>
    (simp [physicalSextic, physicalPolynomial, MvPolynomial.finSuccEquiv_apply, he]; ring)

theorem physicalSextic_isHomogeneous (c : Coupling) :
    (physicalSextic (R := R) c).IsHomogeneous 6 := by
  have hp (i : Fin 6) : (MvPolynomial.X (R := R) i ^ 6).IsHomogeneous 6 :=
    MvPolynomial.isHomogeneous_X_pow i 6
  have hc (i j k l : Fin 6) :
      (MvPolynomial.X (R := R) i ^ 3 * MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.X l).IsHomogeneous 6 :=
    (((MvPolynomial.isHomogeneous_X_pow i 3).mul (MvPolynomial.isHomogeneous_X R j)).mul
      (MvPolynomial.isHomogeneous_X R k)).mul (MvPolynomial.isHomogeneous_X R l)
  cases c
  · exact (((((((hp 0).add (hc 0 1 3 4)).add (hp 1)).add
      (hc 1 2 4 5)).add (hp 2)).add (hp 3)).add (hp 4)).add (hp 5)
  · exact (((((((hp 0).add (hc 0 1 3 4)).add (hp 1)).add
      (hc 1 2 3 4)).add (hp 2)).add (hp 3)).add (hp 4)).add (hp 5)

theorem physicalSextic_irreducible [IsDomain R] [CharZero R]
    (c : Coupling) (eta : R) (heta : eta ^ 6 = -1) :
    Irreducible (physicalSextic (R := R) c) := by
  apply (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv R 5)).mp
  rw [physicalSextic_univariate]
  exact physicalPolynomial_irreducible c eta heta

theorem physicalAxis_equation (c : Coupling) :
    x0Axis (physicalSextic (R := R) c) = X ^ 6 := by
  cases c <;> simp [x0Axis, physicalSextic]

theorem physicalAxis_gradient (c : Coupling) :
    x0Axis (MvPolynomial.pderiv 0 (physicalSextic (R := R) c)) = 6 * X ^ 5 := by
  cases c <;>
    norm_num [x0Axis, physicalSextic, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_mul, Polynomial.C_ofNat, Pi.single_apply,
      show (2 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 0 by decide,
      show (4 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 0 by decide]

theorem physicalSextic_not_dvd_pderiv_zero [CharZero R] (c : Coupling) :
    ¬ physicalSextic (R := R) c ∣ MvPolynomial.pderiv 0 (physicalSextic (R := R) c) := by
  intro hd
  have hm := map_dvd (x0Axis (R := R)) hd
  rw [physicalAxis_equation, physicalAxis_gradient] at hm
  have hc := (Polynomial.X_pow_dvd_iff.mp hm) 5 (by decide)
  norm_num at hc

end PhysicalSextic

section PhysicalQuotient

variable {R : Type*} [Field R] [CharZero R]

theorem physicalSextic_quotient_isDomain (c : Coupling) (eta : R) (heta : eta ^ 6 = -1) :
    IsDomain (MvPolynomial (Fin 6) R ⧸ Ideal.span {physicalSextic (R := R) c}) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime
      (physicalSextic_irreducible c eta heta).ne_zero).mpr
        (physicalSextic_irreducible c eta heta).prime)

end PhysicalQuotient

end FermatCover
end
