import HodgeComputer.Constructions.FermatCover.FermatBase
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus
import HodgeComputer.Constructions.ResidueCalculus.ResidueClearing
import HodgeComputer.Constructions.ResidueCalculus.ResidueDerivatives

/-!
The endpoint hypersurface coordinate ring, fraction field, and commuting tangent
derivations for the Fermat-cover moving-conic family.
From `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT assistance).
-/

noncomputable section

namespace FermatCover

open ResidueCalculus

section EndpointRingSection

open Polynomial

variable {R : Type*} [CommRing R]

def endpointPolynomial : (MvPolynomial (Fin 3) R)[X] :=
  X^6 + C (MvPolynomial.X 0^6 + MvPolynomial.X 1^3 -
    3*MvPolynomial.X 1*MvPolynomial.X 2^2)

theorem endpointPolynomial_monic : (endpointPolynomial (R := R)).Monic :=
  monic_X_pow_add_C _ (by decide)

theorem endpointPolynomial_irreducible [IsDomain R] [CharZero R] :
    Irreducible (endpointPolynomial (R := R)) := by
  apply (endpointPolynomial_monic (R := R)).irreducible_of_irreducible_map
    (MvPolynomial.eval₂Hom C ![0, X, 1])
  have he : (endpointPolynomial (R := R)).map
      (MvPolynomial.eval₂Hom C ![0, X, 1]) = (X : (R[X])[X])^6 + C (X^3-3*X) := by
    simp [endpointPolynomial]
  rw [he]
  exact irreducible_power_add_constant (X^3-3*X : R[X])
    (by simp) (by norm_num) 6 (by decide)

theorem endpointPolynomial_map {T : Type*} [CommRing T] (φ : R →+* T) :
    (endpointPolynomial (R := R)).map (MvPolynomial.map φ) =
      endpointPolynomial (R := T) := by
  simp [endpointPolynomial]

theorem endpoint_adjoinRoot_isDomain [IsDomain R] [CharZero R] :
    IsDomain (AdjoinRoot (endpointPolynomial (R := R))) := by
  let φ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have hmap : IsDomain (AdjoinRoot
      ((endpointPolynomial (R := R)).map (MvPolynomial.map φ))) := by
    rw [endpointPolynomial_map]
    exact AdjoinRoot.isDomain_of_prime
      (endpointPolynomial_irreducible (R := FractionRing R)).prime
  let := hmap
  exact adjoinRoot_isDomain_of_monic_map (MvPolynomial.map φ)
    (MvPolynomial.map_injective φ hφ) _ endpointPolynomial_monic

abbrev EndpointRing (R : Type*) [CommRing R] := AdjoinRoot (endpointPolynomial (R := R))

def endpointRoot : EndpointRing R := AdjoinRoot.root (endpointPolynomial (R := R))

def endpointParameter (i : Fin 3) : EndpointRing R :=
  AdjoinRoot.of (endpointPolynomial (R := R)) (MvPolynomial.X i)

theorem endpoint_relation :
    (endpointRoot (R := R))^6 + (endpointParameter (R := R) 0)^6 +
      (endpointParameter (R := R) 1)^3 -
      3*endpointParameter (R := R) 1*(endpointParameter (R := R) 2)^2 = 0 := by
  have h := AdjoinRoot.eval₂_root (endpointPolynomial (R := R))
  change (X^6+C (MvPolynomial.X 0^6+MvPolynomial.X 1^3-
    3*MvPolynomial.X 1*MvPolynomial.X 2^2 : MvPolynomial (Fin 3) R)).eval₂
    (AdjoinRoot.of (endpointPolynomial (R := R))) (endpointRoot (R := R)) = 0 at h
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  simp only [map_add, map_sub, map_pow, map_mul, map_ofNat] at h
  change (endpointRoot (R := R))^6 + ((endpointParameter (R := R) 0)^6 +
    (endpointParameter (R := R) 1)^3 -
    3*endpointParameter (R := R) 1*(endpointParameter (R := R) 2)^2) = 0 at h
  linear_combination h

/-- The universal endpoint specializes to (X0,X2,S,P)=(1,0,-1,0). -/
def endpointSeedEval : EndpointRing R →+* R :=
  AdjoinRoot.lift (f := endpointPolynomial (R := R))
    (MvPolynomial.eval₂Hom (RingHom.id R) ![0,-1,0]) 1 (by
      simp only [endpointPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      norm_num [Matrix.cons_val])

@[simp] theorem endpointSeedEval_root : endpointSeedEval (endpointRoot (R := R)) = 1 := by
  simp [endpointSeedEval, endpointRoot]

@[simp] theorem endpointSeedEval_parameter (i : Fin 3) :
    endpointSeedEval (endpointParameter (R := R) i) = ![0,-1,0] i := by
  simp [endpointSeedEval, endpointParameter]

theorem endpointRoot_ne_zero [Nontrivial R] : endpointRoot (R := R) ≠ 0 := by
  intro h
  have hh := congrArg (endpointSeedEval (R := R)) h
  simp at hh

theorem endpoint_of_injective [IsDomain R] :
    Function.Injective (AdjoinRoot.of (endpointPolynomial (R := R))) := by
  apply AdjoinRoot.of.injective_of_degree_ne_zero
  change (X^6+C (MvPolynomial.X 0^6+MvPolynomial.X 1^3-
    3*MvPolynomial.X 1*MvPolynomial.X 2^2 : MvPolynomial (Fin 3) R)).degree ≠ 0
  rw [degree_X_pow_add_C (by decide)]
  norm_num

theorem endpoint_charZero [IsDomain R] [CharZero R] : CharZero (EndpointRing R) :=
  charZero_of_injective_ringHom
    (f := (AdjoinRoot.of (endpointPolynomial (R := R))).comp
      (MvPolynomial.C : R →+* MvPolynomial (Fin 3) R))
    ((endpoint_of_injective (R := R)).comp (MvPolynomial.C_injective (Fin 3) R))

end EndpointRingSection

section EndpointFieldSection

variable {R T : Type*} [CommRing R] [CommRing T]

def endpointMap (φ : R →+* T) : EndpointRing R →+* EndpointRing T :=
  AdjoinRoot.map (MvPolynomial.map φ) (endpointPolynomial (R := R))
    (endpointPolynomial (R := T)) (by rw [endpointPolynomial_map])

theorem endpointMap_injective (φ : R →+* T) (hφ : Function.Injective φ) :
    Function.Injective (endpointMap φ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    have hp : endpointPolynomial (R := T) ∣ p.map (MvPolynomial.map φ) := by
      change p.eval₂ ((AdjoinRoot.of (endpointPolynomial (R := T))).comp
        (MvPolynomial.map φ)) (AdjoinRoot.root (endpointPolynomial (R := T))) = 0 at hz
      rw [← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
        ← Polynomial.aeval_def, AdjoinRoot.aeval_eq] at hz
      exact AdjoinRoot.mk_eq_zero.mp hz
    apply AdjoinRoot.mk_eq_zero.mpr
    apply (Polynomial.map_dvd_map (MvPolynomial.map φ)
      (MvPolynomial.map_injective φ hφ) endpointPolynomial_monic).mp
    rwa [endpointPolynomial_map]

@[simp] theorem endpointMap_root (φ : R →+* T) :
    endpointMap φ (endpointRoot (R := R)) = endpointRoot (R := T) := by
  simp [endpointMap, endpointRoot]

@[simp] theorem endpointMap_parameter (φ : R →+* T) (i : Fin 3) :
    endpointMap φ (endpointParameter (R := R) i) = endpointParameter (R := T) i := by
  simp [endpointMap, endpointParameter]

@[simp] theorem endpointMap_coefficient (φ : R →+* T) (r : R) :
    endpointMap φ (algebraMap R (EndpointRing R) r) =
      algebraMap T (EndpointRing T) (φ r) := by
  change endpointMap φ (AdjoinRoot.of _ (MvPolynomial.C r)) =
    AdjoinRoot.of _ (MvPolynomial.C (φ r))
  simp [endpointMap]

def endpointFieldMap (φ : R →+* T) :
    EndpointRing R →+* FractionRing (EndpointRing T) :=
  (algebraMap (EndpointRing T) (FractionRing (EndpointRing T))).comp (endpointMap φ)

theorem endpointFieldMap_injective [IsDomain T] [CharZero T]
    (φ : R →+* T) (hφ : Function.Injective φ) :
    Function.Injective (endpointFieldMap φ) := by
  let : IsDomain (EndpointRing T) := endpoint_adjoinRoot_isDomain
  intro a b h
  apply endpointMap_injective φ hφ
  apply IsFractionRing.injective (EndpointRing T) (FractionRing (EndpointRing T))
  exact h

end EndpointFieldSection

section EndpointDerivationsSection

section Coordinates

variable {R : Type*} [CommRing R]

def endpointEquation : MvPolynomial (Fin 4) R :=
  MvPolynomial.X 0^6 + MvPolynomial.X 1^6 + MvPolynomial.X 2^3 -
    3*MvPolynomial.X 2*MvPolynomial.X 3^2

theorem endpointEquation_univariate :
    MvPolynomial.finSuccEquiv R 3 (endpointEquation (R := R)) =
      endpointPolynomial (R := R) := by
  have he : (Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin 3) R))
      (fun j => Polynomial.C (MvPolynomial.X j))) =
      ![Polynomial.X, Polynomial.C (MvPolynomial.X 0),
        Polynomial.C (MvPolynomial.X 1), Polynomial.C (MvPolynomial.X 2)] := by
    funext i
    fin_cases i <;> rfl
  simp [endpointEquation, endpointPolynomial, MvPolynomial.finSuccEquiv_apply, he,
    Polynomial.C_ofNat]
  ring

def endpointQuotient : MvPolynomial (Fin 4) R →+* EndpointRing R :=
  (AdjoinRoot.mk (endpointPolynomial (R := R))).comp
    (MvPolynomial.finSuccEquiv R 3).toRingHom

theorem endpointQuotient_surjective : Function.Surjective (endpointQuotient (R := R)) :=
  (AdjoinRoot.mk_surjective (g := endpointPolynomial (R := R))).comp
    (MvPolynomial.finSuccEquiv R 3).surjective

theorem endpointQuotient_kernel (p : MvPolynomial (Fin 4) R) :
    endpointQuotient p = 0 ↔ endpointEquation ∣ p := by
  change AdjoinRoot.mk (endpointPolynomial (R := R))
    (MvPolynomial.finSuccEquiv R 3 p) = 0 ↔ _
  rw [AdjoinRoot.mk_eq_zero, ← endpointEquation_univariate]
  exact map_dvd_iff (MvPolynomial.finSuccEquiv R 3)

@[simp] theorem endpointQuotient_X_zero :
    endpointQuotient (MvPolynomial.X (R := R) (0 : Fin 4)) = endpointRoot := by
  simp [endpointQuotient, endpointRoot, MvPolynomial.finSuccEquiv_apply]

@[simp] theorem endpointQuotient_X_succ (i : Fin 3) :
    endpointQuotient (MvPolynomial.X (R := R) i.succ) = endpointParameter i := by
  change AdjoinRoot.mk (endpointPolynomial (R := R))
    (MvPolynomial.finSuccEquiv R 3 (MvPolynomial.X i.succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ]
  rfl

theorem endpointEquation_partial_zero :
    integerPartial (R := R) 0 endpointEquation = 6*MvPolynomial.X 0^5 := by
  norm_num [integerPartial, endpointEquation, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Pi.single_apply,
    show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide]
  exact Derivation.map_natCast _ _

end Coordinates

abbrev EndpointField (R : Type*) [CommRing R] := FractionRing (EndpointRing R)

section Field

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

attribute [local instance] endpoint_adjoinRoot_isDomain endpoint_charZero

local instance : Algebra ℤ (EndpointField R) := Ring.toIntAlgebra _

def endpointResidueMap : MvPolynomial (Fin 4) R →+* EndpointField R :=
  (algebraMap (EndpointRing R) (EndpointField R)).comp endpointQuotient

omit [IsDomain R] [CharZero R] in
@[simp] theorem endpointResidueMap_C (r : R) :
    endpointResidueMap (MvPolynomial.C r) = algebraMap R (EndpointField R) r := by
  change algebraMap (EndpointRing R) (EndpointField R)
    (AdjoinRoot.mk (endpointPolynomial (R := R))
      (MvPolynomial.finSuccEquiv R 3 (MvPolynomial.C r))) = _
  rw [show MvPolynomial.finSuccEquiv R 3 (MvPolynomial.C r) =
    Polynomial.C (MvPolynomial.C r) from (MvPolynomial.finSuccEquiv R 3).commutes r]
  rfl

theorem endpointResidueMap_kernel (p : MvPolynomial (Fin 4) R) :
    endpointResidueMap p = 0 ↔ endpointEquation ∣ p :=
  residue_fractionMap_kernel endpointQuotient endpointEquation endpointQuotient_kernel p

omit [IsDomain R] [CharZero R] in
@[simp] theorem endpointResidueMap_X_zero :
    endpointResidueMap (MvPolynomial.X (R := R) (0 : Fin 4)) =
      algebraMap (EndpointRing R) (EndpointField R) endpointRoot := by
  simp [endpointResidueMap]

omit [IsDomain R] [CharZero R] in
@[simp] theorem endpointResidueMap_X_succ (i : Fin 3) :
    endpointResidueMap (MvPolynomial.X (R := R) i.succ) =
      algebraMap (EndpointRing R) (EndpointField R) (endpointParameter i) := by
  simp [endpointResidueMap]

omit [IsDomain R] in
theorem endpointResidue_root_ne_zero :
    algebraMap (EndpointRing R) (EndpointField R) (endpointRoot (R := R)) ≠ 0 := by
  simpa only [map_zero] using
    (IsFractionRing.injective (EndpointRing R) (EndpointField R)).ne
      (endpointRoot_ne_zero (R := R))

theorem endpoint_normal_ne_zero :
    endpointResidueMap (integerPartial (R := R) 0 endpointEquation) ≠ 0 := by
  rw [endpointEquation_partial_zero, map_mul, map_ofNat, map_pow, endpointResidueMap_X_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 5 endpointResidue_root_ne_zero)

/-- Actual residue derivations with respect to the three independent
endpoint parameters. -/
def endpointTangent (i : Fin 3) : Derivation ℤ (EndpointField R) (EndpointField R) :=
  residueTangent (K := EndpointField R) (endpointQuotient (R := R)) endpointQuotient_surjective
    (integerPartial 0) (integerPartial i.succ) endpointEquation
    endpointQuotient_kernel endpoint_normal_ne_zero

theorem endpointTangent_apply (i : Fin 3) (p : MvPolynomial (Fin 4) R) :
    endpointTangent i (endpointResidueMap p) =
      endpointResidueMap (integerPartial i.succ p) -
        endpointResidueMap (integerPartial i.succ endpointEquation) /
          endpointResidueMap (integerPartial 0 endpointEquation) *
            endpointResidueMap (integerPartial 0 p) :=
  residueTangent_apply (K := EndpointField R) (endpointQuotient (R := R)) endpointQuotient_surjective
    (integerPartial 0) (integerPartial i.succ) endpointEquation
    endpointQuotient_kernel endpoint_normal_ne_zero p

theorem endpointTangents_commute (i j : Fin 3) :
    Function.Commute (endpointTangent (R := R) i) (endpointTangent j) :=
  residueTangent_commute (K := EndpointField R) (endpointQuotient (R := R)) endpointQuotient_surjective
    (integerPartial 0) (integerPartial i.succ) (integerPartial j.succ) endpointEquation
    endpointQuotient_kernel endpoint_normal_ne_zero
    (integerPartial_commute i.succ 0) (integerPartial_commute j.succ 0)
    (integerPartial_commute i.succ j.succ)

@[simp] theorem endpointTangent_constant (i : Fin 3) (r : R) :
    endpointTangent i (endpointResidueMap (MvPolynomial.C r)) = 0 := by
  rw [endpointTangent_apply]
  simp

@[simp] theorem endpointTangent_algebraMap (i : Fin 3) (r : R) :
    endpointTangent i (algebraMap R (EndpointField R) r) = 0 := by
  rw [← endpointResidueMap_C, endpointTangent_constant]

theorem endpointTangent_parameter (i j : Fin 3) :
    endpointTangent i
      (algebraMap (EndpointRing R) (EndpointField R) (endpointParameter j)) =
        if j = i then 1 else 0 := by
  rw [← endpointResidueMap_X_succ, endpointTangent_apply,
    integerPartial_X_of_ne 0 j.succ (Fin.succ_ne_zero j)]
  simp only [map_zero, mul_zero, sub_zero]
  by_cases hij : j = i
  · subst j
    simp
  · have hs : j.succ ≠ i.succ := fun h => hij (Fin.succ_injective _ h)
    simp [integerPartial_X_of_ne _ _ hs, hij]

theorem endpointTangent_root (i : Fin 3) :
    endpointTangent i
      (algebraMap (EndpointRing R) (EndpointField R) (endpointRoot (R := R))) =
        -endpointResidueMap (integerPartial i.succ endpointEquation) /
          endpointResidueMap (integerPartial 0 endpointEquation) := by
  rw [← endpointResidueMap_X_zero, endpointTangent_apply,
    integerPartial_X_of_ne i.succ 0 (Ne.symm (Fin.succ_ne_zero i)),
    integerPartial_X_self]
  simp only [map_zero, map_one, mul_one, zero_sub, neg_div]

end Field

end EndpointDerivationsSection

end FermatCover
end
