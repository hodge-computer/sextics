import Proposal.QcrMonomials
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-!
# Ordinary six-variable pole symbols

Index `k` represents the normalized rational form `k! P / F^(k+1)`.
The Griffiths relations and connection are denominator free over any coefficient ring.
-/

set_option autoImplicit false
noncomputable section

namespace QcrSymbols

open MvPolynomial QcrMonomials
open scoped BigOperators

/-- Build a `ℤ`-derivation for any `Algebra ℤ R` instance from an additive map with Leibniz rule. -/
def mkIntDeriv {R : Type*} [CommRing R] [Algebra ℤ R]
    (f : R →+ R) (h1 : f 1 = 0) (hleib : ∀ a b, f (a * b) = a • f b + b • f a) :
    Derivation ℤ R R where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun n x ↦ by
    rw [Algebra.smul_def, eq_intCast, ← zsmul_eq_mul, map_zsmul, RingHom.id_apply]
  map_one_eq_zero' := h1
  leibniz' := hleib

@[simp] theorem mkIntDeriv_apply {R : Type*} [CommRing R] [Algebra ℤ R]
    (f : R →+ R) (h1 : f 1 = 0) (hleib : ∀ a b, f (a * b) = a • f b + b • f a) (x : R) :
    mkIntDeriv f h1 hleib x = f x := rfl

/-- Re-tag a `ℤ`-derivation between any two `Algebra ℤ R` instances. -/
def retagIntDeriv {R : Type*} [CommRing R] {i1 i2 : Algebra ℤ R}
    (D : @Derivation ℤ R R _ _ _ i1 _ _) : @Derivation ℤ R R _ _ _ i2 _ _ :=
  let _ : Algebra ℤ R := i1
  @mkIntDeriv R _ i2
    { toFun := D, map_zero' := D.map_zero, map_add' := D.map_add }
    D.map_one_eq_zero D.leibniz

@[simp] theorem retagIntDeriv_apply {R : Type*} [CommRing R] {i1 i2 : Algebra ℤ R}
    (D : @Derivation ℤ R R _ _ _ i1 _ _) (x : R) :
    (retagIntDeriv (i2 := i2) D) x = D x := rfl

/-- Coordinate partial as a `ℤ`-derivation for any integer algebra structure. -/
def pderivInt {R σ : Type*} [CommRing R] [DecidableEq σ]
    [Algebra ℤ (MvPolynomial σ R)] (i : σ) :
    Derivation ℤ (MvPolynomial σ R) (MvPolynomial σ R) :=
  mkIntDeriv
    { toFun := pderiv i, map_zero' := (pderiv i).map_zero, map_add' := (pderiv i).map_add }
    (pderiv i).map_one_eq_zero (pderiv i).leibniz

@[simp] theorem pderivInt_apply {R σ : Type*} [CommRing R] [DecidableEq σ]
    [Algebra ℤ (MvPolynomial σ R)] (i : σ) (P : MvPolynomial σ R) :
    pderivInt i P = pderiv i P := rfl

section CoefficientDerivation

variable {R σ : Type*} [CommRing R] [Algebra ℤ R]

private def coeffDerivFun (D : Derivation ℤ R R) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm
    (Finsupp.mapRange D D.map_zero (AddMonoidAlgebra.coeffLinearEquiv R P))

private theorem coeffDerivFun_coeff (D : Derivation ℤ R R) (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (coeffDerivFun D P).coeff m = D (P.coeff m) := by
  change (Finsupp.mapRange D D.map_zero (AddMonoidAlgebra.coeffLinearEquiv R P)) m = _
  rw [Finsupp.mapRange_apply]
  rfl

private theorem coeffDerivFun_add (D : Derivation ℤ R R) (P Q : MvPolynomial σ R) :
    coeffDerivFun D (P + Q) = coeffDerivFun D P + coeffDerivFun D Q := by
  ext m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeffDerivFun_coeff, map_add]

private theorem coeffDerivFun_monomial (D : Derivation ℤ R R) (m : σ →₀ ℕ) (a : R) :
    coeffDerivFun D (monomial m a) = monomial m (D a) := by
  classical
  ext n
  rw [coeffDerivFun_coeff, coeff_monomial, coeff_monomial]
  by_cases h : m = n
  · simp [h]
  · simp [h]

private theorem coeffDerivFun_mul (D : Derivation ℤ R R) (P Q : MvPolynomial σ R) :
    coeffDerivFun D (P * Q) = P * coeffDerivFun D Q + Q * coeffDerivFun D P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    induction Q using MvPolynomial.induction_on' with
    | monomial n b =>
      simp only [monomial_mul_monomial, coeffDerivFun_monomial, D.leibniz, smul_eq_mul,
        map_add]
      rw [add_comm n m]
    | add Q₁ Q₂ h₁ h₂ =>
      simp only [mul_add, coeffDerivFun_add, h₁, h₂, add_mul]
      ring
  | add P₁ P₂ h₁ h₂ =>
    simp only [add_mul, coeffDerivFun_add, h₁, h₂, mul_add]
    ring

/-- Coefficientwise action of a derivation `D : Derivation ℤ R R` on `MvPolynomial σ R`. -/
def coefficientDerivation [Algebra ℤ (MvPolynomial σ R)] (D : Derivation ℤ R R) :
    Derivation ℤ (MvPolynomial σ R) (MvPolynomial σ R) :=
  mkIntDeriv
    ({ toFun := coeffDerivFun D
       map_zero' := by ext m; simp [coeffDerivFun_coeff]
       map_add' := coeffDerivFun_add D } : MvPolynomial σ R →+ MvPolynomial σ R)
    (by
      have h1 : (1 : MvPolynomial σ R) = monomial 0 (1 : R) := rfl
      change coeffDerivFun D (monomial 0 (1 : R)) = 0
      rw [coeffDerivFun_monomial, D.map_one_eq_zero, map_zero])
    (fun P Q ↦ by
      change coeffDerivFun D (P * Q) = P * coeffDerivFun D Q + Q * coeffDerivFun D P
      exact coeffDerivFun_mul D P Q)

@[simp] theorem coefficientDerivation_coeff [Algebra ℤ (MvPolynomial σ R)]
    (D : Derivation ℤ R R) (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (coefficientDerivation D P).coeff m = D (P.coeff m) :=
  coeffDerivFun_coeff D P m

@[simp] theorem coefficientDerivation_monomial [Algebra ℤ (MvPolynomial σ R)]
    (D : Derivation ℤ R R) (m : σ →₀ ℕ) (a : R) :
    coefficientDerivation D (monomial m a) = monomial m (D a) :=
  coeffDerivFun_monomial D m a

@[simp] theorem coefficientDerivation_C [Algebra ℤ (MvPolynomial σ R)]
    (D : Derivation ℤ R R) (a : R) :
    coefficientDerivation D (C a : MvPolynomial σ R) = C (D a) := by
  simpa only [C_apply] using coefficientDerivation_monomial D (0 : σ →₀ ℕ) a

@[simp] theorem coefficientDerivation_X [Algebra ℤ (MvPolynomial σ R)]
    (D : Derivation ℤ R R) (i : σ) :
    coefficientDerivation D (X i : MvPolynomial σ R) = 0 := by
  rw [X, coefficientDerivation_monomial, D.map_one_eq_zero, map_zero]

theorem coefficientDerivation_smul [Algebra ℤ (MvPolynomial σ R)]
    (D : Derivation ℤ R R) (a : R) (P : MvPolynomial σ R) :
    coefficientDerivation D (a • P) = a • coefficientDerivation D P + D a • P := by
  rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, (coefficientDerivation D).leibniz,
    coefficientDerivation_C, smul_eq_mul, smul_eq_mul]
  ring

theorem coefficientDerivation_commute_pderiv [DecidableEq σ] [Algebra ℤ (MvPolynomial σ R)]
    (D : Derivation ℤ R R) (i : σ) (P : MvPolynomial σ R) :
    coefficientDerivation D (pderiv i P) = pderiv i (coefficientDerivation D P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [pderiv_monomial, coefficientDerivation_monomial, coefficientDerivation_monomial,
      pderiv_monomial, D.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_natCast,
      mul_zero, zero_add, mul_comm]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

theorem coefficientDerivation_map {S : Type*} [CommRing S] [Algebra ℤ S]
    [Algebra ℤ (MvPolynomial σ R)] [Algebra ℤ (MvPolynomial σ S)]
    (θ : R →+* S) (D : Derivation ℤ R R) (E : Derivation ℤ S S)
    (h : ∀ a, E (θ a) = θ (D a)) (P : MvPolynomial σ R) :
    coefficientDerivation E (MvPolynomial.map θ P) =
      MvPolynomial.map θ (coefficientDerivation D P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a => simp only [map_monomial, coefficientDerivation_monomial, h]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

end CoefficientDerivation

section PoleSymbols

/-- Free module of formal normalized ordinary pole symbols `⟨P, k⟩`. -/
abbrev Poles (R : Type*) [CommRing R] := ℕ →₀ MvPolynomial (Fin 6) R

/-- A single ordinary spatial-divergence generator `⟨Q * ∂_i H, k+1⟩ - ⟨∂_i Q, k⟩`. -/
def relGen (R : Type*) [CommRing R] (H : MvPolynomial (Fin 6) R)
    (k : ℕ) (i : Fin 6) (Q : MvPolynomial (Fin 6) R) : Poles R :=
  Finsupp.single (k + 1) (Q * pderiv i H) - Finsupp.single k (pderiv i Q)

theorem relGen_smul {R : Type*} [CommRing R] (H : MvPolynomial (Fin 6) R)
    (k : ℕ) (i : Fin 6) (a : R) (Q : MvPolynomial (Fin 6) R) :
    relGen R H k i (a • Q) = a • relGen R H k i Q := by
  simp only [relGen, smul_mul_assoc, smul_sub, Finsupp.smul_single]
  congr 2
  exact (pderiv i).map_smul a Q

/-- Submodule of normalized ordinary pole relations for `H`. -/
def relations (R : Type*) [CommRing R] (H : MvPolynomial (Fin 6) R) : Submodule R (Poles R) :=
  Submodule.span R { z | ∃ (k : ℕ) (i : Fin 6) (Q : MvPolynomial (Fin 6) R), z = relGen R H k i Q }

/-- Normalized ordinary pole-symbol quotient module `Symbols R H`. -/
abbrev Symbols (R : Type*) [CommRing R] (H : MvPolynomial (Fin 6) R) :=
  Poles R ⧸ relations R H

/-- Canonical projection `⟨P, k⟩ ∈ Symbols R H`. -/
def symbol (R : Type*) [CommRing R] (H : MvPolynomial (Fin 6) R)
    (k : ℕ) (P : MvPolynomial (Fin 6) R) : Symbols R H :=
  Submodule.Quotient.mk (Finsupp.single k P)

theorem symbol_zero (R : Type*) [CommRing R] (H : MvPolynomial (Fin 6) R) (k : ℕ) :
    symbol R H k 0 = 0 := by
  simp [symbol]

theorem symbol_add (R : Type*) [CommRing R] (H : MvPolynomial (Fin 6) R)
    (k : ℕ) (P Q : MvPolynomial (Fin 6) R) :
    symbol R H k (P + Q) = symbol R H k P + symbol R H k Q := by
  simp only [symbol, Finsupp.single_add, Submodule.Quotient.mk_add]

theorem symbol_sum {R I : Type*} [CommRing R] (F : MvPolynomial (Fin 6) R)
    (k : ℕ) (t : Finset I) (P : I → MvPolynomial (Fin 6) R) :
    symbol R F k (∑ i ∈ t, P i) = ∑ i ∈ t, symbol R F k (P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [symbol_zero]
  | @insert i t hi ih => simp only [Finset.sum_insert hi, symbol_add, ih]

theorem symbol_smul (R : Type*) [CommRing R] (H : MvPolynomial (Fin 6) R)
    (k : ℕ) (a : R) (P : MvPolynomial (Fin 6) R) :
    symbol R H k (a • P) = a • symbol R H k P := by
  unfold symbol
  rw [← Finsupp.smul_single]
  exact Submodule.Quotient.mk_smul (relations R H) a (Finsupp.single k P)

theorem symbol_neg (R : Type*) [CommRing R] (H : MvPolynomial (Fin 6) R)
    (k : ℕ) (P : MvPolynomial (Fin 6) R) :
    symbol R H k (-P) = -symbol R H k P := by
  simp only [symbol, Finsupp.single_neg, Submodule.Quotient.mk_neg]

theorem symbol_sub (R : Type*) [CommRing R] (H : MvPolynomial (Fin 6) R)
    (k : ℕ) (P Q : MvPolynomial (Fin 6) R) :
    symbol R H k (P - Q) = symbol R H k P - symbol R H k Q := by
  simp only [symbol, Finsupp.single_sub, Submodule.Quotient.mk_sub]

/-- Defining ordinary divergence identity in `Symbols R H`. -/
theorem divergence (R : Type*) [CommRing R] (H : MvPolynomial (Fin 6) R)
    (k : ℕ) (i : Fin 6) (Q : MvPolynomial (Fin 6) R) :
    symbol R H (k + 1) (Q * pderiv i H) = symbol R H k (pderiv i Q) := by
  apply sub_eq_zero.mp
  change Submodule.Quotient.mk (relGen R H k i Q) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨k, i, Q, rfl⟩)

/-- Coefficient base change on `Poles`. -/
def polesMap {R S : Type*} [CommRing R] [CommRing S] (θ : R →+* S) :
    Poles R →ₛₗ[θ] Poles S where
  toFun := Finsupp.mapRange (MvPolynomial.map θ) (map_zero _)
  map_add' p q := Finsupp.mapRange_add (fun _ _ ↦ map_add _ _ _) p q
  map_smul' a p := by
    apply Finsupp.ext; intro k
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_C_mul,
      map_mul, MvPolynomial.map_C]

@[simp] theorem polesMap_single {R S : Type*} [CommRing R] [CommRing S] (θ : R →+* S)
    (k : ℕ) (P : MvPolynomial (Fin 6) R) :
    polesMap θ (Finsupp.single k P) = Finsupp.single k (MvPolynomial.map θ P) := by
  apply Finsupp.ext; intro n
  by_cases h : n = k
  · subst h; simp [polesMap]
  · simp [polesMap, Finsupp.single_eq_of_ne h]

theorem polesMap_relGen {R S : Type*} [CommRing R] [CommRing S] (θ : R →+* S)
    (H : MvPolynomial (Fin 6) R) (k : ℕ) (i : Fin 6) (Q : MvPolynomial (Fin 6) R) :
    polesMap θ (relGen R H k i Q) =
      relGen S (MvPolynomial.map θ H) k i (MvPolynomial.map θ Q) := by
  simp only [relGen, map_sub, polesMap_single, map_mul, ← pderiv_map]

/-- Coefficient specialization on `Symbols R H`. -/
def specialize {R S : Type*} [CommRing R] [CommRing S] (θ : R →+* S)
    (H : MvPolynomial (Fin 6) R) :
    Symbols R H →ₛₗ[θ] Symbols S (MvPolynomial.map θ H) :=
  Submodule.mapQ (relations R H) (relations S (MvPolynomial.map θ H)) (polesMap θ) (by
    rw [relations, Submodule.span_le]
    rintro _ ⟨k, i, Q, rfl⟩
    change polesMap θ (relGen R H k i Q) ∈ relations S (MvPolynomial.map θ H)
    rw [polesMap_relGen]
    exact Submodule.subset_span ⟨k, i, MvPolynomial.map θ Q, rfl⟩)

@[simp] theorem specialize_symbol {R S : Type*} [CommRing R] [CommRing S] (θ : R →+* S)
    (H : MvPolynomial (Fin 6) R) (k : ℕ) (P : MvPolynomial (Fin 6) R) :
    specialize θ H (symbol R H k P) =
      symbol S (MvPolynomial.map θ H) k (MvPolynomial.map θ P) := by
  change Submodule.Quotient.mk (polesMap θ (Finsupp.single k P)) = _
  rw [polesMap_single]; rfl

/-- Raw connection operator on `Poles R`: `⟨P, k⟩ ↦ ⟨D P, k⟩ - ⟨P · D H, k+1⟩`. -/
def rawConnection {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 6) R) : Poles R →+ Poles R :=
  Finsupp.liftAddHom (fun k ↦
    { toFun := fun P ↦
        Finsupp.single k (coefficientDerivation D P) -
          Finsupp.single (k + 1) (P * coefficientDerivation D H)
      map_zero' := by simp
      map_add' := fun P Q ↦ by
        simp only [map_add, add_mul, Finsupp.single_add]
        abel })

@[simp] theorem rawConnection_single {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 6) R) (k : ℕ) (P : MvPolynomial (Fin 6) R) :
    rawConnection D H (Finsupp.single k P) =
      Finsupp.single k (coefficientDerivation D P) -
        Finsupp.single (k + 1) (P * coefficientDerivation D H) := by
  simp [rawConnection]

theorem rawConnection_smul {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 6) R) (a : R) (p : Poles R) :
    rawConnection D H (a • p) = a • rawConnection D H p + D a • p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [smul_add, map_add, hp, hq]
    abel
  | single k P =>
    simp only [Finsupp.smul_single, rawConnection_single, coefficientDerivation_smul,
      smul_mul_assoc, Finsupp.single_add, smul_sub]
    abel

theorem rawConnection_relGen {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 6) R) (k : ℕ) (i : Fin 6) (Q : MvPolynomial (Fin 6) R) :
    rawConnection D H (relGen R H k i Q) =
      relGen R H k i (coefficientDerivation D Q) -
        relGen R H (k + 1) i (Q * coefficientDerivation D H) := by
  simp only [relGen, map_sub, rawConnection_single,
    (coefficientDerivation D).leibniz, smul_eq_mul,
    coefficientDerivation_commute_pderiv, pderiv_mul]
  have h1 : Q * pderiv i H * coefficientDerivation D H =
      Q * coefficientDerivation D H * pderiv i H := by ring
  have h2 : pderiv i H * coefficientDerivation D Q =
      coefficientDerivation D Q * pderiv i H := mul_comm _ _
  rw [h1, h2]
  simp only [Finsupp.single_add]
  abel

private theorem rawConnection_mem_relations {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 6) R) {p : Poles R} (hp : p ∈ relations R H) :
    rawConnection D H p ∈ relations R H := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, i, Q, rfl⟩ := hx
    rw [rawConnection_relGen]
    exact (relations R H).sub_mem
      (Submodule.subset_span ⟨k, i, coefficientDerivation D Q, rfl⟩)
      (Submodule.subset_span ⟨k + 1, i, Q * coefficientDerivation D H, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (relations R H).add_mem hx hy
  | smul a x hx h =>
    rw [rawConnection_smul]
    exact (relations R H).add_mem ((relations R H).smul_mem a h) ((relations R H).smul_mem (D a) hx)

/-- Gauss–Manin connection on `Symbols R H` along any derivation `D : Derivation ℤ R R`. -/
def connection {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 6) R) : Symbols R H →+ Symbols R H :=
  QuotientAddGroup.lift (relations R H).toAddSubgroup
    ((Submodule.mkQ (relations R H)).toAddMonoidHom.comp (rawConnection D H))
    (fun p hp ↦ by
      change Submodule.Quotient.mk (rawConnection D H p) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (rawConnection_mem_relations D H hp))

@[simp] theorem connection_symbol {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 6) R) (k : ℕ) (P : MvPolynomial (Fin 6) R) :
    connection D H (symbol R H k P) =
      symbol R H k (coefficientDerivation D P) -
        symbol R H (k + 1) (P * coefficientDerivation D H) := by
  change Submodule.Quotient.mk (rawConnection D H (Finsupp.single k P)) = _
  rw [rawConnection_single]
  rfl

theorem connection_smul {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 6) R) (a : R) (x : Symbols R H) :
    connection D H (a • x) = a • connection D H x + D a • x := by
  refine Submodule.Quotient.induction_on _ x fun p ↦ ?_
  change Submodule.Quotient.mk (rawConnection D H (a • p)) =
    a • Submodule.Quotient.mk (rawConnection D H p) + D a • Submodule.Quotient.mk p
  rw [rawConnection_smul, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul]

theorem specialize_connection {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℤ R] [Algebra ℤ S] (θ : R →+* S)
    (D : Derivation ℤ R R) (E : Derivation ℤ S S) (hD : ∀ a, E (θ a) = θ (D a))
    (H : MvPolynomial (Fin 6) R) (x : Symbols R H) :
    specialize θ H (connection D H x) =
      connection E (MvPolynomial.map θ H) (specialize θ H x) := by
  refine Submodule.Quotient.induction_on _ x fun p ↦ ?_
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    change specialize θ H (connection D H (Submodule.Quotient.mk p + Submodule.Quotient.mk q)) =
      connection E (MvPolynomial.map θ H)
        (specialize θ H (Submodule.Quotient.mk p + Submodule.Quotient.mk q))
    simp only [map_add, hp, hq]
  | single k P =>
    change specialize θ H (connection D H (symbol R H k P)) =
      connection E (MvPolynomial.map θ H) (specialize θ H (symbol R H k P))
    simp only [connection_symbol, map_sub, specialize_symbol, map_mul,
      coefficientDerivation_map θ D E hD]

/-- The 168 orbit basis symbols with ordinary pole orders two, three, and four. -/
def basisSymbol {R : Type*} [CommRing R] (H : MvPolynomial (Fin 6) R) (s : Label) :
    Symbols R H :=
  symbol R H (labelPole s - 1) (orbitPoly R (labelTuple s))

/-- Realization of a coordinate vector `v : Label → R` in `Symbols R H`. -/
def vectorRealize {R : Type*} [CommRing R] (H : MvPolynomial (Fin 6) R) :
    (Label → R) →ₗ[R] Symbols R H where
  toFun v := ∑ s : Label, v s • basisSymbol H s
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

@[simp] theorem specialize_basisSymbol {R S : Type*} [CommRing R] [CommRing S]
    (θ : R →+* S) (H : MvPolynomial (Fin 6) R) (s : Label) :
    specialize θ H (basisSymbol H s) = basisSymbol (MvPolynomial.map θ H) s := by
  simp only [basisSymbol, specialize_symbol, orbitPoly_map]

@[simp] theorem specialize_vectorRealize {R S : Type*} [CommRing R] [CommRing S]
    (θ : R →+* S) (H : MvPolynomial (Fin 6) R) (v : Label → R) :
    specialize θ H (vectorRealize H v) =
      vectorRealize (MvPolynomial.map θ H) (fun s ↦ θ (v s)) := by
  change specialize θ H (∑ s, v s • basisSymbol H s) =
    ∑ s, θ (v s) • basisSymbol (MvPolynomial.map θ H) s
  simp only [map_sum, map_smulₛₗ, specialize_basisSymbol]

theorem universalF_velocity (R : Type*) [CommRing R] (e : Fin 40) :
    coefficientDerivation (pderivInt (R := R) e) (universalF R) =
      orbitPoly (MvPolynomial (Fin 40) R) (E40 e) := by
  classical
  have hc (a : Tuple) : coefficientDerivation (pderivInt (R := R) e)
      (orbitPoly (MvPolynomial (Fin 40) R) a) = 0 := by
    simp [orbitPoly, coefficientDerivation_monomial]
  simp only [universalF, map_sum, (coefficientDerivation _).leibniz,
    coefficientDerivation_C, pderivInt_apply, hc, smul_eq_mul, mul_zero, zero_add]
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hne
    rw [pderiv_X_of_ne hne, map_zero, mul_zero]
  · simp

/-- Iteration in a constant polynomial direction, before any Fermat reduction. -/
theorem connection_iterate_polynomial {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (F V P : MvPolynomial (Fin 6) R)
    (hF : coefficientDerivation D F = V) (hV : coefficientDerivation D V = 0)
    (hP : coefficientDerivation D P = 0) (k r : ℕ) :
    (connection D F)^[r] (symbol R F k P) =
      (-1 : R) ^ r • symbol R F (k + r) (V ^ r * P) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, connection_smul]
    have hconst : D ((-1 : R) ^ r) = 0 := by
      have h : (-1 : R) ^ r = (((-1 : ℤ) ^ r : ℤ) : R) := by simp
      rw [h, Derivation.map_intCast]
    rw [hconst, zero_smul, add_zero, connection_symbol]
    have hm : coefficientDerivation D (V ^ r * P) = 0 := by
      rw [(coefficientDerivation D).leibniz, Derivation.leibniz_pow, hV, hP]
      simp
    rw [hm, symbol_zero, zero_sub, hF, smul_neg, ← neg_one_smul R, smul_smul,
      ← pow_succ']
    have he : V ^ r * P * V = V ^ (r + 1) * P := by rw [pow_succ]; ring
    rw [he, show k + r + 1 = k + (r + 1) by omega]

@[simp] theorem coefficientDerivation_orbitPoly {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (a : Tuple) : coefficientDerivation D (orbitPoly R a) = 0 := by
  simp [orbitPoly, coefficientDerivation_monomial]

/-- The constant orbit-direction iterate, with the exact shifted pole index. -/
theorem connection_iterate_orbit {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (F : MvPolynomial (Fin 6) R) (m : Fin 36)
    (hF : coefficientDerivation D F = orbitPoly R (E36 m)) (s : Label) (r : ℕ) :
    (connection D F)^[r] (basisSymbol F s) =
      (-1 : R) ^ r • symbol R F (labelPole s - 1 + r)
        (orbitPoly R (E36 m) ^ r * orbitPoly R (labelTuple s)) :=
  connection_iterate_polynomial D F _ _ hF
    (coefficientDerivation_orbitPoly D _) (coefficientDerivation_orbitPoly D _) _ r

/-- Specializing a family iterate preserves the exact orbit polynomial and pole index. -/
theorem specialize_connection_iterate_orbit {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℤ R] (θ : R →+* S) (D : Derivation ℤ R R)
    (F : MvPolynomial (Fin 6) R) (m : Fin 36)
    (hF : coefficientDerivation D F = orbitPoly R (E36 m)) (s : Label) (r : ℕ) :
    specialize θ F ((connection D F)^[r] (basisSymbol F s)) =
      (-1 : S) ^ r • symbol S (MvPolynomial.map θ F) (labelPole s - 1 + r)
        (orbitPoly S (E36 m) ^ r * orbitPoly S (labelTuple s)) := by
  rw [connection_iterate_orbit D F m hF, map_smulₛₗ, specialize_symbol]
  simp only [map_pow, map_neg, map_one, map_mul, orbitPoly_map]

/-- Explicit inclusion of the 36 directions into the universal parameter set. -/
def directionIndex : Fin 36 → Fin 40 :=
  ![1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]

theorem directionIndex_spec : ∀ m : Fin 36, E40 (directionIndex m) = E36 m := by
  decide +kernel

theorem E36_mem_E40 (m : Fin 36) : ∃ e : Fin 40, E40 e = E36 m :=
  ⟨directionIndex m, directionIndex_spec m⟩

theorem universalF_direction_velocity (R : Type*) [CommRing R] (m : Fin 36) :
    coefficientDerivation (pderivInt (R := R) (directionIndex m)) (universalF R) =
      orbitPoly (MvPolynomial (Fin 40) R) (E36 m) := by
  rw [universalF_velocity, directionIndex_spec]

/-- Transport of symbols under equality of the defining hypersurface. -/
def symbolsEquiv {R : Type*} [CommRing R] {F G : MvPolynomial (Fin 6) R} (h : F = G) :
    Symbols R F ≃ₗ[R] Symbols R G := h ▸ LinearEquiv.refl R (Symbols R F)

@[simp] theorem symbolsEquiv_symbol {R : Type*} [CommRing R]
    {F G : MvPolynomial (Fin 6) R} (h : F = G) (k : ℕ) (P : MvPolynomial (Fin 6) R) :
    symbolsEquiv h (symbol R F k P) = symbol R G k P := by
  subst G
  rfl

/-- Evaluation of universal-family symbols at the Fermat parameter point. -/
def fermatSpecialize (R : Type*) [CommRing R] :
    Symbols (MvPolynomial (Fin 40) R) (universalF R) →ₛₗ[eval (fermatPoint R)]
      Symbols R (fermatF R) :=
  (symbolsEquiv (map_universalF_fermat R)).toLinearMap.comp
    (specialize (eval (fermatPoint R)) (universalF R))

/-- Exact family connection iterate specialized to the Fermat member. -/
theorem fermatSpecialize_iterate (R : Type*) [CommRing R]
    (m : Fin 36) (s : Label) (r : ℕ) :
    fermatSpecialize R
      ((connection (pderivInt (R := R) (directionIndex m)) (universalF R))^[r]
        (basisSymbol (universalF R) s)) =
      (-1 : R) ^ r • symbol R (fermatF R) (labelPole s - 1 + r)
        (orbitPoly R (E36 m) ^ r * orbitPoly R (labelTuple s)) := by
  change symbolsEquiv (map_universalF_fermat R)
    (specialize (eval (fermatPoint R)) (universalF R) _) = _
  rw [specialize_connection_iterate_orbit _ _ _ m (universalF_direction_velocity R m)]
  simp only [map_smul, symbolsEquiv_symbol]

end PoleSymbols

section LocalizationSymbols

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]

def polyLinMap : MvPolynomial (Fin 6) R →ₗ[R] MvPolynomial (Fin 6) K :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (Algebra.linearMap R K) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp] theorem polyLinMap_apply (P : MvPolynomial (Fin 6) R) :
    polyLinMap K P = MvPolynomial.map (algebraMap R K) P := by
  ext m; rw [MvPolynomial.coeff_map]; rfl

def polesLinMap : Poles R →ₗ[R] Poles K :=
  Finsupp.mapRange.linearMap (polyLinMap K)

@[simp] theorem polesLinMap_single (k : ℕ) (P : MvPolynomial (Fin 6) R) :
    polesLinMap K (Finsupp.single k P) =
      Finsupp.single k (MvPolynomial.map (algebraMap R K) P) := by
  apply Finsupp.ext; intro n
  simp only [polesLinMap, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    Finsupp.single_apply, polyLinMap_apply]
  split_ifs <;> simp

variable (S : Submonoid R) [IsLocalization S K] (H : MvPolynomial (Fin 6) R)

instance polyLinMap_isLocalizedModule : IsLocalizedModule S (polyLinMap K (R := R)) := by
  unfold polyLinMap; infer_instance

instance polesLinMap_isLocalizedModule : IsLocalizedModule S (polesLinMap K (R := R)) := by
  unfold polesLinMap; infer_instance

theorem relations_localized :
    (relations R H).localized' K S (polesLinMap K) =
      relations K (MvPolynomial.map (algebraMap R K) H) := by
  simp only [relations, Submodule.localized'_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨k, i, Q, rfl⟩, rfl⟩
    change polesLinMap K (relGen R H k i Q) ∈ _
    have hrel : polesLinMap K (relGen R H k i Q) =
        relGen K (MvPolynomial.map (algebraMap R K) H) k i
          (MvPolynomial.map (algebraMap R K) Q) := by
      simp only [relGen, map_sub, polesLinMap_single, map_mul, ← pderiv_map]
    rw [hrel]
    exact Submodule.subset_span ⟨k, i, MvPolynomial.map (algebraMap R K) Q, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, i, Q, rfl⟩
    obtain ⟨⟨P, s⟩, hs⟩ := IsLocalizedModule.surj S (polyLinMap K) Q
    have hs' : (algebraMap R K (s : R)) • Q = MvPolynomial.map (algebraMap R K) P := by
      simpa only [algebraMap_smul, Submonoid.smul_def, polyLinMap_apply] using hs
    apply (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units K s)).mp
    rw [← relGen_smul, hs']
    have hrel : polesLinMap K (relGen R H k i P) =
        relGen K (MvPolynomial.map (algebraMap R K) H) k i
          (MvPolynomial.map (algebraMap R K) P) := by
      simp only [relGen, map_sub, polesLinMap_single, map_mul, ← pderiv_map]
    rw [← hrel]
    exact Submodule.subset_span ⟨relGen R H k i P, ⟨k, i, P, rfl⟩, rfl⟩

def localizeSymbols : Symbols R H →ₗ[R] Symbols K (MvPolynomial.map (algebraMap R K) H) :=
  (Submodule.quotEquivOfEq _ _ (relations_localized K S H)).restrictScalars R ∘ₗ
    (relations R H).toLocalizedQuotient' K S (polesLinMap K)

instance localizeSymbols_isLocalizedModule : IsLocalizedModule S (localizeSymbols K S H) := by
  unfold localizeSymbols; infer_instance

theorem localizeSymbols_eq_specialize (x : Symbols R H) :
    localizeSymbols K S H x = specialize (algebraMap R K) H x := by
  refine Submodule.Quotient.induction_on _ x fun p ↦ ?_
  induction p using Finsupp.induction_linear with
  | zero =>
    change localizeSymbols K S H 0 = specialize (algebraMap R K) H 0
    simp
  | add p q hp hq =>
    change localizeSymbols K S H (Submodule.Quotient.mk p + Submodule.Quotient.mk q) =
      specialize (algebraMap R K) H (Submodule.Quotient.mk p + Submodule.Quotient.mk q)
    rw [map_add, map_add, hp, hq]
  | single k P =>
    change Submodule.Quotient.mk (polesLinMap K (Finsupp.single k P)) =
      specialize (algebraMap R K) H (symbol R H k P)
    rw [polesLinMap_single, specialize_symbol]
    rfl

theorem linearIndependent_localization {ι : Type*} (S : Submonoid R) [IsLocalization S K]
    (H : MvPolynomial (Fin 6) R) {v : ι → Symbols R H}
    (hv : LinearIndependent R v) :
    LinearIndependent K (fun i ↦ specialize (algebraMap R K) H (v i)) := by
  convert LinearIndependent.of_isLocalizedModule K S (localizeSymbols K S H) hv using 1
  ext i
  exact (localizeSymbols_eq_specialize K S H (v i)).symm

end LocalizationSymbols

/-- Coefficient base change on the symbol quotient. -/
abbrev baseChange := @specialize

/-- Base change sends each symbol to the corresponding symbol. -/
theorem map_symbol {R S : Type*} [CommRing R] [CommRing S] (θ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (k : ℕ) (P : MvPolynomial (Fin 6) R) :
    baseChange θ F (symbol R F k P) =
      symbol S (MvPolynomial.map θ F) k (MvPolynomial.map θ P) :=
  specialize_symbol θ F k P

/-- Base change intertwines compatible coefficient connections. -/
theorem map_connection {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℤ R] [Algebra ℤ S] (θ : R →+* S)
    (D : Derivation ℤ R R) (E : Derivation ℤ S S) (hD : ∀ a, E (θ a) = θ (D a))
    (F : MvPolynomial (Fin 6) R) (x : Symbols R F) :
    baseChange θ F (connection D F x) =
      connection E (MvPolynomial.map θ F) (baseChange θ F x) :=
  specialize_connection θ D E hD F x

section RationalRealization

variable (F : Type*) [Field F]

/-- Spatial partial derivative `∂_i` extended to the six-variable rational function field `F(z)`. -/
def spatialPartial (i : Fin 6) :
    Derivation ℤ (FractionRing (MvPolynomial (Fin 6) F))
      (FractionRing (MvPolynomial (Fin 6) F)) :=
  retagIntDeriv (i1 := Ring.toIntAlgebra _)
    (ResidueCalculus.extendRingDerivation (P := MvPolynomial (Fin 6) F)
      (L := FractionRing (MvPolynomial (Fin 6) F))
      (@pderivInt F (Fin 6) _ _ (Ring.toIntAlgebra _) i))

@[simp] theorem spatialPartial_algebraMap (i : Fin 6) (P : MvPolynomial (Fin 6) F) :
    spatialPartial F i (algebraMap (MvPolynomial (Fin 6) F) _ P) =
      algebraMap (MvPolynomial (Fin 6) F) _ (pderiv i P) := by
  unfold spatialPartial
  rw [retagIntDeriv_apply, ResidueCalculus.extendRingDerivation_apply, pderivInt_apply]

theorem spatialPartial_smul (i : Fin 6) (a : F) (x : FractionRing (MvPolynomial (Fin 6) F)) :
    spatialPartial F i (algebraMap F _ a * x) =
      algebraMap F _ a * spatialPartial F i x := by
  have ha : algebraMap F (FractionRing (MvPolynomial (Fin 6) F)) a =
      algebraMap (MvPolynomial (Fin 6) F) _ (C a) := rfl
  rw [ha, (spatialPartial F i).leibniz, spatialPartial_algebraMap, pderiv_C, map_zero,
    smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

/-- Ordinary rational divergence. -/
def div {K : Type*} [Field K] (W : Fin 6 → FractionRing (MvPolynomial (Fin 6) K)) :
    FractionRing (MvPolynomial (Fin 6) K) :=
  ∑ i : Fin 6, spatialPartial K i (W i)

/-- Divergence is linear over the coefficient field. -/
def divLin (K : Type*) [Field K] :
    (Fin 6 → FractionRing (MvPolynomial (Fin 6) K)) →ₗ[K]
      FractionRing (MvPolynomial (Fin 6) K) where
  toFun := div
  map_add' W V := by simp [div, map_add, Finset.sum_add_distrib]
  map_smul' a W := by
    simp only [div, Pi.smul_apply, Algebra.smul_def, spatialPartial_smul,
      Finset.mul_sum, RingHom.id_apply]

def divRange (K : Type*) [Field K] :
    Submodule K (FractionRing (MvPolynomial (Fin 6) K)) := LinearMap.range (divLin K)

/-- Fractions whose denominators are relatively prime to the hypersurface.
For a prime hypersurface this is its local ring inside the spatial function field. -/
def regularSubmodule {K : Type*} [Field K] (F : MvPolynomial (Fin 6) K) :
    Submodule K (FractionRing (MvPolynomial (Fin 6) K)) :=
  Submodule.span K {x | ∃ P D : MvPolynomial (Fin 6) K,
    D ≠ 0 ∧ IsRelPrime F D ∧
      x = algebraMap _ (FractionRing (MvPolynomial (Fin 6) K)) P /
        algebraMap _ (FractionRing (MvPolynomial (Fin 6) K)) D}

/-- The span defining regular forms consists exactly of single admissible fractions. -/
theorem mem_regularSubmodule_iff {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K) (x : FractionRing (MvPolynomial (Fin 6) K)) :
    x ∈ regularSubmodule F ↔ ∃ P D : MvPolynomial (Fin 6) K,
      D ≠ 0 ∧ IsRelPrime F D ∧
        x = algebraMap _ (FractionRing (MvPolynomial (Fin 6) K)) P /
          algebraMap _ (FractionRing (MvPolynomial (Fin 6) K)) D := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, 1, one_ne_zero, isRelPrime_one_right, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, D, hD, hFD, rfl⟩ := hx
      obtain ⟨Q, E, hE, hFE, rfl⟩ := hy
      refine ⟨P * E + Q * D, D * E, mul_ne_zero hD hE, hFD.mul_right hFE, ?_⟩
      have hd : algebraMap (MvPolynomial (Fin 6) K)
          (FractionRing (MvPolynomial (Fin 6) K)) D ≠ 0 :=
        fun h ↦ hD (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
      have he : algebraMap (MvPolynomial (Fin 6) K)
          (FractionRing (MvPolynomial (Fin 6) K)) E ≠ 0 :=
        fun h ↦ hE (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
      simp only [map_add, map_mul]
      field_simp
    | smul a x _ hx =>
      obtain ⟨P, D, hD, hFD, rfl⟩ := hx
      refine ⟨C a * P, D, hD, hFD, ?_⟩
      simp only [Algebra.smul_def, map_mul]
      have hc : algebraMap (MvPolynomial (Fin 6) K)
          (FractionRing (MvPolynomial (Fin 6) K)) (C a) =
          algebraMap K (FractionRing (MvPolynomial (Fin 6) K)) a := rfl
      rw [hc]
      ring
  · intro hx
    exact Submodule.subset_span hx

/-- Rational functions regular along the hypersurface, with relatively prime denominator. -/
def regularAlong {K : Type*} [Field K] (F : MvPolynomial (Fin 6) K) :
    Set (FractionRing (MvPolynomial (Fin 6) K)) := regularSubmodule F

/-- Rational top forms modulo divergences and forms regular along the hypersurface. -/
abbrev RationalQuotient {K : Type*} [Field K] (F : MvPolynomial (Fin 6) K) :=
  FractionRing (MvPolynomial (Fin 6) K) ⧸ (divRange K ⊔ regularSubmodule F)

/-- Index `k` realizes as the normalized form `k! P / F^(k+1)`. -/
def rawRationalRealize {K : Type*} [Field K] (F : MvPolynomial (Fin 6) K) :
    Poles K →ₗ[K] FractionRing (MvPolynomial (Fin 6) K) :=
  Finsupp.lsum K fun k ↦
    { toFun := fun P ↦
        (k.factorial : FractionRing (MvPolynomial (Fin 6) K)) *
          algebraMap (MvPolynomial (Fin 6) K) _ P /
          (algebraMap (MvPolynomial (Fin 6) K) _ F) ^ (k + 1)
      map_add' := fun P Q ↦ by simp only [map_add]; ring
      map_smul' := fun a P ↦ by
        simp only [RingHom.id_apply, map_mul, Algebra.smul_def]
        change _ * (algebraMap K _ a * _) / _ = algebraMap K _ a * (_ * _ / _)
        ring }

@[simp] theorem rawRationalRealize_single {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K) (k : ℕ) (P : MvPolynomial (Fin 6) K) :
    rawRationalRealize F (Finsupp.single k P) =
      (k.factorial : FractionRing (MvPolynomial (Fin 6) K)) *
        algebraMap (MvPolynomial (Fin 6) K) _ P /
        (algebraMap (MvPolynomial (Fin 6) K) _ F) ^ (k + 1) := by
  simp [rawRationalRealize]

/-- Differentiation of the ordinary normalized pole form, in every characteristic. -/
theorem deriv_normalized {L : Type*} [Field L] [Algebra ℤ L]
    (D : Derivation ℤ L L) (x y : L) (hx : x ≠ 0) (k : ℕ) :
    D ((k.factorial : L) * y / x ^ (k + 1)) =
      (k.factorial : L) * D y / x ^ (k + 1) -
        ((k + 1).factorial : L) * (y * D x) / x ^ (k + 2) := by
  rw [Derivation.leibniz_div, D.leibniz, Derivation.map_natCast,
    Derivation.leibniz_pow, Nat.factorial_succ]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_zero, add_zero,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hx]
  simp only [pow_succ]
  ring

theorem rawRationalRealize_relGen_mem {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K) (hF : F ≠ 0)
    (k : ℕ) (i : Fin 6) (Q : MvPolynomial (Fin 6) K) :
    rawRationalRealize F (relGen K F k i Q) ∈ divRange K := by
  classical
  have hF0 : algebraMap (MvPolynomial (Fin 6) K)
      (FractionRing (MvPolynomial (Fin 6) K)) F ≠ 0 :=
    fun h ↦ hF (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  let w : FractionRing (MvPolynomial (Fin 6) K) :=
    -((k.factorial : FractionRing (MvPolynomial (Fin 6) K)) *
      algebraMap (MvPolynomial (Fin 6) K) _ Q /
      (algebraMap (MvPolynomial (Fin 6) K) _ F) ^ (k + 1))
  refine ⟨Pi.single i w, ?_⟩
  change div (Pi.single i w) = _
  rw [div, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, w, map_neg,
      deriv_normalized (spatialPartial K i) _ _ hF0, spatialPartial_algebraMap,
      relGen, map_sub, rawRationalRealize_single, map_mul]
    ring
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- Rational realization of ordinary symbols. -/
def rationalRealize {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K) (hF : F ≠ 0) :
    Symbols K F →ₗ[K] RationalQuotient F :=
  Submodule.liftQ (relations K F)
    (((divRange K ⊔ regularSubmodule F).mkQ).comp (rawRationalRealize F)) (by
      rw [relations, Submodule.span_le]
      rintro _ ⟨k, i, Q, rfl⟩
      change (divRange K ⊔ regularSubmodule F).mkQ
        (rawRationalRealize F (relGen K F k i Q)) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ((show divRange K ≤ divRange K ⊔ regularSubmodule F from le_sup_left)
          (rawRationalRealize_relGen_mem F hF k i Q)))

@[simp] theorem rationalRealize_symbol {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K) (hF : F ≠ 0) (k : ℕ) (P : MvPolynomial (Fin 6) K) :
    rationalRealize F hF (symbol K F k P) =
      Submodule.Quotient.mk
        ((k.factorial : FractionRing (MvPolynomial (Fin 6) K)) *
          algebraMap (MvPolynomial (Fin 6) K) _ P /
          (algebraMap (MvPolynomial (Fin 6) K) _ F) ^ (k + 1)) := by
  change (divRange K ⊔ regularSubmodule F).mkQ
    (rawRationalRealize F (Finsupp.single k P)) = _
  rw [rawRationalRealize_single]
  rfl

/-- Kernel of the rational realization of the orbit frame. -/
def frameKernel {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K) (hF : F ≠ 0) : Submodule K (Label → K) :=
  LinearMap.ker ((rationalRealize F hF).comp (vectorRealize F))

/-- Explicit normalized rational representative of an orbit-frame vector. -/
def rationalFrame {K : Type*} [Field K] (F : MvPolynomial (Fin 6) K)
    (v : Label → K) : FractionRing (MvPolynomial (Fin 6) K) :=
  ∑ s : Label, v s •
    (((labelPole s - 1).factorial : FractionRing (MvPolynomial (Fin 6) K)) *
      algebraMap (MvPolynomial (Fin 6) K) _ (orbitPoly K (labelTuple s)) /
      (algebraMap (MvPolynomial (Fin 6) K) _ F) ^ (labelPole s - 1 + 1))

theorem rationalRealize_vectorRealize {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K) (hF : F ≠ 0) (v : Label → K) :
    rationalRealize F hF (vectorRealize F v) =
      (divRange K ⊔ regularSubmodule F).mkQ (rationalFrame F v) := by
  simp only [vectorRealize, rationalFrame, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, map_smul, basisSymbol, rationalRealize_symbol, Submodule.mkQ_apply]

theorem mem_frameKernel_iff {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K) (hF : F ≠ 0) (v : Label → K) :
    v ∈ frameKernel F hF ↔
      ∃ (W : Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
        (r : FractionRing (MvPolynomial (Fin 6) K)),
        r ∈ regularSubmodule F ∧ rationalFrame F v = div W + r := by
  change rationalRealize F hF (vectorRealize F v) = 0 ↔ _
  rw [rationalRealize_vectorRealize, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro h
    obtain ⟨a, ⟨W, hW⟩, r, hr, h⟩ := Submodule.mem_sup.mp h
    exact ⟨W, r, hr, h.symm.trans (congrArg (· + r) hW.symm)⟩
  · rintro ⟨W, r, hr, h⟩
    exact Submodule.mem_sup.mpr ⟨div W, ⟨W, rfl⟩, r, hr, h.symm⟩

/-- Spatial differentiation preserves fractions regular along a hypersurface. -/
theorem spatialPartial_regular {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K) (i : Fin 6)
    {x : FractionRing (MvPolynomial (Fin 6) K)} (hx : x ∈ regularSubmodule F) :
    spatialPartial K i x ∈ regularSubmodule F := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, D, hD, hFD, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨pderiv i P * D - P * pderiv i D, D ^ 2,
      pow_ne_zero 2 hD, hFD.pow_right, ?_⟩
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul, spatialPartial_algebraMap, map_sub, map_mul, map_pow]
    ring
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (regularSubmodule F).add_mem hx hy
  | smul a x _ hd =>
    rw [Algebra.smul_def, spatialPartial_smul]
    simpa only [Algebra.smul_def] using (regularSubmodule F).smul_mem a hd

/-- Spatial rational partials commute after extension to the fraction field. -/
theorem spatialPartial_commute (K : Type*) [Field K] (i j : Fin 6) :
    Function.Commute (spatialPartial K i) (spatialPartial K j) := by
  intro x
  unfold spatialPartial
  simp only [retagIntDeriv_apply]
  exact ResidueCalculus.extendRingDerivation_commute
    (@pderivInt K (Fin 6) _ _ (Ring.toIntAlgebra _) i)
    (@pderivInt K (Fin 6) _ _ (Ring.toIntAlgebra _) j)
    (commute_pderiv i j) x

/-- Divergence of a skew potential, the rational Koszul correction. -/
def curl {K : Type*} [Field K]
    (A : Fin 6 → Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
    (i : Fin 6) : FractionRing (MvPolynomial (Fin 6) K) :=
  ∑ j : Fin 6, spatialPartial K j (A i j)

/-- A skew potential has identically zero double divergence. -/
theorem div_curl {K : Type*} [Field K] [CharZero K]
    (A : Fin 6 → Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
    (hA : ∀ i j, A i j = -A j i) : div (curl A) = 0 := by
  have he : div (curl A) = -div (curl A) := by
    simp only [div, curl, map_sum]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change spatialPartial K j (spatialPartial K i (A j i)) =
      -(spatialPartial K i (spatialPartial K j (A i j)))
    calc
      _ = spatialPartial K j (spatialPartial K i (-A i j)) :=
        congrArg (fun x ↦ spatialPartial K j (spatialPartial K i x)) (hA j i)
      _ = _ := by rw [map_neg, map_neg, spatialPartial_commute K j i]
  have htwo : (2 : FractionRing (MvPolynomial (Fin 6) K)) * div (curl A) = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- A Koszul correction lowers a primitive's pole by one without changing its divergence.
The decomposition hypothesis is the usual skew-syzygy output of Koszul exactness. -/
theorem koszul_pole_lowering {K : Type*} [Field K] [CharZero K]
    (F : MvPolynomial (Fin 6) K) (hF : F ≠ 0) (k : ℕ)
    (N V : Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
    (A : Fin 6 → Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
    (hA : ∀ i j, A i j = -A j i)
    (hN : ∀ i, N i = algebraMap (MvPolynomial (Fin 6) K) _ F * V i +
      ∑ j : Fin 6, A i j * algebraMap (MvPolynomial (Fin 6) K) _ (pderiv j F)) :
    div (fun i ↦ N i / (algebraMap (MvPolynomial (Fin 6) K)
      (FractionRing (MvPolynomial (Fin 6) K)) F) ^ (k + 2)) =
    div (fun i ↦ (V i + curl A i / ((k + 1 : ℕ) : FractionRing (MvPolynomial (Fin 6) K))) /
      (algebraMap (MvPolynomial (Fin 6) K)
        (FractionRing (MvPolynomial (Fin 6) K)) F) ^ (k + 1)) := by
  let L := FractionRing (MvPolynomial (Fin 6) K)
  let f : L := algebraMap (MvPolynomial (Fin 6) K) L F
  have hf : f ≠ 0 :=
    fun h ↦ hF (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hk : ((k + 1 : ℕ) : L) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  let B : Fin 6 → Fin 6 → L := fun i j ↦ A i j / f ^ (k + 1)
  have hB : ∀ i j, B i j = -B j i := by
    intro i j
    dsimp [B]
    rw [hA i j, neg_div]
  have hrow (i : Fin 6) : N i / f ^ (k + 2) =
      (V i + curl A i / ((k + 1 : ℕ) : L)) / f ^ (k + 1) -
        curl B i / ((k + 1 : ℕ) : L) := by
    have hterm (j : Fin 6) : spatialPartial K j (B i j) =
        spatialPartial K j (A i j) / f ^ (k + 1) -
          ((k + 1 : ℕ) : L) *
            (A i j * algebraMap (MvPolynomial (Fin 6) K) L (pderiv j F)) /
              f ^ (k + 2) := by
      dsimp [B]
      rw [Derivation.leibniz_div, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      rw [show spatialPartial K j f =
        algebraMap (MvPolynomial (Fin 6) K) L (pderiv j F) from
          spatialPartial_algebraMap K j F]
      field_simp [hf]
      simp only [pow_succ]
      ring
    rw [hN i]
    simp only [curl, hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    change (f * V i + _) / _ = _
    field_simp [hf, hk]
    simp only [pow_succ]
    ring
  have hc : ∀ i, spatialPartial K i (curl B i / ((k + 1 : ℕ) : L)) =
      spatialPartial K i (curl B i) / ((k + 1 : ℕ) : L) := by
    intro i
    rw [Derivation.leibniz_div_const _ _ _ (Derivation.map_natCast _ _)]
    simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
  change div (fun i ↦ N i / f ^ (k + 2)) = _
  simp only [div, hrow, map_sub, hc, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [show (∑ i : Fin 6, spatialPartial K i (curl B i)) = 0 from div_curl B hB]
  simp [f, L]

/-- With regular Koszul coefficients, the lowered primitive has regular numerators. -/
theorem koszul_pole_lowering_regular {K : Type*} [Field K] [CharZero K]
    (F : MvPolynomial (Fin 6) K) (hF : F ≠ 0) (k : ℕ)
    (N V : Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
    (A : Fin 6 → Fin 6 → FractionRing (MvPolynomial (Fin 6) K))
    (hA : ∀ i j, A i j = -A j i)
    (hN : ∀ i, N i = algebraMap (MvPolynomial (Fin 6) K) _ F * V i +
      ∑ j : Fin 6, A i j * algebraMap (MvPolynomial (Fin 6) K) _ (pderiv j F))
    (hV : ∀ i, V i ∈ regularSubmodule F)
    (hreg : ∀ i j, A i j ∈ regularSubmodule F) :
    ∃ M : Fin 6 → FractionRing (MvPolynomial (Fin 6) K),
      (∀ i, M i ∈ regularSubmodule F) ∧
      div (fun i ↦ N i / (algebraMap (MvPolynomial (Fin 6) K)
        (FractionRing (MvPolynomial (Fin 6) K)) F) ^ (k + 2)) =
      div (fun i ↦ M i / (algebraMap (MvPolynomial (Fin 6) K)
        (FractionRing (MvPolynomial (Fin 6) K)) F) ^ (k + 1)) := by
  refine ⟨fun i ↦ V i + curl A i /
    ((k + 1 : ℕ) : FractionRing (MvPolynomial (Fin 6) K)), ?_,
      koszul_pole_lowering F hF k N V A hA hN⟩
  intro i
  apply (regularSubmodule F).add_mem (hV i)
  have hc : curl A i ∈ regularSubmodule F :=
    (regularSubmodule F).sum_mem fun j _ ↦ spatialPartial_regular F j (hreg i j)
  have hs := (regularSubmodule F).smul_mem (((k + 1 : ℕ) : K)⁻¹) hc
  simpa only [Algebra.smul_def, map_inv₀, map_natCast, div_eq_mul_inv, mul_comm] using hs

end RationalRealization

section GenericConnectionStability

abbrev ParamPoly := MvPolynomial (Fin 40) ℂ
abbrev GenericField := FractionRing ParamPoly
abbrev GenericSpatialPoly := MvPolynomial (Fin 6) GenericField
abbrev GenericSpatialRat := FractionRing GenericSpatialPoly

def genericF : GenericSpatialPoly :=
  MvPolynomial.map (algebraMap ParamPoly GenericField) (universalF ℂ)

theorem fermatF_ne_zero (R : Type*) [CommRing R] [Nontrivial R] : fermatF R ≠ 0 := by
  intro h
  have he := congrArg (fun P ↦ P.coeff (Finsupp.single (0 : Fin 6) 6)) h
  simp [fermatF, coeff_X_pow, Finsupp.single_eq_single_iff,
    Fin.sum_univ_succ] at he

theorem universalF_ne_zero : universalF ℂ ≠ 0 := by
  intro h
  have hf := congrArg (MvPolynomial.map (MvPolynomial.eval (fermatPoint ℂ))) h
  rw [map_universalF_fermat ℂ, map_zero] at hf
  exact fermatF_ne_zero ℂ hf

theorem genericF_ne_zero : genericF ≠ 0 := by
  intro h
  exact universalF_ne_zero (MvPolynomial.map_injective (algebraMap ParamPoly GenericField)
    (IsFractionRing.injective ParamPoly GenericField) (h.trans (map_zero _).symm))

/-- Kernel of the ordinary rational orbit frame, modulo regular forms and divergences. -/
def genericFrameKernel : Submodule GenericField (Label → GenericField) :=
  frameKernel genericF genericF_ne_zero

theorem mem_genericFrameKernel_iff (v : Label → GenericField) :
    v ∈ genericFrameKernel ↔ ∃ (W : Fin 6 → GenericSpatialRat) (r : GenericSpatialRat),
      r ∈ regularSubmodule genericF ∧ rationalFrame genericF v = div W + r :=
  mem_frameKernel_iff genericF genericF_ne_zero v

/-- Parameter partial derivative `∂_e` on `GenericField`. -/
def genericPartial (e : Fin 40) : Derivation ℤ GenericField GenericField :=
  retagIntDeriv (i1 := Ring.toIntAlgebra _)
    (ResidueCalculus.extendRingDerivation (P := ParamPoly) (L := GenericField)
      (@pderivInt ℂ (Fin 40) _ _ (Ring.toIntAlgebra _) e))

@[simp] theorem genericPartial_algebraMap (e : Fin 40) (p : ParamPoly) :
    genericPartial e (algebraMap ParamPoly GenericField p) =
      algebraMap ParamPoly GenericField (pderiv e p) := by
  unfold genericPartial
  rw [retagIntDeriv_apply, ResidueCalculus.extendRingDerivation_apply, pderivInt_apply]

/-- Coefficientwise parameter partial `∂_e` extended to `GenericSpatialRat = K(z)`. -/
def spatialParamPartial (e : Fin 40) : Derivation ℤ GenericSpatialRat GenericSpatialRat :=
  retagIntDeriv (i1 := Ring.toIntAlgebra _)
    (ResidueCalculus.extendRingDerivation (P := GenericSpatialPoly) (L := GenericSpatialRat)
      (@coefficientDerivation GenericField (Fin 6) _ _ (Ring.toIntAlgebra _) (genericPartial e)))

@[simp] theorem spatialParamPartial_algebraMap (e : Fin 40) (P : GenericSpatialPoly) :
    spatialParamPartial e (algebraMap GenericSpatialPoly GenericSpatialRat P) =
      algebraMap GenericSpatialPoly GenericSpatialRat
        (coefficientDerivation (genericPartial e) P) := by
  unfold spatialParamPartial
  rw [retagIntDeriv_apply, ResidueCalculus.extendRingDerivation_apply]
  apply congrArg (algebraMap GenericSpatialPoly GenericSpatialRat)
  ext m
  simp only [coefficientDerivation_coeff]

theorem spatialParamPartial_commute_spatialPartial (e : Fin 40) (i : Fin 6) :
    Function.Commute (spatialParamPartial e) (spatialPartial GenericField i) := by
  intro x
  unfold spatialParamPartial spatialPartial
  simp only [retagIntDeriv_apply]
  exact ResidueCalculus.extendRingDerivation_commute
    (@coefficientDerivation GenericField (Fin 6) _ _ (Ring.toIntAlgebra _) (genericPartial e))
    (@pderivInt GenericField (Fin 6) _ _ (Ring.toIntAlgebra _) i)
    (fun P ↦ @coefficientDerivation_commute_pderiv GenericField (Fin 6) _ _ _ (Ring.toIntAlgebra _)
      (genericPartial e) i P) x

/-- Parameter differentiation preserves fractions regular along the hypersurface.
Relative primality is sufficient, without an irreducibility hypothesis. -/
theorem spatialParamPartial_regular (e : Fin 40) {x : GenericSpatialRat}
    (hx : x ∈ regularSubmodule genericF) :
    spatialParamPartial e x ∈ regularSubmodule genericF := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, D, hD, hFD, rfl⟩ := hx
    have hD0 : algebraMap GenericSpatialPoly GenericSpatialRat D ≠ 0 :=
      fun h ↦ hD (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    apply Submodule.subset_span
    refine ⟨coefficientDerivation (genericPartial e) P * D -
      P * coefficientDerivation (genericPartial e) D, D ^ 2,
      pow_ne_zero 2 hD, hFD.pow_right, ?_⟩
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul, spatialParamPartial_algebraMap, map_sub, map_mul, map_pow]
    ring
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (regularSubmodule genericF).add_mem hx hy
  | smul a x hx hd =>
    rw [Algebra.smul_def, (spatialParamPartial e).leibniz]
    exact (regularSubmodule genericF).add_mem
      (by simpa only [smul_eq_mul, Algebra.smul_def] using
        (regularSubmodule genericF).smul_mem a hd)
      (by
        have ha : spatialParamPartial e (algebraMap GenericField GenericSpatialRat a) =
            algebraMap GenericField GenericSpatialRat (genericPartial e a) := by
          change spatialParamPartial e
            (algebraMap GenericSpatialPoly GenericSpatialRat (C a)) = _
          rw [spatialParamPartial_algebraMap, coefficientDerivation_C]
          rfl
        rw [ha, smul_eq_mul, mul_comm]
        simpa only [Algebra.smul_def] using
          (regularSubmodule genericF).smul_mem (genericPartial e a) hx)

/-- Parameter partials commute with ordinary divergence. -/
theorem div_spatialParamPartial (e : Fin 40) (W : Fin 6 → GenericSpatialRat) :
    div (fun i ↦ spatialParamPartial e (W i)) = spatialParamPartial e (div W) := by
  simp only [div, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (spatialParamPartial_commute_spatialPartial e i (W i)).symm

/-- Differentiation intertwines raw normalized poles and the connection. -/
theorem spatialParamPartial_rawRealize (e : Fin 40) (p : Poles GenericField) :
    spatialParamPartial e (rawRationalRealize genericF p) =
      rawRationalRealize genericF (rawConnection (genericPartial e) genericF p) := by
  have hF0 : algebraMap GenericSpatialPoly GenericSpatialRat genericF ≠ 0 :=
    fun h ↦ genericF_ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single k P =>
    simp only [rawRationalRealize_single, rawConnection_single, map_sub,
      deriv_normalized (spatialParamPartial e) _ _ hF0, spatialParamPartial_algebraMap,
      map_mul, show k + 1 + 1 = k + 2 by omega]

/-- The connection preserves the kernel of rational realization. -/
theorem rationalRealize_connection_zero (e : Fin 40) (x : Symbols GenericField genericF)
    (hx : rationalRealize genericF genericF_ne_zero x = 0) :
    rationalRealize genericF genericF_ne_zero
      (connection (genericPartial e) genericF x) = 0 := by
  refine Submodule.Quotient.induction_on _ x (fun p hp ↦ ?_) hx
  change (divRange GenericField ⊔ regularSubmodule genericF).mkQ
    (rawRationalRealize genericF p) = 0 at hp
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hp
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
  obtain ⟨W, hW⟩ := ha
  change (divRange GenericField ⊔ regularSubmodule genericF).mkQ
    (rawRationalRealize genericF (rawConnection (genericPartial e) genericF p)) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [← spatialParamPartial_rawRealize, ← hab, map_add]
  apply Submodule.mem_sup.mpr
  refine ⟨spatialParamPartial e a, ?_, spatialParamPartial e b,
    spatialParamPartial_regular e hb, rfl⟩
  refine ⟨fun i ↦ spatialParamPartial e (W i), ?_⟩
  change div (fun i ↦ spatialParamPartial e (W i)) = _
  rw [div_spatialParamPartial]
  exact congrArg (spatialParamPartial e) hW

/-- An intertwining connection matrix stabilizes the generic rational frame kernel. -/
theorem genericFrameKernel_stable (e : Fin 40)
    (B : Matrix Label Label GenericField)
    (hB : ∀ v : Label → GenericField,
      vectorRealize genericF (fun i ↦ genericPartial e (v i) + B.mulVec v i) =
        connection (genericPartial e) genericF (vectorRealize genericF v))
    (v : Label → GenericField) (hv : v ∈ genericFrameKernel) :
    (fun i ↦ genericPartial e (v i) + B.mulVec v i) ∈ genericFrameKernel := by
  change rationalRealize genericF genericF_ne_zero
    (vectorRealize genericF (fun i ↦ genericPartial e (v i) + B.mulVec v i)) = 0
  rw [hB v]
  exact rationalRealize_connection_zero e (vectorRealize genericF v) hv

end GenericConnectionStability

section GenericIrreducibility

private abbrev FlatVar := Fin 6 ⊕ Fin 40
private abbrev FlatPoly := MvPolynomial FlatVar ℂ

private def flatten : MvPolynomial (Fin 6) ParamPoly ≃ₐ[ℂ] FlatPoly :=
  (sumAlgEquiv ℂ (Fin 6) (Fin 40)).symm

private def flatRest : FlatPoly :=
  ∑ e : Fin 39, X (.inr e.succ) * rename Sum.inl (orbitPoly ℂ (E40 e.succ))

private theorem flatten_orbit (t : Tuple) :
    flatten (orbitPoly ParamPoly t) = rename Sum.inl (orbitPoly ℂ t) := by
  simp only [orbitPoly, monomial_toExp, map_sum, map_prod, map_pow,
    flatten, sumAlgEquiv_symm_X, rename_X]

private theorem orbitPoly_E40_zero : orbitPoly ℂ (E40 0) = X 5 ^ 6 := by
  have h : orbitFinset (E40 0) = {![0, 0, 0, 0, 0, 6]} := by decide +kernel
  rw [orbitPoly, h]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem orbitPoly_E40_three : orbitPoly ℂ (E40 3) = X 2 ^ 6 := by
  have h : orbitFinset (E40 3) = {![0, 0, 6, 0, 0, 0]} := by decide +kernel
  rw [orbitPoly, h]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem flatten_universalF : flatten (universalF ℂ) =
    (X (.inl 5) : FlatPoly) ^ 6 * X (.inr 0) + flatRest := by
  simp only [universalF, map_sum, map_mul, flatten_orbit]
  rw [Fin.sum_univ_succ]
  simp only [flatten, sumAlgEquiv_symm_C_X, orbitPoly_E40_zero, map_pow, rename_X]
  rw [mul_comm]
  rfl

private theorem flatRest_not_dvd : ¬ (X (.inl 5) : FlatPoly) ∣ flatRest := by
  classical
  let v : FlatVar → ℂ := Sum.elim (fun i ↦ if i = 2 then 1 else 0)
    (fun e ↦ if e = 3 then 1 else 0)
  have hr : eval v flatRest = 1 := by
    simp only [flatRest, map_sum, map_mul, eval_X]
    rw [Finset.sum_eq_single (2 : Fin 39)]
    · rw [show (2 : Fin 39).succ = (3 : Fin 40) from rfl, orbitPoly_E40_three]
      simp [v]
    · intro e _ he
      have he' : e.succ ≠ (3 : Fin 40) := by
        intro h
        apply he
        apply Fin.ext
        have hv := congrArg Fin.val h
        simpa using hv
      simp [v, he']
    · simp
  intro h
  have he := map_dvd (eval v) h
  rw [eval_X, hr] at he
  simp [v] at he

private theorem flatRest_no_parameter_zero : (.inr (0 : Fin 40) : FlatVar) ∉ flatRest.vars := by
  classical
  intro h
  obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h)
  rcases Finset.mem_union.mp (vars_mul _ _ he) with hX | hP
  · have h := (vars_X :
      (X (.inr e.succ) : FlatPoly).vars = {Sum.inr e.succ})
    rw [h, Finset.mem_singleton] at hX
    have he' := Sum.inr.inj hX
    have hv := congrArg Fin.val he'
    simp only [Fin.val_zero, Fin.val_succ] at hv
    omega
  · obtain ⟨_, _, he'⟩ := mem_vars_rename _ _ hP
    cases he'

/-- The universal sextic is irreducible: it is primitive and linear in parameter zero. -/
theorem universalF_irreducible : Irreducible (universalF ℂ) := by
  have hp : Prime (X (.inl (5 : Fin 6)) : FlatPoly) := prime_X
  have hrel : IsRelPrime ((X (.inl 5) : FlatPoly) ^ 6) flatRest :=
    (hp.irreducible.isRelPrime_iff_not_dvd.mpr flatRest_not_dvd).pow_left
  apply Irreducible.of_map (f := flatten)
  rw [flatten_universalF]
  apply irreducible_mul_X_add _ _ (.inr 0) (pow_ne_zero 6 (X_ne_zero _)) _
    flatRest_no_parameter_zero hrel
  intro h
  have h' := vars_pow (X (.inl (5 : Fin 6)) : FlatPoly) 6 h
  simp only [vars_X, Finset.mem_singleton] at h'
  cases h'

private theorem orbitPoly_constantCoeff {R : Type*} [CommRing R] (t : Tuple)
    (ht : totalDeg t ≠ 0) : constantCoeff (orbitPoly R t) = 0 := by
  classical
  simp only [orbitPoly, map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  have hd : totalDeg a = totalDeg t := by
    simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · rfl
    · simp [totalDeg, sw0]; omega
    · simp [totalDeg, sw1]; omega
    · simp [totalDeg, sw0, sw1]; omega
  have ha0 : toExp a ≠ 0 := by
    intro h
    have ha' : a = 0 := by funext i; exact congrArg (fun m : Exp ↦ m i) h
    rw [ha'] at hd
    exact ht hd.symm
  simp only [constantCoeff_monomial, ite_eq_right ha0]

theorem universalF_constantCoeff : constantCoeff (universalF ℂ) = 0 := by
  simp only [universalF, map_sum, map_mul]
  apply Finset.sum_eq_zero
  intro e _
  rw [orbitPoly_constantCoeff _ (by rw [E40_deg]; decide), mul_zero]

theorem genericF_not_isUnit : ¬ IsUnit genericF := by
  intro h
  have hu := h.map (constantCoeff : GenericSpatialPoly →+* GenericField)
  rw [genericF, constantCoeff_map, universalF_constantCoeff, map_zero] at hu
  exact not_isUnit_zero hu

attribute [local instance] algebraMvPolynomial

/-- Irreducibility persists after passing from the parameter ring to its fraction field. -/
theorem genericF_prime : Prime genericF := by
  let S : Submonoid (MvPolynomial (Fin 6) ParamPoly) := (nonZeroDivisors ParamPoly).map C
  have hI : (Ideal.span ({universalF ℂ} : Set (MvPolynomial (Fin 6) ParamPoly))).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime (irreducible_iff_prime.mp universalF_irreducible)
  have hd : Disjoint (S : Set (MvPolynomial (Fin 6) ParamPoly))
      (Ideal.span ({universalF ℂ} : Set (MvPolynomial (Fin 6) ParamPoly))) := by
    apply Set.disjoint_left.mpr
    intro x hx hxi
    obtain ⟨s, hs, rfl⟩ := hx
    have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
    have hdiv := (MvPolynomial.map (algebraMap ParamPoly GenericField)).map_dvd
      (Ideal.mem_span_singleton.mp hxi)
    have hsunit : IsUnit (MvPolynomial.map (algebraMap ParamPoly GenericField) (C s) :
        GenericSpatialPoly) := by
      rw [map_C]
      apply IsUnit.map C
      apply isUnit_iff_ne_zero.mpr
      exact fun h ↦ hs0 (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    exact genericF_not_isUnit (isUnit_of_dvd_unit hdiv hsunit)
  have hloc := IsLocalization.isPrime_of_isPrime_disjoint S GenericSpatialPoly
    (Ideal.span ({universalF ℂ} : Set (MvPolynomial (Fin 6) ParamPoly))) hI hd
  apply (Ideal.span_singleton_prime genericF_ne_zero).mp
  simpa only [Ideal.map_span, Set.image_singleton, algebraMap_def, genericF] using hloc

/-- The generic ordinary hypersurface is irreducible over the parameter function field. -/
theorem genericF_irreducible : Irreducible genericF := genericF_prime.irreducible

/-- At the generic prime, admissible denominators are exactly those not divisible by `F`. -/
theorem mem_genericRegular_iff (x : GenericSpatialRat) :
    x ∈ regularSubmodule genericF ↔ ∃ P D : GenericSpatialPoly,
      D ≠ 0 ∧ ¬ genericF ∣ D ∧
        x = algebraMap GenericSpatialPoly GenericSpatialRat P /
          algebraMap GenericSpatialPoly GenericSpatialRat D := by
  rw [mem_regularSubmodule_iff]
  simp only [genericF_irreducible.isRelPrime_iff_not_dvd]

end GenericIrreducibility

end QcrSymbols
