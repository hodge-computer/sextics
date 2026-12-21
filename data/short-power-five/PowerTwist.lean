import Proposal.PowerNormal
import HodgeComputer.Constructions.TwistedDeRham.Connection

/-!
# Pole symbols for the sparse sextic family

An ordinary rational primitive becomes a twisted primitive at twist one
after multiplication by the equation. The connection and its flatness
then control movement in each independent parameter.
-/

namespace Power.Twist

open MvPolynomial ResidueCalculus TwistedDeRham DoubleOctic.Directions
  Power.Grading

open Power.Labels Power.Family
noncomputable section

variable {F : Type*} [Field F]
variable (K : Type) [Field K] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

abbrev dx := PowerData.spatial

@[simp] theorem dx_map {K F : Type*} [Field K] [Field F] [Algebra (Poly K) F]
    [IsFractionRing (Poly K) F] (i : Fin 6) (p : Poly K) :
    dx K F i (algebraMap (Poly K) F p) = algebraMap (Poly K) F (partialD K i p) :=
  extendRingDerivation_apply (integerPartial i) p

abbrev Exact (H x : F) : Prop :=
  TwistedExact (1 : ℚ) (dx K F) H x

variable {K} {H x y : F}

/-- Spatially constant elements of the rational function field. -/
def inc (F : Type*) [Field F] [Algebra (Poly K) F] : K →+* F :=
  (algebraMap (Poly K) F).comp C

@[simp] theorem dx_inc (c : K) (i : Fin 6) : dx K F i (inc F c) = 0 := by
  simp [inc]

theorem Exact.mul (hx : Exact K H x) (c : K) : Exact K H (inc F c * x) :=
  hx.scale _ (dx_inc c)

theorem Exact.cancel (hx : Exact K H (inc F (K := K) 1 * x)) : Exact K H x := by
  simpa using hx

theorem Exact.unscale (c : K) (hc : c ≠ 0) (hx : Exact K H (inc F c * x)) : Exact K H x := by
  have h := hx.mul c⁻¹
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h

/-- The rational realization of a polynomial numerator at a specified pole. -/
def letter (H : F) (j : ℕ) : Poly K →+ F where
  toFun p := TwistedDeRham.symb (1 : ℚ) H j (algebraMap (Poly K) F p)
  map_zero' := by simp [TwistedDeRham.symb]
  map_add' p q := by simp [TwistedDeRham.symb, mul_add, add_div]

omit [IsFractionRing (Poly K) F] in
theorem letter_apply (j : ℕ) (p : Poly K) :
    letter H j p = TwistedDeRham.symb (1 : ℚ) H j (algebraMap (Poly K) F p) := rfl

omit [IsFractionRing (Poly K) F] in
theorem letter_smul (j : ℕ) (c : K) (p : Poly K) :
    letter H j (c • p) = inc F c * letter H j p := by
  rw [letter_apply, letter_apply, smul_eq_C_mul, map_mul, TwistedDeRham.symb, TwistedDeRham.symb,
    inc, RingHom.comp_apply]
  ring

omit [IsFractionRing (Poly K) F] in
theorem letter_monomial (j : ℕ) (c : K) (a : Exp) :
    letter H j (monomial a c) = inc F c * letter H j (monomial a (1 : K)) := by
  rw [← letter_smul, smul_monomial, smul_eq_mul, mul_one]

theorem lower [CharZero F] {f : Poly K} (h : H = algebraMap (Poly K) F f) (hH : H ≠ 0)
    (j : ℕ) (i : Fin 6) (B : Poly K) :
    Exact K H (letter H (j+1) (B * partialD K i f) - letter H j (partialD K i B)) := by
  subst H
  have he := (twistedExact_one (α := 1) (D := dx K F) (H := algebraMap (Poly K) F f) i
    (TwistedDeRham.symb (1 : ℚ) (algebraMap (Poly K) F f) j (algebraMap (Poly K) F B))).neg
  rw [TwistedDeRham.op_symb hH, dx_map, dx_map, neg_sub, ← map_mul] at he
  exact he

/-- Extend a parameter derivative by fixing all spatial coordinates. -/
def param (F : Type*) [Field F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]
    (d : Derivation ℤ K K) : Derivation ℤ F F :=
  extendRingDerivation (vertical d (σ := Fin 6))

theorem param_dx (d : Derivation ℤ K K) (i : Fin 6) :
    Function.Commute (param F d) (dx K F i) :=
  extendRingDerivation_commute (vertical d) (integerPartial i) (vertical_commute d i)

theorem param_letter [CharZero F] {f : Poly K} (h : H = algebraMap (Poly K) F f) (hH : H ≠ 0)
    (d : Derivation ℤ K K) (j : ℕ) (P : Poly K) :
    TwistedDeRham.op (1 : ℚ) H (param F d) (letter H j P) =
      letter H j (vertical d P) - letter H (j+1) (P * vertical d f) := by
  subst H
  have he (p : Poly K) : param F d (algebraMap (Poly K) F p) =
      algebraMap (Poly K) F (vertical d p) :=
    extendRingDerivation_apply (P := Poly K) (L := F) (vertical d) p
  rw [letter_apply, TwistedDeRham.op_symb hH, he, he, ← map_mul]
  rfl

section Universal

variable [Algebra (MvPolynomial Base ℚ) K] [IsFractionRing (MvPolynomial Base ℚ) K]
  [CharZero K]

def generic (K : Type) (F : Type*) [Field K] [Field F] [Algebra (MvPolynomial Base ℚ) K]
    [Algebra (Poly K) F] : F := algebraMap (Poly K) F (genericForm K)

theorem generic_ne : generic K F ≠ 0 := by
  have h := Power.Family.at_zero (DoubleOctic.Differential.free (ι := Base) (F := K))
  have h0 : Power.Normal.fermat ℚ ≠ 0 := by
    intro he
    have hx := Power.Normal.fermat_partial (K := ℚ) 0
    rw [he, map_zero] at hx
    exact (pow_ne_zero (Power.Normal.cap 0) (X_ne_zero _)) hx.symm
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (DoubleOctic.Specializes.Test.poly_nonzero _ h h0)

/-- A separated polynomial at the top pole of the three-step frame. -/
def Seed (K : Type) (F : Type*) [Field K] [Field F] [Algebra (MvPolynomial Base ℚ) K]
    [Algebra (Poly K) F] [IsFractionRing (Poly K) F] : Prop :=
  ∃ G : Poly K, Pure (18, 1, 0) G ∧ G ∉ gradient (universalForm K) ∧
    ∃ w : Fin 6 → F, (∑ i, PowerData.spatial K F i (w i)) =
      algebraMap (Poly K) F G / (algebraMap (Poly K) F (universalForm K)) ^ 4

/-- Uniform input for each rational realization of the universal sextic. -/
def SeedInput : Prop :=
  ∀ (K F : Type) [Field K] [CharZero K] [Algebra (MvPolynomial Base ℚ) K]
    [IsFractionRing (MvPolynomial Base ℚ) K] [Field F] [CharZero F]
    [Algebra (Poly K) F] [IsFractionRing (Poly K) F], Seed K F

end Universal
end
end Power.Twist
