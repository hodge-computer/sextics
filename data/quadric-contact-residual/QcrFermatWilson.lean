import Proposal.QcrMonomials
import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.CechHodge
import HodgeComputer.Constructions.CechDeRham.CartierPolynomial
import HodgeComputer.Constructions.CechDeRham.CartierEtale
import HodgeComputer.Constructions.CechDeRham.CechCartier
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Wilson
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

namespace QcrFermatWilson

open QcrMonomials
open scoped BigOperators

theorem B6_sum (a : Fin 33) : ∑ i : Fin 6, B6 a i = 6 := by
  fin_cases a <;> norm_num [B6, Fin.sum_univ_succ]

theorem B6_le_four (a : Fin 33) (i : Fin 6) : B6 a i ≤ 4 :=
  QcrMonomials.B6_le_four a i

theorem shifted_sum (e : Fin 6 → ℕ) (he : ∑ i, e i = 6) :
    ∑ i, (e i + 1) = 12 := by
  simp [Finset.sum_add_distrib, he]

theorem quotient_pos {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1) : 0 < q := by
  have := (Fact.out : p.Prime).two_le
  omega

theorem prime_div_six {p q : ℕ} (hq : p = 6 * q + 1) : p / 6 = q := by
  omega

theorem scaled_exponent_bounds {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (he : ∀ i, e i ≤ 4) (i : Fin 6) :
    0 < (e i + 1) * q ∧ (e i + 1) * q < p := by
  have := quotient_pos hq
  have := he i
  constructor <;> nlinarith

theorem scaled_exponent_sum {p q : ℕ} (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (he : ∑ i, e i = 6) :
    ∑ i, (e i + 1) * q = 2 * p - 2 := by
  rw [← Finset.sum_mul, shifted_sum e he]
  omega

theorem scaled_exponent_sum_twelve (q : ℕ) (e : Fin 6 → ℕ) (he : ∑ i, e i = 6) :
    ∑ i, (e i + 1) * q = 12 * q := by
  rw [← Finset.sum_mul, shifted_sum e he]

/-- The integral Fermat multinomial after removing its single factor of the characteristic. -/
def fermatMultinomial (p : ℕ) (e : Fin 6 → ℕ) : ℕ :=
  Nat.multinomial Finset.univ (fun i ↦ (e i + 1) * (p / 6)) / p

theorem shifted_ascFactorial_mod (p n : ℕ) :
    ((p + 1).ascFactorial n : ZMod p) = (n.factorial : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simpa [Nat.ascFactorial_succ, Nat.factorial_succ, Nat.add_comm] using
      congrArg (fun z : ZMod p ↦ (n + 1) * z) ih

theorem factorial_pred_pred_mod (p : ℕ) [Fact p.Prime] :
    ((p - 2).factorial : ZMod p) = 1 := by
  have hp := (Fact.out : p.Prime).two_le
  have h := ZMod.wilsons_lemma p
  rw [← Nat.mul_factorial_pred (show p - 1 ≠ 0 by omega), Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ p by omega), ZMod.natCast_self, Nat.cast_one, zero_sub,
    show p - 1 - 1 = p - 2 by omega] at h
  simpa only [neg_one_mul, neg_inj] using h

theorem factorial_div_prime (p n : ℕ) (hp : 0 < p) :
    (p + n).factorial / p = (p - 1).factorial * (p + 1).ascFactorial n := by
  rw [← Nat.factorial_mul_ascFactorial, ← Nat.mul_factorial_pred (Nat.ne_of_gt hp),
    mul_assoc, Nat.mul_div_cancel_left _ hp]

theorem double_factorial_div_prime_mod (p : ℕ) [Fact p.Prime] :
    ((2 * p - 2).factorial / p : ℕ) = (p - 1).factorial * (p + 1).ascFactorial (p - 2) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [show 2 * p - 2 = p + (p - 2) by omega]
  exact factorial_div_prime p (p - 2) (Fact.out : p.Prime).pos

theorem double_factorial_div_prime_cast (p : ℕ) [Fact p.Prime] :
    (((2 * p - 2).factorial / p : ℕ) : ZMod p) = -1 := by
  rw [double_factorial_div_prime_mod, Nat.cast_mul, shifted_ascFactorial_mod,
    ZMod.wilsons_lemma, factorial_pred_pred_mod, mul_one]

theorem scaled_factorial_product_ne_zero {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (he : ∀ i, e i ≤ 4) :
    (∏ i : Fin 6, (((e i + 1) * q).factorial : ZMod p)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial, not_le]
  exact (scaled_exponent_bounds hq e he i).2

theorem prime_dvd_fermat_multinomial {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (hsum : ∑ i, e i = 6)
    (he : ∀ i, e i ≤ 4) :
    p ∣ Nat.multinomial Finset.univ (fun i ↦ (e i + 1) * q) := by
  have hp := (Fact.out : p.Prime).two_le
  have hspec := Nat.multinomial_spec Finset.univ (fun i ↦ (e i + 1) * q)
  rw [scaled_exponent_sum hq e hsum] at hspec
  have hdiv : p ∣ (∏ i : Fin 6, ((e i + 1) * q).factorial) *
      Nat.multinomial Finset.univ (fun i ↦ (e i + 1) * q) := by
    rw [hspec]
    exact Nat.dvd_factorial (Fact.out : p.Prime).pos (by omega)
  have hden : ¬ p ∣ ∏ i : Fin 6, ((e i + 1) * q).factorial := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa only [Nat.cast_prod] using scaled_factorial_product_ne_zero hq e he
  exact ((Fact.out : p.Prime).dvd_mul.mp hdiv).resolve_left hden

/-- Clearing the factorial denominator is an equality of natural numbers before reduction. -/
theorem fermatMultinomial_mul_factorials {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (hsum : ∑ i, e i = 6)
    (he : ∀ i, e i ≤ 4) :
    (∏ i : Fin 6, ((e i + 1) * q).factorial) * fermatMultinomial p e =
      (2 * p - 2).factorial / p := by
  rw [fermatMultinomial, prime_div_six hq,
    ← Nat.mul_div_assoc _ (prime_dvd_fermat_multinomial hq e hsum he),
    Nat.multinomial_spec, scaled_exponent_sum hq e hsum]

theorem fermatMultinomial_mod_p {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (hsum : ∑ i, e i = 6)
    (he : ∀ i, e i ≤ 4) :
    (fermatMultinomial p e : ZMod p) =
      -(∏ i : Fin 6, (((e i + 1) * q).factorial : ZMod p))⁻¹ := by
  have h := congrArg (fun n : ℕ ↦ (n : ZMod p))
    (fermatMultinomial_mul_factorials hq e hsum he)
  rw [Nat.cast_mul, Nat.cast_prod, double_factorial_div_prime_cast] at h
  apply (mul_left_cancel₀ (scaled_factorial_product_ne_zero hq e he))
  rw [h, mul_neg, mul_inv_cancel₀ (scaled_factorial_product_ne_zero hq e he), neg_inj]

theorem fermatMultinomial_ne_zero {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (hsum : ∑ i, e i = 6)
    (he : ∀ i, e i ≤ 4) : (fermatMultinomial p e : ZMod p) ≠ 0 := by
  rw [fermatMultinomial_mod_p hq e hsum he]
  exact neg_ne_zero.mpr (inv_ne_zero (scaled_factorial_product_ne_zero hq e he))

theorem fermatMultinomial_perm (p : ℕ) (e : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 6)) :
    fermatMultinomial p (fun i ↦ e (σ i)) = fermatMultinomial p e := by
  unfold fermatMultinomial Nat.multinomial
  rw [Equiv.sum_comp σ (fun i ↦ (e i + 1) * (p / 6)),
    Equiv.prod_comp σ (fun i ↦ ((e i + 1) * (p / 6)).factorial)]

theorem fermatMultinomial_sw0 (p : ℕ) (e : Fin 6 → ℕ) :
    fermatMultinomial p (sw0 e) = fermatMultinomial p e := by
  have h : sw0 e = fun i ↦ e (Equiv.swap (0 : Fin 6) 3 i) := by
    funext i
    fin_cases i <;> simp [sw0, Equiv.swap_apply_def]
  rw [h, fermatMultinomial_perm]

theorem fermatMultinomial_sw1 (p : ℕ) (e : Fin 6 → ℕ) :
    fermatMultinomial p (sw1 e) = fermatMultinomial p e := by
  have h : sw1 e = fun i ↦ e (Equiv.swap (1 : Fin 6) 4 i) := by
    funext i
    fin_cases i <;> simp [sw1, Equiv.swap_apply_def]
  rw [h, fermatMultinomial_perm]

theorem fermatMultinomial_orbit_invariant (p : ℕ) (e f : Fin 6 → ℕ)
    (hf : f ∈ orbitFinset e) : fermatMultinomial p f = fermatMultinomial p e := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · rfl
  · exact fermatMultinomial_sw0 p e
  · exact fermatMultinomial_sw1 p e
  · rw [fermatMultinomial_sw0, fermatMultinomial_sw1]

/-- Every monomial in an orbit polynomial has the same divided multinomial coefficient. -/
theorem fermatMultinomial_orbitPoly_support (p : ℕ) (e : Fin 6 → ℕ)
    (d : Fin 6 →₀ ℕ) (hd : d ∈ (orbitPoly (ZMod p) e).support) :
    fermatMultinomial p (fun i ↦ d i) = fermatMultinomial p e := by
  classical
  unfold orbitPoly at hd
  obtain ⟨f, hf, hd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  have hdf := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  subst d
  exact fermatMultinomial_orbit_invariant p e f hf

theorem fermatCartierDet_ne_zero {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1) :
    (∏ a : Fin 33, (fermatMultinomial p (B6 a) : ZMod p)) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun a _ ↦
    fermatMultinomial_ne_zero hq (B6 a) (B6_sum a) (B6_le_four a)

/-- The diagonal matrix of the divided Fermat multinomial coefficients. -/
def fermatCartierMatrix (p : ℕ) : Matrix (Fin 33) (Fin 33) (ZMod p) :=
  Matrix.diagonal (fun a ↦ (fermatMultinomial p (B6 a) : ZMod p))

theorem fermatCartierMatrix_det (p : ℕ) :
    (fermatCartierMatrix p).det = ∏ a : Fin 33, (fermatMultinomial p (B6 a) : ZMod p) :=
  Matrix.det_diagonal

theorem fermat_cartier_diagonal_invertible {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) : IsUnit (fermatCartierMatrix p).det := by
  rw [isUnit_iff_ne_zero, fermatCartierMatrix_det]
  exact fermatCartierDet_ne_zero hq

/-- The index set for the thirty standard projective Fermat charts. -/
abbrev FermatChartIndex := {ia : Fin 6 × Fin 6 // ia.1 ≠ ia.2}

theorem fermatChartIndex_card : Fintype.card FermatChartIndex = 30 := by
  decide +kernel

/-- The four coordinates independent of the projective and implicit coordinates. -/
abbrev fermatCoordinateSet (i a : Fin 6) : Finset (Fin 6) :=
  (Finset.univ.erase a).erase i

theorem fermatCoordinateSet_card {i a : Fin 6} (hia : i ≠ a) :
    (fermatCoordinateSet i a).card = 4 := by
  simp [fermatCoordinateSet, Finset.card_erase_of_mem, hia]

theorem fermatCoordinateSet_sum {i a : Fin 6} (hia : i ≠ a) (e : Fin 6 → ℕ)
    (he : ∑ r, e r = 6) :
    (∑ r ∈ fermatCoordinateSet i a, (e r + 1)) + e i + e a = 10 := by
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
    (fun r ↦ e r + 1) (Finset.mem_univ a)
  have h₂ := Finset.sum_erase_add (Finset.univ.erase a : Finset (Fin 6))
    (fun r ↦ e r + 1) (show i ∈ Finset.univ.erase a by simp [hia])
  rw [shifted_sum e he] at h₁
  change (∑ r ∈ fermatCoordinateSet i a, (e r + 1)) + (e i + 1) = _ at h₂
  omega

/-- A Cartier residue requires at least this many copies of the corresponding sextic term. -/
theorem cartier_residue_lower_bound {p q e c : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (he : e ≤ 4) (hc : (e + 6 * c) % p = p - 1) :
    q * (e + 1) ≤ c := by
  have hp := (Fact.out : p.Prime).two_le
  have hd : p ∣ e + 6 * c + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hc, Nat.mod_eq_of_lt (show 1 < p by omega),
      Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.mod_self]
  obtain ⟨k, hk⟩ := hd
  have hkmod : k % 6 = e + 1 := by
    have hm := congrArg (fun n : ℕ ↦ n % 6) hk
    simp [hq, Nat.add_mod, Nat.mul_mod] at hm
    omega
  have hkge := Nat.mod_le k 6
  rw [hkmod] at hkge
  nlinarith

/-- No term in the Fermat top-form expansion has the four Cartier residue digits. -/
theorem fermat_top_no_cartier_monomial {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    (he : ∀ r, e r ≤ 4) {i a : Fin 6} (hia : i ≠ a) (c : Fin 6 → ℕ)
    (hbudget : ∑ r ∈ fermatCoordinateSet i a, c r ≤ q * (5 - e i)) :
    ¬ ∀ r ∈ fermatCoordinateSet i a, (e r + 6 * c r) % p = p - 1 := by
  intro hres
  have hlower := Finset.sum_le_sum fun r (hr : r ∈ fermatCoordinateSet i a) ↦
    cartier_residue_lower_bound hq (he r) (hres r hr)
  rw [← Finset.mul_sum] at hlower
  have hcoords := fermatCoordinateSet_sum hia e hsum
  have hpos := quotient_pos hq
  have hi := he i
  have ha := he a
  have hsub : 5 - e i + e i = 5 := Nat.sub_add_cancel (by omega)
  nlinarith

theorem six_ne_zero {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1) :
    (6 : ZMod p) ≠ 0 := by
  have hpos := quotient_pos hq
  exact fun h ↦ (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 6) (by omega : 6 < p))
    ((ZMod.natCast_eq_zero_iff 6 p).mp h)

theorem six_mul_neg_quotient {p q : ℕ} (hq : p = 6 * q + 1) :
    (6 : ZMod p) * -(q : ZMod p) = 1 := by
  have hcast : (6 : ZMod p) * q + 1 = 0 := by
    norm_cast
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (hq ▸ dvd_refl p)
  calc
    (6 : ZMod p) * -q = 1 - (6 * q + 1) := by ring
    _ = 1 := by rw [hcast]; simp

theorem six_isUnit {p q : ℕ} (hq : p = 6 * q + 1) : IsUnit (6 : ZMod p) :=
  IsUnit.of_mul_eq_one (-(q : ZMod p)) (six_mul_neg_quotient hq)

noncomputable section

open HodgeComputer.CechDeRham

abbrev FermatBase (p : ℕ) := MvPolynomial (Fin 4) (ZMod p)

/-- The equation in the implicit coordinate on a projective Fermat chart. -/
def fermatChartEquation (p : ℕ) : Polynomial (FermatBase p) :=
  Polynomial.X ^ 6 + Polynomial.C (1 + ∑ r : Fin 4, MvPolynomial.X r ^ 6)

theorem fermatChartEquation_monic (p : ℕ) : (fermatChartEquation p).Monic := by
  apply Polynomial.monic_X_pow_add_C
  norm_num

/-- The chart obtained by inverting its implicit coordinate. -/
abbrev fermatChartRing (p : ℕ) (_ia : FermatChartIndex) :=
  CartierSimpleAlgebra (fermatChartEquation p) Polynomial.X

def fermatChartImplicit (p : ℕ) (ia : FermatChartIndex) : fermatChartRing p ia :=
  CartierSimpleAlgebra.coordinate (fermatChartEquation p) Polynomial.X

theorem fermatChartImplicit_isUnit (p : ℕ) (ia : FermatChartIndex) :
    IsUnit (fermatChartImplicit p ia) := by
  simpa only [fermatChartImplicit, Polynomial.aeval_X] using
    CartierSimpleAlgebra.coordinate_unit (fermatChartEquation p) Polynomial.X

abbrev fermatChartCoordinates (p : ℕ) (ia : FermatChartIndex) :
    FermatBase p →ₐ[ZMod p] fermatChartRing p ia :=
  Algebra.algHom _ _ _

theorem fermatChartEquation_derivative (p : ℕ) :
    (fermatChartEquation p).derivative = 6 * Polynomial.X ^ 5 := by
  simpa only [Polynomial.C_ofNat] using
    (show (fermatChartEquation p).derivative = Polynomial.C 6 * Polynomial.X ^ 5 by
      simp [fermatChartEquation, Polynomial.derivative_pow])

theorem fermatChart_derivative_isUnit {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (ia : FermatChartIndex) :
    IsUnit (Polynomial.aeval (fermatChartImplicit p ia)
      (fermatChartEquation p).derivative) := by
  rw [fermatChartEquation_derivative]
  simp only [map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
  simpa only [map_ofNat] using ((six_isUnit hq).map
    (algebraMap (ZMod p) (fermatChartRing p ia))).mul
      ((fermatChartImplicit_isUnit p ia).pow 5)

/-- A standard étale presentation with localization polynomial exactly the implicit coordinate. -/
def fermatChartPair {p q : ℕ} (hq : p = 6 * q + 1) : StandardEtalePair (FermatBase p) where
  f := fermatChartEquation p
  monic_f := fermatChartEquation_monic p
  g := Polynomial.X
  cond := by
    refine ⟨Polynomial.C (MvPolynomial.C (-(q : ZMod p))), 0, 5, ?_⟩
    have h6 : (6 : Polynomial (FermatBase p)) *
        Polynomial.C (MvPolynomial.C (-(q : ZMod p))) = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using
        congrArg (fun z : ZMod p ↦ Polynomial.C (MvPolynomial.C z))
          (six_mul_neg_quotient hq)
    rw [fermatChartEquation_derivative, mul_zero, add_zero]
    calc
      6 * Polynomial.X ^ 5 * Polynomial.C (MvPolynomial.C (-(q : ZMod p))) =
          (6 * Polynomial.C (MvPolynomial.C (-(q : ZMod p)))) * Polynomial.X ^ 5 := by ring
      _ = Polynomial.X ^ 5 := by rw [h6, one_mul]

theorem fermatChart_isStandardEtale {p q : ℕ} (hq : p = 6 * q + 1)
    (ia : FermatChartIndex) : Algebra.IsStandardEtale (FermatBase p) (fermatChartRing p ia) :=
  Algebra.IsStandardEtale.of_equiv (fermatChartPair hq).equivAwayAdjoinRoot

theorem fermatChart_hasEtaleFrobSquare {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (ia : FermatChartIndex) :
    HasEtaleFrobSquare (ZMod p) p (fermatChartCoordinates p ia) := by
  apply hasEtaleFrobSquare_standardEtale (ZMod p) p (fermatChartCoordinates p ia)
  change @Algebra.IsStandardEtale (FermatBase p) (fermatChartRing p ia) _ _
    (algebraMap (FermatBase p) (fermatChartRing p ia)).toAlgebra
  rw [toAlgebra_algebraMap]
  exact fermatChart_isStandardEtale hq ia

/-- A fixed ordering of the four independent coordinates on each chart. -/
def fermatCoordinateEquiv (ia : FermatChartIndex) :
    Fin 4 ≃ {r : Fin 6 // r ∈ fermatCoordinateSet ia.val.1 ia.val.2} :=
  ((fermatCoordinateSet ia.val.1 ia.val.2).orderIsoOfFin
    (fermatCoordinateSet_card ia.property)).toEquiv

theorem fermatCoordinateEquiv_sum {M : Type*} [AddCommMonoid M]
    (ia : FermatChartIndex) (f : Fin 6 → M) :
    ∑ r : Fin 4, f (fermatCoordinateEquiv ia r).val =
      ∑ r ∈ fermatCoordinateSet ia.val.1 ia.val.2, f r := by
  rw [(fermatCoordinateEquiv ia).sum_comp (fun r ↦ f r.val), Finset.sum_coe_sort]

/-- The six homogeneous coordinates normalized by the chart's projective coordinate. -/
def fermatChartVariable (p : ℕ) (ia : FermatChartIndex) (r : Fin 6) :
    fermatChartRing p ia :=
  if ha : r = ia.val.2 then 1
  else if hi : r = ia.val.1 then fermatChartImplicit p ia
  else fermatChartCoordinates p ia
    (MvPolynomial.X ((fermatCoordinateEquiv ia).symm
      ⟨r, by simp [fermatCoordinateSet, ha, hi]⟩))

@[simp] theorem fermatChartVariable_projective (p : ℕ) (ia : FermatChartIndex) :
    fermatChartVariable p ia ia.val.2 = 1 := by
  simp [fermatChartVariable]

@[simp] theorem fermatChartVariable_implicit (p : ℕ) (ia : FermatChartIndex) :
    fermatChartVariable p ia ia.val.1 = fermatChartImplicit p ia := by
  simp [fermatChartVariable, ia.property]

@[simp] theorem fermatChartVariable_independent (p : ℕ) (ia : FermatChartIndex) (r : Fin 4) :
    fermatChartVariable p ia (fermatCoordinateEquiv ia r).val =
      fermatChartCoordinates p ia (MvPolynomial.X r) := by
  have hr := (fermatCoordinateEquiv ia r).property
  simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hr
  unfold fermatChartVariable
  rw [dite_eq_right hr.2, dite_eq_right hr.1]
  exact congrArg (fun s ↦ fermatChartCoordinates p ia (MvPolynomial.X s))
    ((fermatCoordinateEquiv ia).symm_apply_apply r)

theorem fermatChart_relation (p : ℕ) (ia : FermatChartIndex) :
    fermatChartImplicit p ia ^ 6 +
      (1 + ∑ r : Fin 4, fermatChartCoordinates p ia (MvPolynomial.X r) ^ 6) = 0 := by
  have h := CartierSimpleAlgebra.coordinate_relation (fermatChartEquation p) Polynomial.X
  change Polynomial.aeval (fermatChartImplicit p ia)
    (Polynomial.X ^ 6 + Polynomial.C (1 + ∑ r : Fin 4, MvPolynomial.X r ^ 6)) = 0 at h
  change fermatChartImplicit p ia ^ 6 +
    (1 + ∑ r : Fin 4, algebraMap (FermatBase p) (fermatChartRing p ia)
      (MvPolynomial.X r) ^ 6) = 0
  simpa only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    map_one, map_sum] using h

theorem fermatChart_sum_sixth_powers (p : ℕ) (ia : FermatChartIndex) :
    ∑ r : Fin 6, fermatChartVariable p ia r ^ 6 = 0 := by
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
    (fun r ↦ fermatChartVariable p ia r ^ 6) (Finset.mem_univ ia.val.2)
  have h₂ := Finset.sum_erase_add (Finset.univ.erase ia.val.2 : Finset (Fin 6))
    (fun r ↦ fermatChartVariable p ia r ^ 6)
    (show ia.val.1 ∈ Finset.univ.erase ia.val.2 by simp [ia.property])
  have hcoords := fermatCoordinateEquiv_sum ia (fun r ↦ fermatChartVariable p ia r ^ 6)
  simp only [fermatChartVariable_independent] at hcoords
  rw [← h₁, ← h₂, fermatChartVariable_projective, fermatChartVariable_implicit,
    one_pow, ← hcoords]
  convert fermatChart_relation p ia using 1
  ring

theorem fermatChart_fermatF (p : ℕ) (ia : FermatChartIndex) :
    MvPolynomial.eval₂Hom (algebraMap (ZMod p) (fermatChartRing p ia))
      (fermatChartVariable p ia) (fermatF (ZMod p)) = 0 := by
  simpa only [fermatF, map_sum, map_pow, MvPolynomial.eval₂Hom_X'] using
    fermatChart_sum_sixth_powers p ia

/-- An exponent occurring after expanding the polynomial part of a Fermat top form. -/
def fermatTopExponent (e : Fin 6 → ℕ) (ia : FermatChartIndex) (c : Fin 4 → ℕ) :
    Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun r ↦ e (fermatCoordinateEquiv ia r).val + 6 * c r)

theorem fermatTopExponent_not_digits {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    (he : ∀ r, e r ≤ 4) (ia : FermatChartIndex) (c : Fin 4 → ℕ)
    (hbudget : ∑ r, c r ≤ q * (5 - e ia.val.1)) :
    ¬ polyCartierDigits p Finset.univ (fermatTopExponent e ia c) := by
  intro hres
  have hlow (r : Fin 4) : q * (e (fermatCoordinateEquiv ia r).val + 1) ≤ c r := by
    apply cartier_residue_lower_bound hq (he _)
    have hr := hres r
    change (e (fermatCoordinateEquiv ia r).val + 6 * c r) % p =
      (if r ∈ (Finset.univ : Finset (Fin 4)) then p - 1 else 0) at hr
    simpa only [Finset.mem_univ, ite_true] using hr
  have hlower := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin 4))) ↦ hlow r)
  rw [← Finset.mul_sum] at hlower
  have hcoords := fermatCoordinateSet_sum ia.property e hsum
  rw [← fermatCoordinateEquiv_sum ia] at hcoords
  have hpos := quotient_pos hq
  have hi := he ia.val.1
  have ha := he ia.val.2
  have hsub : 5 - e ia.val.1 + e ia.val.1 = 5 := Nat.sub_add_cancel (by omega)
  nlinarith

theorem fermatTopMonomial_cartier_zero {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    (he : ∀ r, e r ≤ 4) (ia : FermatChartIndex) (c : Fin 4 → ℕ)
    (hbudget : ∑ r, c r ≤ q * (5 - e ia.val.1)) (z : ZMod p) :
    polyCartier (ZMod p) p 4 4
      (MvPolynomial.monomial (fermatTopExponent e ia c) z •
        polyFormBasis (ZMod p) 4 4 (polyTopIndex 4)) = 0 := by
  change polyFormMap (ZMod p) 4 4 _ _ = 0
  rw [polyFormMap_smul_basis, polyCoefficientCartier_monomial]
  have hnot : ¬ polyCartierDigits p (polyTopIndex 4).val (fermatTopExponent e ia c) :=
    fermatTopExponent_not_digits hq e hsum he ia c hbudget
  rw [ite_eq_right hnot, zero_smul]

/-- The library's explicit polynomial homotopy integrates each admissible expansion term. -/
theorem fermatTopMonomial_primitive {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    (he : ∀ r, e r ≤ 4) (ia : FermatChartIndex) (c : Fin 4 → ℕ)
    (hbudget : ∑ r, c r ≤ q * (5 - e ia.val.1)) (z : ZMod p) :
    let ω := MvPolynomial.monomial (fermatTopExponent e ia c) z •
      polyFormBasis (ZMod p) 4 4 (polyTopIndex 4)
    deRhamDiff (ZMod p) (FermatBase p) 3 (polyCartierHomotopyAt (ZMod p) p 4 4 ω) = ω := by
  exact polyCartier_top_exact (ZMod p) p 3 _
    (fermatTopMonomial_cartier_zero hq e hsum he ia c hbudget z)

/-- The sixth power of the implicit coordinate, expressed in the four independent coordinates. -/
def fermatSexticComplement (p : ℕ) : FermatBase p :=
  -(1 + ∑ r : Fin 4, MvPolynomial.X r ^ 6)

theorem fermatSexticComplement_support (p : ℕ) (d : Fin 4 →₀ ℕ)
    (hd : d ∈ (fermatSexticComplement p).support) :
    d = 0 ∨ ∃ r : Fin 4, d = Finsupp.single r 6 := by
  classical
  rw [fermatSexticComplement, MvPolynomial.support_neg] at hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · left
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)
  · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h)
    rw [MvPolynomial.X_pow_eq_monomial] at hr
    exact Or.inr ⟨r, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hr)⟩

theorem fermatSexticComplement_pow_support (p N : ℕ) (d : Fin 4 →₀ ℕ)
    (hd : d ∈ ((fermatSexticComplement p) ^ N).support) :
    ∃ c : Fin 4 → ℕ, (∀ r, d r = 6 * c r) ∧ ∑ r, c r ≤ N := by
  classical
  induction N generalizing d with
  | zero =>
    have hd0 : d = 0 := by
      change d ∈ (MvPolynomial.monomial 0 (1 : ZMod p)).support at hd
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    subst d
    exact ⟨0, by simp, by simp⟩
  | succ N ih =>
    rw [pow_succ] at hd
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
    obtain ⟨c, hc, hsum⟩ := ih a ha
    rcases fermatSexticComplement_support p b hb with rfl | ⟨j, rfl⟩
    · exact ⟨c, by simpa only [add_zero] using hc, hsum.trans (Nat.le_succ N)⟩
    · refine ⟨fun r ↦ c r + if r = j then 1 else 0, ?_, ?_⟩
      · intro r
        simp only [Finsupp.add_apply, hc, Finsupp.single_apply]
        split_ifs <;> omega
      · simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true] using Nat.add_le_add_right hsum 1

/-- The polynomial factor in a Frobenius-factorized local top form. -/
def fermatTopPolynomial (p N : ℕ) (e : Fin 6 → ℕ) (ia : FermatChartIndex) : FermatBase p :=
  MvPolynomial.monomial (fermatTopExponent e ia 0) 1 * fermatSexticComplement p ^ N

theorem fermatTopPolynomial_support (p N : ℕ) (e : Fin 6 → ℕ) (ia : FermatChartIndex)
    (d : Fin 4 →₀ ℕ) (hd : d ∈ (fermatTopPolynomial p N e ia).support) :
    ∃ c : Fin 4 → ℕ, d = fermatTopExponent e ia c ∧ ∑ r, c r ≤ N := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
  have ha' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
  subst a
  obtain ⟨c, hc, hsum⟩ := fermatSexticComplement_pow_support p N b hb
  refine ⟨c, ?_, hsum⟩
  ext r
  change e (fermatCoordinateEquiv ia r).val + 6 * (0 : Fin 4 → ℕ) r + b r =
    e (fermatCoordinateEquiv ia r).val + 6 * c r
  simp only [Pi.zero_apply, mul_zero, add_zero, hc]

theorem fermatTopPolynomial_cartier_zero {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    (he : ∀ r, e r ≤ 4) (ia : FermatChartIndex) (N : ℕ)
    (hN : N ≤ q * (5 - e ia.val.1)) :
    polyCartier (ZMod p) p 4 4
      (fermatTopPolynomial p N e ia • polyFormBasis (ZMod p) 4 4 (polyTopIndex 4)) = 0 := by
  classical
  rw [MvPolynomial.as_sum (fermatTopPolynomial p N e ia), Finset.sum_smul, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨c, rfl, hc⟩ := fermatTopPolynomial_support p N e ia d hd
  exact fermatTopMonomial_cartier_zero hq e hsum he ia c (hc.trans hN) _

def fermatChartImplicitUnit (p : ℕ) (ia : FermatChartIndex) : (fermatChartRing p ia)ˣ :=
  (fermatChartImplicit_isUnit p ia).unit

@[simp] theorem fermatChartImplicitUnit_val (p : ℕ) (ia : FermatChartIndex) :
    (fermatChartImplicitUnit p ia : fermatChartRing p ia) = fermatChartImplicit p ia :=
  (fermatChartImplicit_isUnit p ia).unit_spec

/-- The sign of the ambient contraction in increasing affine-coordinate order. -/
def fermatChartOrientation (p : ℕ) (ia : FermatChartIndex) : ZMod p :=
  (-1) ^ (ia.val.2.val + ia.val.1.val - if ia.val.2 < ia.val.1 then 1 else 0)

def fermatPhiScalar (p : ℕ) [Fact p.Prime] (e : Fin 6 → ℕ)
    (ia : FermatChartIndex) : ZMod p :=
  fermatChartOrientation p ia * ((e ia.val.1 : ZMod p) - 5) / (36 : ZMod p)

/-- The corrected descent form, with implicit-coordinate exponent `e_i - 11`. -/
def fermatPhi (p : ℕ) [Fact p.Prime] (e : Fin 6 → ℕ) (ia : FermatChartIndex) :
    deRhamModule (ZMod p) (fermatChartRing p ia) 4 :=
  (algebraMap (ZMod p) (fermatChartRing p ia) (fermatPhiScalar p e ia) *
    ((fermatChartImplicitUnit p ia ^ ((e ia.val.1 : ℤ) - 11) :
      (fermatChartRing p ia)ˣ) : fermatChartRing p ia)) •
      deRhamMap (fermatChartCoordinates p ia) 4
        (MvPolynomial.monomial (fermatTopExponent e ia 0) (1 : ZMod p) •
          polyFormBasis (ZMod p) 4 4 (polyTopIndex 4))

def fermatPhiFrobScalar (p : ℕ) [Fact p.Prime] (e : Fin 6 → ℕ) (ia : FermatChartIndex) :
    FrobTwist (ZMod p) p (fermatChartRing p ia) :=
  FrobTwist.tmul (ZMod p) p (fermatChartRing p ia)
    ((fermatChartImplicitUnit p ia ^ (-((5 - e ia.val.1 : ℕ) : ℤ)) :
      (fermatChartRing p ia)ˣ) : fermatChartRing p ia) (fermatPhiScalar p e ia)

theorem fermat_reduced_exponent_pos {p q d : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (hd : d ≤ 4) : 0 < q * (5 - d) :=
  Nat.mul_pos (quotient_pos hq) (by omega)

theorem fermat_reduced_exponent_identity {p q d : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (hd : d ≤ 4) :
    (d : ℤ) - 11 = -((5 - d : ℕ) : ℤ) * p + 6 * (q * (5 - d) - 1 : ℕ) := by
  have hsub : 5 - d + d = 5 := Nat.sub_add_cancel (by omega)
  have hN : q * (5 - d) - 1 + 1 = q * (5 - d) :=
    Nat.sub_add_cancel (fermat_reduced_exponent_pos hq hd)
  zify at hq hsub hN
  nlinarith

theorem fermat_unit_factorization {p q d : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (hd : d ≤ 4) {G : Type*} [Group G] (u : G) :
    u ^ ((d : ℤ) - 11) =
      (u ^ (-((5 - d : ℕ) : ℤ))) ^ p * (u ^ (6 : ℕ)) ^ (q * (5 - d) - 1) := by
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
  rw [fermat_reduced_exponent_identity hq hd, Nat.cast_ofNat]

theorem fermatChart_complement (p : ℕ) (ia : FermatChartIndex) :
    fermatChartCoordinates p ia (fermatSexticComplement p) = fermatChartImplicit p ia ^ 6 := by
  have h := fermatChart_relation p ia
  simp only [fermatSexticComplement, map_neg, map_add, map_one, map_sum, map_pow]
  exact (eq_neg_of_add_eq_zero_left h).symm

theorem fermatPhi_factorization {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (he : ∀ r, e r ≤ 4) (ia : FermatChartIndex) :
    fermatPhi p e ia = fermatPhiFrobScalar p e ia •
      deRhamMap (fermatChartCoordinates p ia) 4
        (fermatTopPolynomial p (q * (5 - e ia.val.1) - 1) e ia •
          polyFormBasis (ZMod p) 4 4 (polyTopIndex 4)) := by
  have hu := congrArg (fun u : (fermatChartRing p ia)ˣ ↦ (u : fermatChartRing p ia))
    (fermat_unit_factorization hq (he ia.val.1) (fermatChartImplicitUnit p ia))
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, fermatChartImplicitUnit_val] at hu
  change fermatPhi p e ia =
    FrobTwist.relFrob (ZMod p) p (fermatChartRing p ia) (fermatPhiFrobScalar p e ia) • _
  simp only [fermatPhi, fermatPhiFrobScalar, FrobTwist.relFrob_tmul, Algebra.smul_def,
    fermatTopPolynomial, deRhamMap_smul, map_mul, map_pow, fermatChart_complement, smul_smul]
  rw [hu]
  congr 1
  ring

def fermatPhiClosed {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (ia : FermatChartIndex) :
    (deRhamFrobComplex (ZMod p) p (fermatChartRing p ia)).cycles (Int.ofNat 4) := by
  have := fermatChart_hasEtaleFrobSquare hq ia
  exact ⟨fermatPhi p e ia,
    etaleForm_top_closed (ZMod p) p 4 (fermatChartCoordinates p ia) (fermatPhi p e ia)⟩

theorem fermatPhi_coordinateCartier_zero {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    (he : ∀ r, e r ≤ 4) (ia : FermatChartIndex) :
    letI := fermatChart_hasEtaleFrobSquare hq ia
    etaleCartierCoordinateMap (ZMod p) p 4 (fermatChartCoordinates p ia) 4
      (fermatPhi p e ia) = 0 := by
  have := fermatChart_hasEtaleFrobSquare hq ia
  rw [fermatPhi_factorization hq e he ia]
  refine (etaleCartierCoordinateMap_pullback (ZMod p) p 4 (fermatChartCoordinates p ia) 4
    (fermatPhiFrobScalar p e ia) _).trans ?_
  have hpoly := fermatTopPolynomial_cartier_zero hq e hsum he ia
    (q * (5 - e ia.val.1) - 1) (Nat.sub_le _ _)
  simp only [polyCartierFrob, LinearMap.coe_mk, AddHom.coe_mk, hpoly, map_zero, smul_zero]

theorem fermatPhi_cartier_zero {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    (he : ∀ r, e r ≤ 4) (ia : FermatChartIndex) :
    letI := fermatChart_hasEtaleFrobSquare hq ia
    etaleCartier (ZMod p) p 4 (fermatChartCoordinates p ia) 4 (fermatPhiClosed hq e ia) = 0 := by
  have := fermatChart_hasEtaleFrobSquare hq ia
  rw [etaleCartier_eq_coefficients]
  exact fermatPhi_coordinateCartier_zero hq e hsum he ia

/-- The explicit transported polynomial contraction of the corrected descent form. -/
def fermatXi {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (ia : FermatChartIndex) :
    deRhamModule (ZMod p) (fermatChartRing p ia) 3 := by
  have := fermatChart_hasEtaleFrobSquare hq ia
  exact etaleCartierHomotopy (ZMod p) p 4 (fermatChartCoordinates p ia) 3 (fermatPhi p e ia)

theorem fermatXi_diff {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    (he : ∀ r, e r ≤ 4) (ia : FermatChartIndex) :
    deRhamDiff (ZMod p) (fermatChartRing p ia) 3 (fermatXi hq e ia) = fermatPhi p e ia := by
  have := fermatChart_hasEtaleFrobSquare hq ia
  apply etaleCartierCoefficients_top_exact (ZMod p) p 4 (fermatChartCoordinates p ia) 3 rfl
  apply etaleCartierSourceMap_injective (ZMod p) p 4 (fermatChartCoordinates p ia) 4
  rw [map_zero]
  exact fermatPhi_coordinateCartier_zero hq e hsum he ia

/-- The intersection with the second chart in the coordinates of the first chart. -/
abbrev fermatOverlapRing (p : ℕ) (ia jb : FermatChartIndex) :=
  Localization.Away (fermatChartVariable p ia jb.val.1 * fermatChartVariable p ia jb.val.2)

def fermatOverlapCoordinates (p : ℕ) (ia jb : FermatChartIndex) :
    FermatBase p →ₐ[ZMod p] fermatOverlapRing p ia jb :=
  (Algebra.algHom (ZMod p) (fermatChartRing p ia) (fermatOverlapRing p ia jb)).comp
    (fermatChartCoordinates p ia)

theorem fermatOverlap_hasEtaleFrobSquare {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (ia jb : FermatChartIndex) :
    HasEtaleFrobSquare (ZMod p) p (fermatOverlapCoordinates p ia jb) := by
  have := fermatChart_hasEtaleFrobSquare hq ia
  exact hasEtaleFrobSquare_away (ZMod p) p (fermatChartCoordinates p ia) _

def fermatChartFrobChart {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (ia : FermatChartIndex) :
    CartierFrobChart (R := ZMod p) p (fermatChartRing p ia) where
  dimension := 4
  coordinates := fermatChartCoordinates p ia
  square := fermatChart_hasEtaleFrobSquare hq ia

def fermatOverlapFrobChart {p q : ℕ} [Fact p.Prime]
    (hq : p = 6 * q + 1) (ia jb : FermatChartIndex) :
    CartierFrobChart (R := ZMod p) p (fermatOverlapRing p ia jb) where
  dimension := 4
  coordinates := fermatOverlapCoordinates p ia jb
  square := fermatOverlap_hasEtaleFrobSquare hq ia jb

/-! ## Section 1: Pure Combinatorial & Wilson Arithmetic Toolkit -/

/-- Wilson's reflection identity: `a! * (p - 1 - a)! = (-1)^{a+1}` in `ZMod p` for `a < p`. -/
theorem factorial_reflection_mod (p : ℕ) [Fact p.Prime] (a : ℕ) (ha : a < p) :
    (a.factorial : ZMod p) * ((p - 1 - a).factorial : ZMod p) = (-1 : ZMod p) ^ (a + 1) := by
  induction a with
  | zero =>
    simp [ZMod.wilsons_lemma p]
  | succ a ih =>
    have ha' : a < p := Nat.lt_of_succ_lt ha
    have ih' := ih ha'
    have hsub : p - 1 - a = (p - 1 - (a + 1)) + 1 := by omega
    rw [hsub, Nat.factorial_succ, Nat.cast_mul] at ih'
    have hcast : (((p - 1 - (a + 1)) + 1 : ℕ) : ZMod p) = -((a + 1 : ℕ) : ZMod p) := by
      have hsum : ((p - 1 - (a + 1)) + 1) + (a + 1) = p := by omega
      have h0 : ((((p - 1 - (a + 1)) + 1) + (a + 1) : ℕ) : ZMod p) = 0 := by
        rw [hsum, ZMod.natCast_self]
      push_cast at h0 ⊢
      linear_combination h0
    rw [hcast] at ih'
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hkey : ((a + 1 : ℕ) : ZMod p) * (a.factorial : ZMod p) *
        ((p - 1 - (a + 1)).factorial : ZMod p) =
        -((a.factorial : ZMod p) *
          (-((a + 1 : ℕ) : ZMod p) * ((p - 1 - (a + 1)).factorial : ZMod p))) := by ring
    rw [hkey, ih', pow_succ]
    ring

/-- A binomial coefficient `n.choose k` vanishes modulo `p` when `k < p`, `n - k < p`, `p ≤ n`. -/
theorem choose_mod_p_eq_zero {p n k : ℕ} [Fact p.Prime]
    (hk : k < p) (hnk : n - k < p) (hn : p ≤ n) :
    (n.choose k : ZMod p) = 0 := by
  have hle : k ≤ n := le_trans (le_of_lt hk) hn
  have hspec := Nat.choose_mul_factorial_mul_factorial hle
  have hdiv : p ∣ n.choose k * k.factorial * (n - k).factorial := by
    rw [hspec]
    exact Nat.dvd_factorial (Fact.out : p.Prime).pos hn
  have hndiv1 : ¬ p ∣ k.factorial := by
    rw [(Fact.out : p.Prime).dvd_factorial]
    omega
  have hndiv2 : ¬ p ∣ (n - k).factorial := by
    rw [(Fact.out : p.Prime).dvd_factorial]
    omega
  have hndiv : p ∣ n.choose k := by
    have h1 := ((Fact.out : p.Prime).dvd_mul.mp hdiv).resolve_right hndiv2
    exact ((Fact.out : p.Prime).dvd_mul.mp h1).resolve_right hndiv1
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hndiv

/-- Partial-fraction identity for the alternating binomial sum `∑ (-1)^c C(M, c) / (c - x)`. -/
theorem alternating_binom_inv_sum {K : Type*} [Field K] (M : ℕ) (x : K)
    (hx : ∀ c ≤ M, (c : K) - x ≠ 0) :
    ∑ c ∈ Finset.range (M + 1), (-1 : K) ^ c * (M.choose c : K) * ((c : K) - x)⁻¹ =
      (-1 : K) ^ (M + 1) * (M.factorial : K) *
        (∏ c ∈ Finset.range (M + 1), (x - (c : K)))⁻¹ := by
  induction M generalizing x with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, Finset.prod_range_one, pow_zero,
      Nat.choose_self, Nat.cast_one, Nat.cast_zero, zero_sub, sub_zero, pow_one,
      Nat.factorial_zero, one_mul, neg_one_mul, inv_neg]
  | succ M ih =>
    have hx0 : ∀ c ≤ M, (c : K) - x ≠ 0 := fun c hc ↦ hx c (Nat.le_succ_of_le hc)
    have hx1 : ∀ c ≤ M, (c : K) - (x - 1) ≠ 0 := by
      intro c hc
      have h := hx (c + 1) (Nat.succ_le_succ hc)
      push_cast at h
      convert h using 1
      ring
    have hsplit :
        ∑ c ∈ Finset.range (M + 2), (-1 : K) ^ c * ((M + 1).choose c : K) * ((c : K) - x)⁻¹ =
        (∑ c ∈ Finset.range (M + 1), (-1 : K) ^ c * (M.choose c : K) * ((c : K) - x)⁻¹) -
        (∑ c ∈ Finset.range (M + 1), (-1 : K) ^ c * (M.choose c : K) * ((c : K) - (x - 1))⁻¹) := by
      rw [Finset.sum_range_succ']
      have h0term : (-1 : K) ^ 0 * ((M + 1).choose 0 : K) * ((0 : ℕ) - x)⁻¹ = (0 - x)⁻¹ := by
        simp
      rw [h0term]
      have hA : ∑ c ∈ Finset.range (M + 1),
          (-1 : K) ^ (c + 1) * ((M + 1).choose (c + 1) : K) * (((c + 1 : ℕ) : K) - x)⁻¹ =
          (∑ c ∈ Finset.range (M + 1),
            (-1 : K) ^ (c + 1) * (M.choose c : K) * (((c + 1 : ℕ) : K) - x)⁻¹) +
          (∑ c ∈ Finset.range (M + 1),
            (-1 : K) ^ (c + 1) * (M.choose (c + 1) : K) * (((c + 1 : ℕ) : K) - x)⁻¹) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro c _
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [hA]
      have hB : ∑ c ∈ Finset.range (M + 1),
          (-1 : K) ^ (c + 1) * (M.choose (c + 1) : K) * (((c + 1 : ℕ) : K) - x)⁻¹ +
          (0 - x)⁻¹ =
          ∑ c ∈ Finset.range (M + 1),
            (-1 : K) ^ c * (M.choose c : K) * ((c : K) - x)⁻¹ := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self M),
          Nat.cast_zero, mul_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, one_mul]
      have hC : ∑ c ∈ Finset.range (M + 1),
          (-1 : K) ^ (c + 1) * (M.choose c : K) * (((c + 1 : ℕ) : K) - x)⁻¹ =
          -(∑ c ∈ Finset.range (M + 1),
            (-1 : K) ^ c * (M.choose c : K) * ((c : K) - (x - 1))⁻¹) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro c _
        have heq : (((c + 1 : ℕ) : K) - x) = (c : K) - (x - 1) := by push_cast; ring
        rw [heq, pow_succ]
        ring
      rw [add_assoc, hB, hC, add_comm, ← sub_eq_add_neg]
    rw [hsplit, ih x hx0, ih (x - 1) hx1]
    have hprod1 : ∏ c ∈ Finset.range (M + 1), (x - 1 - (c : K)) =
        ∏ c ∈ Finset.range (M + 1), (x - ((c + 1 : ℕ) : K)) := by
      apply Finset.prod_congr rfl
      intro c _
      push_cast; ring
    rw [hprod1]
    have hP0 : ∏ c ∈ Finset.range (M + 2), (x - (c : K)) =
        (∏ c ∈ Finset.range (M + 1), (x - (c : K))) * (x - ((M + 1 : ℕ) : K)) :=
      Finset.prod_range_succ (fun c ↦ x - (c : K)) (M + 1)
    have hP1 : ∏ c ∈ Finset.range (M + 2), (x - (c : K)) =
        x * ∏ c ∈ Finset.range (M + 1), (x - ((c + 1 : ℕ) : K)) := by
      rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
    have hnzP : ∏ c ∈ Finset.range (M + 2), (x - (c : K)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro c hc
      have hne := hx c (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
      intro h0
      apply hne
      linear_combination -h0
    have hnz0 : ∏ c ∈ Finset.range (M + 1), (x - (c : K)) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hP0; exact hnzP hP0
    have hnz1 : ∏ c ∈ Finset.range (M + 1), (x - ((c + 1 : ℕ) : K)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hP1; exact hnzP hP1
    have hinv0 : (∏ c ∈ Finset.range (M + 1), (x - (c : K)))⁻¹ =
        (x - ((M + 1 : ℕ) : K)) * (∏ c ∈ Finset.range (M + 2), (x - (c : K)))⁻¹ := by
      apply mul_left_cancel₀ hnz0
      rw [mul_inv_cancel₀ hnz0, ← mul_assoc, ← hP0, mul_inv_cancel₀ hnzP]
    have hinv1 : (∏ c ∈ Finset.range (M + 1), (x - ((c + 1 : ℕ) : K)))⁻¹ =
        x * (∏ c ∈ Finset.range (M + 2), (x - (c : K)))⁻¹ := by
      apply mul_left_cancel₀ hnz1
      rw [mul_inv_cancel₀ hnz1, ← mul_assoc, mul_comm _ x, ← hP1, mul_inv_cancel₀ hnzP]
    rw [hinv0, hinv1, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

theorem prod_sub_mul_factorial {K : Type*} [CommRing K] {M b : ℕ} (h : M < b) :
    (∏ c ∈ Finset.range (M + 1), ((b : K) - (c : K))) * ((b - M - 1).factorial : K) =
      (b.factorial : K) := by
  induction M with
  | zero =>
    simp only [Nat.zero_add, Finset.prod_range_one, Nat.cast_zero, sub_zero, Nat.sub_zero]
    have hb : b = (b - 1) + 1 := by omega
    conv_rhs => rw [hb, Nat.factorial_succ, Nat.cast_mul]
    rw [← hb]
  | succ M ih =>
    have hlt : M < b := Nat.lt_of_succ_lt h
    rw [Finset.prod_range_succ, mul_assoc]
    have hstep : ((b : K) - ((M + 1 : ℕ) : K)) * ((b - (M + 1) - 1).factorial : K) =
        ((b - M - 1).factorial : K) := by
      have h1 : b - M - 1 = (b - (M + 1) - 1) + 1 := by omega
      have h2 : ((b : K) - ((M + 1 : ℕ) : K)) = (((b - (M + 1) - 1) + 1 : ℕ) : K) := by
        have h3 : (b - (M + 1) - 1) + 1 + (M + 1) = b := by omega
        have h4 : ((((b - (M + 1) - 1) + 1 + (M + 1) : ℕ)) : K) = (b : K) := by rw [h3]
        push_cast at h4 ⊢
        linear_combination h4.symm
      rw [h2, h1, Nat.factorial_succ, Nat.cast_mul]
    rw [hstep]
    exact ih hlt

/-- Compositions of `n` supported inside a finite set `S : Finset α`. -/
def finsetCompositions {α : Type*} [DecidableEq α] (S : Finset α) (n : ℕ) :
    Finset (α → ℕ) := by
  classical
  exact ((Fintype.piFinset fun _ : S ↦ Finset.range (n + 1)).image
    (fun f a ↦ if h : a ∈ S then f ⟨a, h⟩ else 0)).filter
    (fun c ↦ ∑ a ∈ S, c a = n)

theorem mem_finsetCompositions {α : Type*} [DecidableEq α] {S : Finset α} {n : ℕ}
    {c : α → ℕ} :
    c ∈ finsetCompositions S n ↔ (∀ a ∉ S, c a = 0) ∧ ∑ a ∈ S, c a = n := by
  classical
  simp only [finsetCompositions, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hsum⟩
    exact ⟨fun a ha ↦ dite_eq_right ha, hsum⟩
  · rintro ⟨hzero, hsum⟩
    refine ⟨⟨fun a ↦ c a.val, fun a ↦ ?_, ?_⟩, hsum⟩
    · have hle : c a.val ≤ ∑ x ∈ S, c x :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) a.property
      change c a.val < n + 1
      omega
    · funext a
      by_cases h : a ∈ S
      · simp [h]
      · simp [h, hzero a h]

/-- Multinomial Vandermonde identity over any finite index set `S`. -/
theorem multinomial_vandermonde {α : Type*} [DecidableEq α] (S : Finset α)
    (b : α → ℕ) (n : ℕ) :
    ∑ c ∈ finsetCompositions S n, ∏ a ∈ S, (b a).choose (c a) =
      (∑ a ∈ S, b a).choose n := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero =>
      have hset : finsetCompositions (∅ : Finset α) 0 = {fun _ ↦ 0} := by
        ext c
        simp only [mem_finsetCompositions, Finset.notMem_empty, not_false_eq_true,
          forall_true_left, Finset.sum_empty, and_true, Finset.mem_singleton]
        exact ⟨fun h ↦ funext h, fun h a ↦ congrFun h a⟩
      rw [hset]
      simp
    | succ n =>
      have hset : finsetCompositions (∅ : Finset α) (n + 1) = ∅ := by
        ext c
        simp [mem_finsetCompositions]
      rw [hset]
      simp
  | @insert x T hx ih =>
    rw [Finset.sum_insert hx, Nat.add_choose_eq]
    have hsplit :
        ∑ c ∈ finsetCompositions (insert x T) n, ∏ a ∈ insert x T, (b a).choose (c a) =
        ∑ k ∈ Finset.antidiagonal n,
          (b x).choose k.1 * ∑ c ∈ finsetCompositions T k.2, ∏ a ∈ T, (b a).choose (c a) := by
      have hfun : ∀ k ∈ Finset.antidiagonal n,
          (b x).choose k.1 * ∑ c ∈ finsetCompositions T k.2, ∏ a ∈ T, (b a).choose (c a) =
          ∑ c ∈ (finsetCompositions T k.2).image (fun c ↦ Function.update c x k.1),
            ∏ a ∈ insert x T, (b a).choose (c a) := by
        intro k _
        rw [Finset.mul_sum, Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro c _
          rw [Finset.prod_insert hx, Function.update_self]
          congr 1
          apply Finset.prod_congr rfl
          intro a ha
          have hax : a ≠ x := fun h ↦ hx (h ▸ ha)
          rw [Function.update_of_ne hax]
        · intro c₁ hc₁ c₂ hc₂ heq
          funext a
          by_cases ha : a = x
          · subst ha
            exact ((mem_finsetCompositions.mp hc₁).1 a hx).trans
              ((mem_finsetCompositions.mp hc₂).1 a hx).symm
          · have h := congrFun heq a
            simpa [Function.update_of_ne ha] using h
      rw [Finset.sum_congr rfl hfun, ← Finset.sum_biUnion]
      · apply Finset.sum_congr _ (fun _ _ ↦ rfl)
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_image,
          mem_finsetCompositions]
        constructor
        · rintro ⟨hzero, hsum⟩
          rw [Finset.sum_insert hx] at hsum
          refine ⟨(c x, ∑ a ∈ T, c a), hsum, Function.update c x 0, ⟨?_, ?_⟩, ?_⟩
          · intro a ha
            by_cases hax : a = x
            · subst hax; simp
            · rw [Function.update_of_ne hax]
              exact hzero a (by simp [hax, ha])
          · apply Finset.sum_congr rfl
            intro a ha
            have hax : a ≠ x := fun h ↦ hx (h ▸ ha)
            exact Function.update_of_ne hax _ _
          · ext a
            by_cases hax : a = x
            · subst hax; simp
            · simp [Function.update_of_ne hax]
        · rintro ⟨⟨k₁, k₂⟩, hk, c', ⟨hc'0, hc'sum⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · intro a ha
            have hax : a ≠ x := fun h ↦ ha (h ▸ Finset.mem_insert_self x T)
            have haT : a ∉ T := fun h ↦ ha (Finset.mem_insert_of_mem h)
            rw [Function.update_of_ne hax]
            exact hc'0 a haT
          · rw [Finset.sum_insert hx, Function.update_self]
            have hT : ∑ a ∈ T, Function.update c' x k₁ a = ∑ a ∈ T, c' a := by
              apply Finset.sum_congr rfl
              intro a ha
              have hax : a ≠ x := fun h ↦ hx (h ▸ ha)
              exact Function.update_of_ne hax _ _
            rw [hT, hc'sum, hk]
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro c hc₁ hc₂
        obtain ⟨c₁, hc₁', rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨c₂, hc₂', heq⟩ := Finset.mem_image.mp hc₂
        apply hne
        have h1 : k₁.1 = k₂.1 := by
          have := congrFun heq x
          simpa using this.symm
        have h2 : k₁.2 = k₂.2 := by
          have hk₁ := (mem_finsetCompositions.mp hc₁').2
          have hk₂ := (mem_finsetCompositions.mp hc₂').2
          have hT : ∑ a ∈ T, c₁ a = ∑ a ∈ T, c₂ a := by
            apply Finset.sum_congr rfl
            intro a ha
            have hax : a ≠ x := fun h ↦ hx (h ▸ ha)
            have := congrFun heq a
            simpa [Function.update_of_ne hax] using this.symm
          omega
        exact Prod.ext h1 h2
    rw [hsplit]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih k.2]

/-- The exact `ZMod p` evaluation of the unique active stage sum in the Fermat Cartier proof. -/
theorem fermat_active_stage_sum {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (j r : Fin 6) (hjr : j ≠ r) (S_lt S_gt : Finset (Fin 6))
    (hdisj : S_lt ∪ S_gt = (Finset.univ.erase j).erase r) (hsep : Disjoint S_lt S_gt)
    (M : ℕ) (hM : M + ∑ s ∈ S_lt, (e s + 1) * q = p - 2 - (e j + 1) * q)
    (hM_lt : M < (e r + 1) * q) :
    let b := fun s : Fin 6 ↦ (e s + 1) * q
    let Nj := p - 2 - b j
    let B := ∑ s ∈ S_gt, b s
    ((e j : ZMod p) - 5) * ((-1 : ZMod p) ^ (Nj + p - b r)) *
      (Nj.factorial : ZMod p) * (B.factorial : ZMod p) *
      ((6 : ZMod p) * (M.factorial : ZMod p) *
        ∏ s ∈ (Finset.univ.erase j).erase r, (b s).factorial)⁻¹ *
    (∑ c ∈ Finset.range (M + 1),
      (-1 : ZMod p) ^ c * (M.choose c : ZMod p) * ((c : ZMod p) - (b r : ZMod p))⁻¹) =
      -(fermatMultinomial p e : ZMod p) := by
  intro b Nj B
  have hp_pos := (Fact.out : p.Prime).pos
  have hp2 := (Fact.out : p.Prime).two_le
  have hbj : 0 < b j ∧ b j < p := scaled_exponent_bounds hq e he j
  have hbr : 0 < b r ∧ b r < p := scaled_exponent_bounds hq e he r
  have hM' : M + ∑ s ∈ S_lt, b s = p - 2 - b j := hM
  have hM_lt' : M < b r := hM_lt
  have hNj_eq : Nj = p - 2 - b j := rfl
  have hsum_b : ∑ s : Fin 6, b s = 2 * p - 2 := scaled_exponent_sum hq e hsum
  have hsum_split : b j + b r + (∑ s ∈ S_lt, b s) + B = 2 * p - 2 := by
    have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin 6)) b (Finset.mem_univ j)
    have h2 := Finset.sum_erase_add (Finset.univ.erase j) b
      (show r ∈ Finset.univ.erase j by simp [hjr.symm])
    have h3 := Finset.sum_union hsep (f := b)
    rw [hdisj] at h3
    change ∑ x ∈ (Finset.univ.erase j).erase r, b x = ∑ s ∈ S_lt, b s + B at h3
    omega
  have hbj_le : b j ≤ p - 2 := by
    have hqpos := quotient_pos hq
    have hej := he j
    have : (e j + 1) * q ≤ 5 * q := Nat.mul_le_mul_right q (by omega)
    change (e j + 1) * q ≤ p - 2
    omega
  have hB_eq : B + (b r - M - 1) = p - 1 := by omega
  have hB_lt : B < p := by omega
  have hNj_lt : Nj < p := by omega
  have hM_lt_p : M < p := lt_trans hM_lt' hbr.2
  have hM_fac_nz : (M.factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial, not_le]
    exact hM_lt_p
  have h6_nz : (6 : ZMod p) ≠ 0 := six_ne_zero hq
  have hbr_fac_nz : ((b r).factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial, not_le]
    exact hbr.2
  have hbj_fac_nz : ((b j).factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial, not_le]
    exact hbj.2
  have hprod_all : (∏ s : Fin 6, ((b s).factorial : ZMod p)) =
      ((b j).factorial : ZMod p) * ((b r).factorial : ZMod p) *
        ∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p) := by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin 6)) _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _
        (show r ∈ Finset.univ.erase j by simp [hjr.symm])]
    ring
  have hx : ∀ c ≤ M, (c : ZMod p) - (b r : ZMod p) ≠ 0 := by
    intro c hc h0
    have hlt : c < b r := lt_of_le_of_lt hc hM_lt'
    have heq : (c : ZMod p) = (b r : ZMod p) := sub_eq_zero.mp h0
    have hmod := (ZMod.natCast_eq_natCast_iff' c (b r) p).mp heq
    rw [Nat.mod_eq_of_lt (lt_trans hlt hbr.2), Nat.mod_eq_of_lt hbr.2] at hmod
    omega
  rw [alternating_binom_inv_sum M (b r : ZMod p) hx]
  have hprod_sub := prod_sub_mul_factorial (K := ZMod p) hM_lt'
  have hprod_nz : (∏ c ∈ Finset.range (M + 1), ((b r : ZMod p) - (c : ZMod p))) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod_sub; exact hbr_fac_nz hprod_sub.symm
  have hinv_prod : (∏ c ∈ Finset.range (M + 1), ((b r : ZMod p) - (c : ZMod p)))⁻¹ =
      ((b r - M - 1).factorial : ZMod p) * ((b r).factorial : ZMod p)⁻¹ := by
    apply mul_left_cancel₀ hprod_nz
    rw [mul_inv_cancel₀ hprod_nz, ← mul_assoc, hprod_sub, mul_inv_cancel₀ hbr_fac_nz]
  rw [hinv_prod]
  have hwilsonB : (B.factorial : ZMod p) * ((b r - M - 1).factorial : ZMod p) =
      (-1 : ZMod p) ^ (B + 1) := by
    have hsub : p - 1 - B = b r - M - 1 := by omega
    rw [← hsub]
    exact factorial_reflection_mod p B hB_lt
  have hNj1 : ((Nj + 1 : ℕ) : ZMod p) = ((e j : ZMod p) - 5) * (6 : ZMod p)⁻¹ := by
    apply mul_left_cancel₀ h6_nz
    have h6Nj : 6 * (Nj + 1) + (e j + 1) * (6 * q) = 6 * (p - 1) := by
      have h1 : Nj + 1 + b j = p - 1 := by omega
      calc
        6 * (Nj + 1) + (e j + 1) * (6 * q) = 6 * (Nj + 1 + b j) := by dsimp [b]; ring
        _ = 6 * (p - 1) := by rw [h1]
    have h6q : (6 : ZMod p) * (q : ZMod p) = -1 := by
      have h0 : ((6 * q + 1 : ℕ) : ZMod p) = 0 := by rw [← hq, ZMod.natCast_self]
      push_cast at h0
      linear_combination h0
    have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) h6Nj
    push_cast at hcast
    have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hp1, h6q] at hcast
    have h6cancel : (6 : ZMod p) * (((e j : ZMod p) - 5) * (6 : ZMod p)⁻¹) =
        (e j : ZMod p) - 5 := by
      rw [mul_comm ((e j : ZMod p) - 5), ← mul_assoc, mul_inv_cancel₀ h6_nz, one_mul]
    rw [h6cancel]
    push_cast
    linear_combination hcast
  have hwilsonJ : (((Nj + 1).factorial : ZMod p)) * ((b j).factorial : ZMod p) =
      (-1 : ZMod p) ^ (b j + 1) := by
    have hsub : p - 1 - b j = Nj + 1 := by omega
    rw [← hsub, mul_comm]
    exact factorial_reflection_mod p (b j) hbj.2
  have hNj_fac : ((e j : ZMod p) - 5) * (6 : ZMod p)⁻¹ * (Nj.factorial : ZMod p) =
      (-1 : ZMod p) ^ (b j + 1) * ((b j).factorial : ZMod p)⁻¹ := by
    rw [← hNj1, ← Nat.cast_mul, ← Nat.factorial_succ]
    apply mul_right_cancel₀ hbj_fac_nz
    rw [hwilsonJ, mul_assoc, inv_mul_cancel₀ hbj_fac_nz, mul_one]
  have hsign : (-1 : ZMod p) ^ (Nj + p - b r) * (-1 : ZMod p) ^ (M + 1) *
      (-1 : ZMod p) ^ (B + 1) * (-1 : ZMod p) ^ (b j + 1) = 1 := by
    rw [← pow_add, ← pow_add, ← pow_add]
    have hpar : (Nj + p - b r) + (M + 1) + (B + 1) + (b j + 1) =
        2 * (p + M + 3 * q + 1 - b r) := by
      have h6 : Nj + b j = p - 2 := by omega
      have h7 : B + b r = p + M := by omega
      have h8 : b r ≤ Nj + p := by omega
      have h9 : b r ≤ p + M + 3 * q + 1 := by omega
      have hp2_sub : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
      zify [h8, h9]
      zify at h6 h7 hq
      rw [hp2_sub] at h6
      linarith
    rw [hpar, pow_mul, neg_one_sq, one_pow]
  rw [fermatMultinomial_mod_p hq e hsum he, neg_neg, hprod_all]
  simp only [mul_inv, Nat.cast_prod]
  have hclean :
      ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r) * (Nj.factorial : ZMod p) *
        (B.factorial : ZMod p) *
        (((∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p))⁻¹ *
          ((M.factorial : ZMod p)⁻¹ * (6 : ZMod p)⁻¹))) *
        ((-1 : ZMod p) ^ (M + 1) * (M.factorial : ZMod p) *
          (((b r - M - 1).factorial : ZMod p) * ((b r).factorial : ZMod p)⁻¹)) =
      (((e j : ZMod p) - 5) * (6 : ZMod p)⁻¹ * (Nj.factorial : ZMod p)) *
        ((B.factorial : ZMod p) * ((b r - M - 1).factorial : ZMod p)) *
        ((-1 : ZMod p) ^ (Nj + p - b r) * (-1 : ZMod p) ^ (M + 1)) *
        ((M.factorial : ZMod p) * (M.factorial : ZMod p)⁻¹) *
        (((b r).factorial : ZMod p)⁻¹ *
          (∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p))⁻¹) := by
    ring
  rw [show (6 : ZMod p)⁻¹ * (M.factorial : ZMod p)⁻¹ *
      (∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p))⁻¹ =
      (∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p))⁻¹ *
        ((M.factorial : ZMod p)⁻¹ * (6 : ZMod p)⁻¹) by ring]
  rw [hclean, hNj_fac, hwilsonB, mul_inv_cancel₀ hM_fac_nz, mul_one]
  calc
    (-1 : ZMod p) ^ (b j + 1) * ((b j).factorial : ZMod p)⁻¹ * (-1 : ZMod p) ^ (B + 1) *
        ((-1 : ZMod p) ^ (Nj + p - b r) * (-1 : ZMod p) ^ (M + 1)) *
        (((b r).factorial : ZMod p)⁻¹ *
          (∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p))⁻¹) =
      ((-1 : ZMod p) ^ (Nj + p - b r) * (-1 : ZMod p) ^ (M + 1) *
        (-1 : ZMod p) ^ (B + 1) * (-1 : ZMod p) ^ (b j + 1)) *
        (((b j).factorial : ZMod p)⁻¹ * ((b r).factorial : ZMod p)⁻¹ *
          (∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p))⁻¹) := by ring
    _ = ((b j).factorial : ZMod p)⁻¹ * ((b r).factorial : ZMod p)⁻¹ *
          (∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p))⁻¹ := by
        rw [hsign, one_mul]
    _ = _ := by ring

/-! ## Section 2: Universal Chart Maps, Overlaps, Triple Overlaps & Injectivity -/

/-- Universal `ZMod p`-algebra map out of a Fermat chart ring, determined by the 6 coordinates. -/
def fermatChartHom {p : ℕ} {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (jb : FermatChartIndex) (v : Fin 6 → A)
    (hv_proj : v jb.val.2 = 1) (hv_imp : IsUnit (v jb.val.1))
    (hv_sum : ∑ r : Fin 6, v r ^ 6 = 0) :
    fermatChartRing p jb →ₐ[ZMod p] A := by
  let baseHom : FermatBase p →ₐ[ZMod p] A :=
    MvPolynomial.aeval (fun s : Fin 4 ↦ v (fermatCoordinateEquiv jb s).val)
  have hrel : Polynomial.eval₂ baseHom.toRingHom (v jb.val.1) (fermatChartEquation p) = 0 := by
    have h₁ := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
      (fun r ↦ v r ^ 6) (Finset.mem_univ jb.val.2)
    have h₂ := Finset.sum_erase_add (Finset.univ.erase jb.val.2 : Finset (Fin 6))
      (fun r ↦ v r ^ 6) (show jb.val.1 ∈ Finset.univ.erase jb.val.2 by simp [jb.property])
    have hcoords := fermatCoordinateEquiv_sum jb (fun r ↦ v r ^ 6)
    simp only [fermatChartEquation, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    change v jb.val.1 ^ 6 + baseHom (1 + ∑ s : Fin 4, MvPolynomial.X s ^ 6) = 0
    simp only [baseHom, map_add, map_one, map_sum, map_pow, MvPolynomial.aeval_X]
    rw [hcoords]
    rw [hv_proj, one_pow] at h₁
    linear_combination hv_sum + h₁ + h₂
  let adjHom : AdjoinRoot (fermatChartEquation p) →+* A :=
    AdjoinRoot.lift baseHom.toRingHom (v jb.val.1) hrel
  have hunit : IsUnit (adjHom (AdjoinRoot.mk (fermatChartEquation p) Polynomial.X)) := by
    have hmk : AdjoinRoot.mk (fermatChartEquation p) Polynomial.X =
        AdjoinRoot.root (fermatChartEquation p) := rfl
    rw [hmk]
    simpa only [adjHom, AdjoinRoot.lift_root] using hv_imp
  let locHom : fermatChartRing p jb →+* A :=
    IsLocalization.Away.lift (x := AdjoinRoot.mk (fermatChartEquation p) Polynomial.X)
      (g := adjHom) hunit
  exact
    { __ := locHom
      commutes' := fun c ↦ by
        change locHom (algebraMap (AdjoinRoot (fermatChartEquation p)) (fermatChartRing p jb)
          (AdjoinRoot.of (fermatChartEquation p) (MvPolynomial.C c))) = algebraMap (ZMod p) A c
        rw [IsLocalization.Away.lift_eq]
        change adjHom (AdjoinRoot.of (fermatChartEquation p) (MvPolynomial.C c)) = _
        rw [AdjoinRoot.lift_of]
        exact baseHom.commutes c }

@[simp]
theorem fermatChartHom_variable {p : ℕ} {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (jb : FermatChartIndex) (v : Fin 6 → A)
    (hv_proj : v jb.val.2 = 1) (hv_imp : IsUnit (v jb.val.1))
    (hv_sum : ∑ r : Fin 6, v r ^ 6 = 0) (r : Fin 6) :
    fermatChartHom jb v hv_proj hv_imp hv_sum (fermatChartVariable p jb r) = v r := by
  unfold fermatChartVariable
  split_ifs with ha hi
  · subst ha; rw [map_one, hv_proj]
  · subst hi
    unfold fermatChartHom fermatChartImplicit CartierSimpleAlgebra.coordinate
    dsimp only [AlgHom.coe_mk, RingHom.coe_coe]
    rw [IsLocalization.Away.lift_eq, AdjoinRoot.lift_root]
  · unfold fermatChartHom
    dsimp only [AlgHom.coe_mk, RingHom.coe_coe]
    change IsLocalization.Away.lift _ _
      (algebraMap (AdjoinRoot (fermatChartEquation p)) (fermatChartRing p jb)
        (AdjoinRoot.of (fermatChartEquation p) _)) = v r
    rw [IsLocalization.Away.lift_eq, AdjoinRoot.lift_of]
    change MvPolynomial.aeval (fun s : Fin 4 ↦ v (fermatCoordinateEquiv jb s).val)
      (MvPolynomial.X ((fermatCoordinateEquiv jb).symm ⟨r, _⟩)) = v r
    simp

theorem fermatChartHom_ext {p : ℕ} {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (jb : FermatChartIndex) {f g : fermatChartRing p jb →ₐ[ZMod p] A}
    (h : ∀ r : Fin 6, f (fermatChartVariable p jb r) = g (fermatChartVariable p jb r)) :
    f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (AdjoinRoot.mk (fermatChartEquation p) Polynomial.X))
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro x
    have hpoly : f.comp (fermatChartCoordinates p jb) = g.comp (fermatChartCoordinates p jb) := by
      apply MvPolynomial.algHom_ext
      intro s
      have hs := h (fermatCoordinateEquiv jb s).val
      rw [fermatChartVariable_independent] at hs
      exact hs
    exact AlgHom.congr_fun hpoly x
  · have hi := h jb.val.1
    rw [fermatChartVariable_implicit] at hi
    exact hi

/-- Generic polymorphic away-localization unit lemmas over abstract `S` (zero `OreLocalization` diamonds). -/
theorem away_isUnit_mul_left {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (a b : R) [IsLocalization.Away (a * b) S] : IsUnit (algebraMap R S a) := by
  have h : IsUnit (algebraMap R S (a * b)) := IsLocalization.Away.algebraMap_isUnit (S := S) (a * b)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

theorem away_isUnit_mul_right {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (a b : R) [IsLocalization.Away (a * b) S] : IsUnit (algebraMap R S b) := by
  have h : IsUnit (algebraMap R S (a * b)) := IsLocalization.Away.algebraMap_isUnit (S := S) (a * b)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

/-- Universal rescaled chart homomorphism into an abstract `ZMod p`-algebra `A`. -/
def fermatChartRescaledHom {p : ℕ} {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (jb : FermatChartIndex) (v : Fin 6 → A)
    (hv_sum : ∑ r : Fin 6, v r ^ 6 = 0)
    (hv_j : IsUnit (v jb.val.1)) (hv_b : IsUnit (v jb.val.2)) :
    fermatChartRing p jb →ₐ[ZMod p] A :=
  let ub := hv_b.unit
  fermatChartHom jb (fun r ↦ v r * (↑(ub⁻¹) : A))
    (by rw [← hv_b.unit_spec, Units.mul_inv])
    (hv_j.mul (Units.isUnit ub⁻¹))
    (by
      simp only [mul_pow, ← Finset.sum_mul, hv_sum, zero_mul])

@[simp]
theorem fermatChartRescaledHom_variable {p : ℕ} {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (jb : FermatChartIndex) (v : Fin 6 → A)
    (hv_sum : ∑ r : Fin 6, v r ^ 6 = 0)
    (hv_j : IsUnit (v jb.val.1)) (hv_b : IsUnit (v jb.val.2)) (r : Fin 6) :
    fermatChartRescaledHom jb v hv_sum hv_j hv_b (fermatChartVariable p jb r) =
      v r * (↑(hv_b.unit⁻¹) : A) := by
  unfold fermatChartRescaledHom
  exact fermatChartHom_variable jb (fun s ↦ v s * (↑(hv_b.unit⁻¹) : A)) _ _ _ r

/-- Left restriction from chart `ia` to the pairwise overlap `V_{ia} ∩ V_{jb}`. -/
def fermatOverlapResLeft (p : ℕ) (ia jb : FermatChartIndex) :
    fermatChartRing p ia →ₐ[ZMod p] fermatOverlapRing p ia jb :=
  Algebra.algHom (ZMod p) (fermatChartRing p ia) (fermatOverlapRing p ia jb)

/-- The six coordinates on `V_{ia} ∩ V_{jb}`, normalized by `ia`'s projective coordinate. -/
def fermatOverlapVar (p : ℕ) (ia jb : FermatChartIndex) (r : Fin 6) :
    fermatOverlapRing p ia jb :=
  fermatOverlapResLeft p ia jb (fermatChartVariable p ia r)

theorem fermatOverlapVar_sum_sixth_powers (p : ℕ) (ia jb : FermatChartIndex) :
    ∑ r : Fin 6, fermatOverlapVar p ia jb r ^ 6 = 0 := by
  simpa only [fermatOverlapVar, map_sum, map_pow, map_zero] using
    congrArg (fermatOverlapResLeft p ia jb) (fermatChart_sum_sixth_powers p ia)

theorem fermatOverlapVar_proj (p : ℕ) (ia jb : FermatChartIndex) :
    fermatOverlapVar p ia jb ia.val.2 = 1 := by
  rw [fermatOverlapVar, fermatChartVariable_projective, map_one]

/-- The `Monoid` instance coming from `CommRing`, avoiding `OreLocalization.instMonoid` diamonds. -/
abbrev ringMonoid (R : Type*) [CommRing R] : Monoid R := inferInstance

/-- `IsUnit` using `ringMonoid` explicitly, avoiding `OreLocalization` instance diamonds. -/
abbrev IsRingUnit {R : Type*} [CommRing R] (x : R) : Prop :=
  @IsUnit R (ringMonoid R) x

theorem isRingUnit_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a : R}
    (ha : IsRingUnit a) : IsRingUnit (f a) :=
  ha.map f

theorem fermatOverlapVar_isUnit_i (p : ℕ) (ia jb : FermatChartIndex) :
    IsRingUnit (fermatOverlapVar p ia jb ia.val.1) := by
  have h : IsRingUnit (fermatChartImplicit p ia) :=
    IsLocalization.Away.algebraMap_isUnit
      (S := fermatChartRing p ia) (AdjoinRoot.mk (fermatChartEquation p) Polynomial.X)
  rw [fermatOverlapVar, fermatChartVariable_implicit]
  exact isRingUnit_map (fermatOverlapResLeft p ia jb).toRingHom h

theorem fermatOverlapVar_isUnit_j (p : ℕ) (ia jb : FermatChartIndex) :
    IsRingUnit (fermatOverlapVar p ia jb jb.val.1) :=
  away_isUnit_mul_left (S := fermatOverlapRing p ia jb)
    (fermatChartVariable p ia jb.val.1) (fermatChartVariable p ia jb.val.2)

theorem fermatOverlapVar_isUnit_b (p : ℕ) (ia jb : FermatChartIndex) :
    IsRingUnit (fermatOverlapVar p ia jb jb.val.2) :=
  away_isUnit_mul_right (S := fermatOverlapRing p ia jb)
    (fermatChartVariable p ia jb.val.1) (fermatChartVariable p ia jb.val.2)

/-- Right restriction from chart `jb` to the pairwise overlap `V_{ia} ∩ V_{jb}`. -/
def fermatOverlapResRight (p : ℕ) (ia jb : FermatChartIndex) :
    fermatChartRing p jb →ₐ[ZMod p] fermatOverlapRing p ia jb :=
  fermatChartRescaledHom jb (fermatOverlapVar p ia jb)
    (fermatOverlapVar_sum_sixth_powers p ia jb)
    (fermatOverlapVar_isUnit_j p ia jb)
    (fermatOverlapVar_isUnit_b p ia jb)

@[simp]
theorem fermatOverlapResRight_variable (p : ℕ) (ia jb : FermatChartIndex) (r : Fin 6) :
    fermatOverlapResRight p ia jb (fermatChartVariable p jb r) =
      fermatOverlapVar p ia jb r *
        (@Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p ia jb).unit⁻¹) := by
  unfold fermatOverlapResRight
  exact fermatChartRescaledHom_variable jb (fermatOverlapVar p ia jb)
    (fermatOverlapVar_sum_sixth_powers p ia jb)
    (fermatOverlapVar_isUnit_j p ia jb)
    (fermatOverlapVar_isUnit_b p ia jb) r

/-- Lift a `ZMod p`-algebra map out of `Localization.Away x` without introducing `Algebra` diamonds. -/
def fermatAwayLift {p : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (x : A) (f : A →ₐ[ZMod p] B) (hx : IsRingUnit (f x)) :
    Localization.Away x →ₐ[ZMod p] B where
  __ := IsLocalization.Away.lift (x := x) (g := f.toRingHom) hx
  commutes' c := by
    change IsLocalization.Away.lift (x := x) (g := f.toRingHom) hx
      (algebraMap A (Localization.Away x) (algebraMap (ZMod p) A c)) = algebraMap (ZMod p) B c
    rw [IsLocalization.Away.lift_eq]
    exact f.commutes c

@[simp]
theorem fermatAwayLift_algebraMap {p : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (x : A) (f : A →ₐ[ZMod p] B) (hx : IsRingUnit (f x)) (a : A) :
    fermatAwayLift x f hx (algebraMap A (Localization.Away x) a) = f a :=
  IsLocalization.Away.lift_eq (x := x) hx a

theorem fermatAwayLift_comp_algHom {p : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (x : A) (f : A →ₐ[ZMod p] B) (hx : IsRingUnit (f x)) :
    (fermatAwayLift x f hx).comp (Algebra.algHom (ZMod p) A (Localization.Away x)) = f := by
  apply AlgHom.ext
  intro a
  exact fermatAwayLift_algebraMap x f hx a

theorem fermatAway_algHom_ext {p : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (x : A)
    {g₁ g₂ : Localization.Away x →ₐ[ZMod p] B}
    (h : ∀ a : A, g₁ (algebraMap A (Localization.Away x) a) =
      g₂ (algebraMap A (Localization.Away x) a)) : g₁ = g₂ := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers x)
  exact RingHom.ext h

/-- Generic ring-unit helpers avoiding `OreLocalization` diamonds. -/
theorem isRingUnit_mul {R : Type*} [CommRing R] {a b : R}
    (ha : IsRingUnit a) (hb : IsRingUnit b) : IsRingUnit (a * b) :=
  ha.mul hb

theorem isRingUnit_inv_val {R : Type*} [CommRing R] {a : R} (ha : IsRingUnit a) :
    IsRingUnit (@Units.val R (ringMonoid R) ha.unit⁻¹) :=
  @Units.isUnit R (ringMonoid R) ha.unit⁻¹

theorem isRingUnit_mul_inv {R : Type*} [CommRing R] {a : R} (ha : IsRingUnit a) :
    a * (@Units.val R (ringMonoid R) ha.unit⁻¹) = 1 :=
  (congrArg (· * @Units.val R (ringMonoid R) ha.unit⁻¹) ha.unit_spec.symm).trans
    (@Units.mul_inv R (ringMonoid R) ha.unit)

theorem isRingUnit_inv_mul {R : Type*} [CommRing R] {a : R} (ha : IsRingUnit a) :
    (@Units.val R (ringMonoid R) ha.unit⁻¹) * a = 1 :=
  (congrArg (@Units.val R (ringMonoid R) ha.unit⁻¹ * ·) ha.unit_spec.symm).trans
    (@Units.inv_mul R (ringMonoid R) ha.unit)

theorem isRingUnit_of_mul_left {R : Type*} [CommRing R] {a b : R}
    (h : IsRingUnit (a * b)) : IsRingUnit a :=
  isUnit_of_mul_isUnit_left h

theorem isRingUnit_of_mul_right {R : Type*} [CommRing R] {a b : R}
    (h : IsRingUnit (a * b)) : IsRingUnit b :=
  isUnit_of_mul_isUnit_right h

/-- Swap isomorphism `V_{jb} ∩ V_{ia} ≃ V_{ia} ∩ V_{jb}`. -/
def fermatOverlapSwapHom (p : ℕ) (ia jb : FermatChartIndex) :
    fermatOverlapRing p jb ia →ₐ[ZMod p] fermatOverlapRing p ia jb :=
  fermatAwayLift (fermatChartVariable p jb ia.val.1 * fermatChartVariable p jb ia.val.2)
    (fermatOverlapResRight p ia jb)
    (by
      rw [map_mul, fermatOverlapResRight_variable, fermatOverlapResRight_variable,
        fermatOverlapVar_proj, one_mul]
      exact isRingUnit_mul
        (isRingUnit_mul (fermatOverlapVar_isUnit_i p ia jb) (isRingUnit_inv_val _))
        (isRingUnit_inv_val _))

theorem fermatOverlapSwapHom_resLeft (p : ℕ) (ia jb : FermatChartIndex) :
    (fermatOverlapSwapHom p ia jb).comp (fermatOverlapResLeft p jb ia) =
      fermatOverlapResRight p ia jb :=
  fermatAwayLift_comp_algHom _ _ _

theorem fermatOverlapSwapHom_comp (p : ℕ) (ia jb : FermatChartIndex) :
    (fermatOverlapSwapHom p ia jb).comp (fermatOverlapSwapHom p jb ia) =
      AlgHom.id (ZMod p) (fermatOverlapRing p ia jb) := by
  have hleft : ((fermatOverlapSwapHom p ia jb).comp (fermatOverlapSwapHom p jb ia)).comp
      (fermatOverlapResLeft p ia jb) = fermatOverlapResLeft p ia jb := by
    rw [AlgHom.comp_assoc, fermatOverlapSwapHom_resLeft]
    apply fermatChartHom_ext
    intro r
    simp only [AlgHom.comp_apply, fermatOverlapResRight_variable, map_mul]
    have hvar (s : Fin 6) : fermatOverlapSwapHom p ia jb (fermatOverlapVar p jb ia s) =
        fermatOverlapResRight p ia jb (fermatChartVariable p jb s) :=
      AlgHom.congr_fun (fermatOverlapSwapHom_resLeft p ia jb) (fermatChartVariable p jb s)
    rw [hvar, fermatOverlapResRight_variable]
    let inv_a := @Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p jb ia).unit⁻¹
    let inv_b := @Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p ia jb).unit⁻¹
    have hmap_a : fermatOverlapSwapHom p ia jb (fermatOverlapVar p jb ia ia.val.2) = inv_b := by
      rw [hvar, fermatOverlapResRight_variable, fermatOverlapVar_proj, one_mul]
    have hmap_inva : fermatOverlapSwapHom p ia jb inv_a = fermatOverlapVar p ia jb jb.val.2 := by
      have hmul : inv_b * fermatOverlapSwapHom p ia jb inv_a = 1 := by
        rw [← hmap_a, ← map_mul, isRingUnit_mul_inv (fermatOverlapVar_isUnit_b p jb ia), map_one]
      calc
        fermatOverlapSwapHom p ia jb inv_a
            = (fermatOverlapVar p ia jb jb.val.2 * inv_b) *
                fermatOverlapSwapHom p ia jb inv_a := by
                rw [isRingUnit_mul_inv (fermatOverlapVar_isUnit_b p ia jb), one_mul]
        _ = fermatOverlapVar p ia jb jb.val.2 * (inv_b * fermatOverlapSwapHom p ia jb inv_a) :=
              mul_assoc _ _ _
        _ = fermatOverlapVar p ia jb jb.val.2 := by rw [hmul, mul_one]
    change (fermatOverlapVar p ia jb r * inv_b) * fermatOverlapSwapHom p ia jb inv_a =
      fermatOverlapVar p ia jb r
    rw [hmap_inva, mul_assoc, isRingUnit_inv_mul (fermatOverlapVar_isUnit_b p ia jb), mul_one]
  apply fermatAway_algHom_ext
  intro a
  exact AlgHom.congr_fun hleft a

def fermatOverlapSwap (p : ℕ) (ia jb : FermatChartIndex) :
    fermatOverlapRing p jb ia ≃ₐ[ZMod p] fermatOverlapRing p ia jb :=
  AlgEquiv.ofAlgHom (fermatOverlapSwapHom p ia jb) (fermatOverlapSwapHom p jb ia)
    (fermatOverlapSwapHom_comp p ia jb) (fermatOverlapSwapHom_comp p jb ia)

/-- Triple overlap ring `V_{ia} ∩ V_{jb} ∩ V_{kc}` in the coordinates of `ia`. -/
abbrev fermatTripleRing (p : ℕ) (ia jb kc : FermatChartIndex) :=
  Localization.Away
    ((fermatChartVariable p ia jb.val.1 * fermatChartVariable p ia jb.val.2) *
     (fermatChartVariable p ia kc.val.1 * fermatChartVariable p ia kc.val.2))

def fermatTripleRes0 (p : ℕ) (ia jb kc : FermatChartIndex) :
    fermatChartRing p ia →ₐ[ZMod p] fermatTripleRing p ia jb kc :=
  Algebra.algHom (ZMod p) (fermatChartRing p ia) (fermatTripleRing p ia jb kc)

def fermatTripleVar (p : ℕ) (ia jb kc : FermatChartIndex) (r : Fin 6) :
    fermatTripleRing p ia jb kc :=
  fermatTripleRes0 p ia jb kc (fermatChartVariable p ia r)

theorem fermatTripleVar_isUnit_jb (p : ℕ) (ia jb kc : FermatChartIndex) :
    IsRingUnit (fermatTripleRes0 p ia jb kc
      (fermatChartVariable p ia jb.val.1 * fermatChartVariable p ia jb.val.2)) :=
  away_isUnit_mul_left (S := fermatTripleRing p ia jb kc)
    (fermatChartVariable p ia jb.val.1 * fermatChartVariable p ia jb.val.2)
    (fermatChartVariable p ia kc.val.1 * fermatChartVariable p ia kc.val.2)

theorem fermatTripleVar_isUnit_kc (p : ℕ) (ia jb kc : FermatChartIndex) :
    IsRingUnit (fermatTripleRes0 p ia jb kc
      (fermatChartVariable p ia kc.val.1 * fermatChartVariable p ia kc.val.2)) :=
  away_isUnit_mul_right (S := fermatTripleRing p ia jb kc)
    (fermatChartVariable p ia jb.val.1 * fermatChartVariable p ia jb.val.2)
    (fermatChartVariable p ia kc.val.1 * fermatChartVariable p ia kc.val.2)

def fermatTripleRes01 (p : ℕ) (ia jb kc : FermatChartIndex) :
    fermatOverlapRing p ia jb →ₐ[ZMod p] fermatTripleRing p ia jb kc :=
  fermatAwayLift (fermatChartVariable p ia jb.val.1 * fermatChartVariable p ia jb.val.2)
    (fermatTripleRes0 p ia jb kc) (fermatTripleVar_isUnit_jb p ia jb kc)

def fermatTripleRes02 (p : ℕ) (ia jb kc : FermatChartIndex) :
    fermatOverlapRing p ia kc →ₐ[ZMod p] fermatTripleRing p ia jb kc :=
  fermatAwayLift (fermatChartVariable p ia kc.val.1 * fermatChartVariable p ia kc.val.2)
    (fermatTripleRes0 p ia jb kc) (fermatTripleVar_isUnit_kc p ia jb kc)

theorem fermatTripleRes01_resLeft (p : ℕ) (ia jb kc : FermatChartIndex) :
    (fermatTripleRes01 p ia jb kc).comp (fermatOverlapResLeft p ia jb) =
      fermatTripleRes0 p ia jb kc :=
  fermatAwayLift_comp_algHom _ _ _

theorem fermatTripleRes02_resLeft (p : ℕ) (ia jb kc : FermatChartIndex) :
    (fermatTripleRes02 p ia jb kc).comp (fermatOverlapResLeft p ia kc) =
      fermatTripleRes0 p ia jb kc :=
  fermatAwayLift_comp_algHom _ _ _

def fermatTripleRes12 (p : ℕ) (ia jb kc : FermatChartIndex) :
    fermatOverlapRing p jb kc →ₐ[ZMod p] fermatTripleRing p ia jb kc :=
  fermatAwayLift (fermatChartVariable p jb kc.val.1 * fermatChartVariable p jb kc.val.2)
    ((fermatTripleRes01 p ia jb kc).comp (fermatOverlapResRight p ia jb))
    (by
      have hkc : IsRingUnit (fermatTripleVar p ia jb kc kc.val.1 *
          fermatTripleVar p ia jb kc kc.val.2) := by
        simpa only [fermatTripleVar, map_mul] using fermatTripleVar_isUnit_kc p ia jb kc
      have hvar (r : Fin 6) : fermatTripleRes01 p ia jb kc (fermatOverlapVar p ia jb r) =
          fermatTripleVar p ia jb kc r :=
        AlgHom.congr_fun (fermatTripleRes01_resLeft p ia jb kc) (fermatChartVariable p ia r)
      simp only [AlgHom.comp_apply, map_mul, fermatOverlapResRight_variable, hvar]
      have hinv : IsRingUnit (fermatTripleRes01 p ia jb kc
          (@Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p ia jb).unit⁻¹)) :=
        isRingUnit_map (fermatTripleRes01 p ia jb kc).toRingHom (isRingUnit_inv_val _)
      have hk1 : IsRingUnit (fermatTripleVar p ia jb kc kc.val.1) :=
        isRingUnit_of_mul_left hkc
      have hk2 : IsRingUnit (fermatTripleVar p ia jb kc kc.val.2) :=
        isRingUnit_of_mul_right hkc
      exact isRingUnit_mul (isRingUnit_mul hk1 hinv) (isRingUnit_mul hk2 hinv))

theorem fermatTripleRes12_resLeft (p : ℕ) (ia jb kc : FermatChartIndex) :
    (fermatTripleRes12 p ia jb kc).comp (fermatOverlapResLeft p jb kc) =
      (fermatTripleRes01 p ia jb kc).comp (fermatOverlapResRight p ia jb) :=
  fermatAwayLift_comp_algHom _ _ _

theorem fermatTripleRes12_resRight (p : ℕ) (ia jb kc : FermatChartIndex) :
    (fermatTripleRes12 p ia jb kc).comp (fermatOverlapResRight p jb kc) =
      (fermatTripleRes02 p ia jb kc).comp (fermatOverlapResRight p ia kc) := by
  apply fermatChartHom_ext
  intro r
  simp only [AlgHom.comp_apply, fermatOverlapResRight_variable, map_mul]
  have h01 (s : Fin 6) : fermatTripleRes01 p ia jb kc (fermatOverlapVar p ia jb s) =
      fermatTripleVar p ia jb kc s :=
    AlgHom.congr_fun (fermatTripleRes01_resLeft p ia jb kc) (fermatChartVariable p ia s)
  have h02 (s : Fin 6) : fermatTripleRes02 p ia jb kc (fermatOverlapVar p ia kc s) =
      fermatTripleVar p ia jb kc s :=
    AlgHom.congr_fun (fermatTripleRes02_resLeft p ia jb kc) (fermatChartVariable p ia s)
  have h12 (s : Fin 6) : fermatTripleRes12 p ia jb kc (fermatOverlapVar p jb kc s) =
      fermatTripleRes01 p ia jb kc (fermatOverlapResRight p ia jb (fermatChartVariable p jb s)) :=
    AlgHom.congr_fun (fermatTripleRes12_resLeft p ia jb kc) (fermatChartVariable p jb s)
  rw [h12, fermatOverlapResRight_variable, map_mul, h01, h02]
  let inv_c_jb := @Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p jb kc).unit⁻¹
  let inv_b_ia := @Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p ia jb).unit⁻¹
  let inv_c_ia := @Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p ia kc).unit⁻¹
  have hmap_cjb : fermatTripleRes12 p ia jb kc (fermatOverlapVar p jb kc kc.val.2) =
      fermatTripleVar p ia jb kc kc.val.2 * fermatTripleRes01 p ia jb kc inv_b_ia := by
    rw [h12, fermatOverlapResRight_variable, map_mul, h01]
  have hL : fermatTripleVar p ia jb kc kc.val.2 *
      (fermatTripleRes01 p ia jb kc inv_b_ia * fermatTripleRes12 p ia jb kc inv_c_jb) = 1 := by
    rw [← mul_assoc, ← hmap_cjb, ← map_mul,
      isRingUnit_mul_inv (fermatOverlapVar_isUnit_b p jb kc), map_one]
  have hR : fermatTripleVar p ia jb kc kc.val.2 *
      fermatTripleRes02 p ia jb kc inv_c_ia = 1 := by
    rw [← h02 kc.val.2, ← map_mul,
      isRingUnit_mul_inv (fermatOverlapVar_isUnit_b p ia kc), map_one]
  have hcancel : fermatTripleRes01 p ia jb kc inv_b_ia * fermatTripleRes12 p ia jb kc inv_c_jb =
      fermatTripleRes02 p ia jb kc inv_c_ia := by
    calc
      fermatTripleRes01 p ia jb kc inv_b_ia * fermatTripleRes12 p ia jb kc inv_c_jb
          = (fermatTripleRes02 p ia jb kc inv_c_ia * fermatTripleVar p ia jb kc kc.val.2) *
              (fermatTripleRes01 p ia jb kc inv_b_ia * fermatTripleRes12 p ia jb kc inv_c_jb) := by
              rw [mul_comm (fermatTripleRes02 p ia jb kc inv_c_ia), hR, one_mul]
      _ = fermatTripleRes02 p ia jb kc inv_c_ia *
            (fermatTripleVar p ia jb kc kc.val.2 *
              (fermatTripleRes01 p ia jb kc inv_b_ia * fermatTripleRes12 p ia jb kc inv_c_jb)) :=
            mul_assoc _ _ _
      _ = fermatTripleRes02 p ia jb kc inv_c_ia := by rw [hL, mul_one]
  change (fermatTripleVar p ia jb kc r * fermatTripleRes01 p ia jb kc inv_b_ia) *
      fermatTripleRes12 p ia jb kc inv_c_jb =
    fermatTripleVar p ia jb kc r * fermatTripleRes02 p ia jb kc inv_c_ia
  rw [mul_assoc, hcancel]

/-- Over `ZMod p`, every algebra is canonically isomorphic to its relative Frobenius twist. -/
def fermatFrobTwistEquiv (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra (ZMod p) A] :
    A ≃ₐ[ZMod p] FrobTwist (ZMod p) p A :=
  let fwd : A →ₐ[ZMod p] FrobTwist (ZMod p) p A :=
    { toFun := fun a ↦ FrobTwist.tmul (ZMod p) p A a 1
      map_one' := rfl
      map_mul' := fun a b ↦ by
        change TensorProduct.tmul (ZMod p) (a * b) (FrobScalar.of (ZMod p) p 1) =
          TensorProduct.tmul (ZMod p) a (FrobScalar.of (ZMod p) p 1) *
            TensorProduct.tmul (ZMod p) b (FrobScalar.of (ZMod p) p 1)
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, mul_one]
      map_zero' := by
        change TensorProduct.tmul (ZMod p) (0 : A) (FrobScalar.of (ZMod p) p 1) = 0
        exact TensorProduct.zero_tmul _ _
      map_add' := fun a b ↦ by
        change TensorProduct.tmul (ZMod p) (a + b) (FrobScalar.of (ZMod p) p 1) =
          TensorProduct.tmul (ZMod p) a (FrobScalar.of (ZMod p) p 1) +
            TensorProduct.tmul (ZMod p) b (FrobScalar.of (ZMod p) p 1)
        exact TensorProduct.add_tmul _ _ _
      commutes' := fun r ↦ by
        change TensorProduct.tmul (ZMod p) (algebraMap (ZMod p) A r) (FrobScalar.of (ZMod p) p 1) =
          TensorProduct.tmul (ZMod p) 1 (FrobScalar.of (ZMod p) p r)
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
        congr 1
        change r ^ p * (1 : ZMod p) = r
        rw [mul_one, ZMod.pow_card] }
  let scalarBack : FrobScalar (ZMod p) p →ₐ[ZMod p] A :=
    { __ := (algebraMap (ZMod p) A).comp (FrobScalar.of (ZMod p) p).symm.toRingHom
      commutes' := fun r ↦ by
        change algebraMap (ZMod p) A (r ^ p) = algebraMap (ZMod p) A r
        rw [ZMod.pow_card] }
  let bwd : FrobTwist (ZMod p) p A →ₐ[ZMod p] A :=
    { __ := (Algebra.TensorProduct.lift (AlgHom.id (ZMod p) A) scalarBack
        (fun _ _ ↦ Commute.all _ _)).toRingHom
      commutes' := fun r ↦ by
        change (1 : A) * algebraMap (ZMod p) A r = algebraMap (ZMod p) A r
        rw [one_mul] }
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply AlgHom.ext
      intro x
      induction x using FrobTwist.induction_on with
      | pure a r =>
        change FrobTwist.tmul (ZMod p) p A (a * algebraMap (ZMod p) A r) 1 =
          FrobTwist.tmul (ZMod p) p A a r
        change TensorProduct.tmul (ZMod p) (a * algebraMap (ZMod p) A r)
            (FrobScalar.of (ZMod p) p 1) =
          TensorProduct.tmul (ZMod p) a (FrobScalar.of (ZMod p) p r)
        rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
        congr 1
        change r ^ p * (1 : ZMod p) = r
        rw [mul_one, ZMod.pow_card]
      | add x y hx hy =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx hy ⊢
        rw [map_add, map_add, hx, hy])
    (by
      apply AlgHom.ext
      intro a
      change a * algebraMap (ZMod p) A 1 = a
      rw [map_one, mul_one])

@[simp]
theorem fermatFrobTwistEquiv_apply (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] (a : A) :
    fermatFrobTwistEquiv p A a = FrobTwist.tmul (ZMod p) p A a 1 := rfl

theorem fermatFrobTwistEquiv_natural (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (f : A →ₐ[ZMod p] B) :
    (FrobTwist.map (p := p) f).comp (fermatFrobTwistEquiv p A).toAlgHom =
      (fermatFrobTwistEquiv p B).toAlgHom.comp f := by
  apply AlgHom.ext
  intro a
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, fermatFrobTwistEquiv_apply, FrobTwist.map_tmul]

theorem fermatFrobTwistEquiv_poly (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (fermatFrobTwistEquiv p (MvPolynomial (Fin n) (ZMod p))).toAlgHom =
      (polynomialTwistEquiv (ZMod p) p (Fin n)).toAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgEquiv.coe_toAlgHom, fermatFrobTwistEquiv_apply, polynomialTwistEquiv_X]

/-- Non-zero-divisors are preserved by away localizations. -/
theorem mem_nonZeroDivisors_localization_away {R : Type*} [CommRing R] (h x : R)
    (hx : x ∈ nonZeroDivisors R) :
    algebraMap R (Localization.Away h) x ∈ nonZeroDivisors (Localization.Away h) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) y
  have hy' : IsLocalization.mk' (Localization.Away h) (r * x) s = 0 := by
    rw [← IsLocalization.mk'_one (M := Submonoid.powers h) (Localization.Away h) x,
      ← IsLocalization.mk'_mul, mul_one] at hy
    exact hy
  obtain ⟨t, ht⟩ := (IsLocalization.mk'_eq_zero_iff (S := Localization.Away h) (r * x) s).mp hy'
  have h0 : (t.val * r) * x = 0 := by linear_combination ht
  have htr : t.val * r = 0 := (mem_nonZeroDivisors_iff_right.mp hx) _ h0
  exact (IsLocalization.mk'_eq_zero_iff (S := Localization.Away h) r s).mpr ⟨t, htr⟩

/-- Every nonzero polynomial in `FermatBase p` is a non-zero-divisor in `fermatChartRing p ia`. -/
theorem fermatChartCoordinates_mem_nonZeroDivisors {p : ℕ} [Fact p.Prime]
    (ia : FermatChartIndex) {g : FermatBase p} (hg : g ≠ 0) :
    fermatChartCoordinates p ia g ∈ nonZeroDivisors (fermatChartRing p ia) := by
  have hadj : algebraMap (FermatBase p) (AdjoinRoot (fermatChartEquation p)) g ∈
      nonZeroDivisors (AdjoinRoot (fermatChartEquation p)) := by
    let pb := AdjoinRoot.powerBasis' (fermatChartEquation_monic p)
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    apply pb.basis.repr.injective
    apply Finsupp.ext
    intro i
    have h0 : pb.basis.repr (g • y) i = 0 := by
      rw [Algebra.smul_def, mul_comm, hy, map_zero, Finsupp.zero_apply]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
    simpa only [map_zero, Finsupp.zero_apply] using (mul_eq_zero.mp h0).resolve_left hg
  exact mem_nonZeroDivisors_localization_away
    (AdjoinRoot.mk (fermatChartEquation p) Polynomial.X) _ hadj

/-- Every coordinate `r ≠ ia.1` is a non-zero-divisor in `fermatOverlapRing p ia jb`. -/
theorem fermatOverlapVar_mem_nonZeroDivisors {p : ℕ} [Fact p.Prime]
    (ia jb : FermatChartIndex) {r : Fin 6} (hr : r ≠ ia.val.1) :
    fermatOverlapVar p ia jb r ∈ nonZeroDivisors (fermatOverlapRing p ia jb) := by
  apply mem_nonZeroDivisors_localization_away
  unfold fermatChartVariable
  by_cases ha : r = ia.val.2
  · simp [ha]
  · simp [ha, hr]
    exact fermatChartCoordinates_mem_nonZeroDivisors ia (MvPolynomial.X_ne_zero _)

/-- An injective algebra map preserving an étale Frobenius square is injective on `deRhamModule`. -/
theorem deRhamMap_injective_of_frobSquare {p : ℕ} [Fact p.Prime] {A B : Type}
    [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (n r : ℕ) (φ : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] A)
    [HasEtaleFrobSquare (ZMod p) p φ]
    (f : A →ₐ[ZMod p] B) [HasEtaleFrobSquare (ZMod p) p (f.comp φ)]
    (hf : Function.Injective f) :
    Function.Injective (deRhamMap f r) := by
  intro ω η h
  apply (etaleFormBasis (ZMod p) p n φ r).repr.injective
  ext S
  apply hf
  have hcomp : ∀ x : deRhamModule (ZMod p) A r,
      (etaleFormBasis (ZMod p) p n (f.comp φ) r).repr (deRhamMap f r x) S =
        f ((etaleFormBasis (ZMod p) p n φ r).repr x S) := by
    intro x
    obtain ⟨v, rfl⟩ := (etaleFormBasis (ZMod p) p n φ r).repr.symm.surjective x
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
    | single T a =>
      have hbasis : deRhamMap f r (etaleFormBasis (ZMod p) p n φ r T) =
          etaleFormBasis (ZMod p) p n (f.comp φ) r T := by
        rw [← etaleFormBasis_map, ← LinearMap.comp_apply, ← deRhamMap_comp, etaleFormBasis_map]
      rw [Module.Basis.repr_symm_single, deRhamMap_smul, hbasis,
        map_smul, Module.Basis.repr_self, map_smul, Module.Basis.repr_self]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases hTS : T = S
      · subst hTS; simp
      · simp [hTS]
  rw [← hcomp ω, ← hcomp η, h]

/-! ## Section 3: Homogeneous Fermat Forms, `fermatGamma`, and Closed Lift `fermatBeta` -/

/-- Integer chart orientation matching `fermatChartOrientation`. -/
def fermatOrientInt (i a : Fin 6) : ℤ :=
  if i = a then 0 else (-1 : ℤ) ^ (a.val + i.val - if a < i then 1 else 0)

/-- Completely antisymmetric integer sign on triples in `Fin 6`. -/
def fermatEpsInt (i j r : Fin 6) : ℤ :=
  if i = j ∨ i = r ∨ j = r then 0
  else (-1 : ℤ) ^ (i.val + j.val + r.val -
    (if i < j then 1 else 0) - (if i < r then 1 else 0) - (if j < r then 1 else 0))

theorem fermatOrientInt_cast (p : ℕ) (ia : FermatChartIndex) :
    (fermatOrientInt ia.val.1 ia.val.2 : ZMod p) = fermatChartOrientation p ia := by
  simp only [fermatOrientInt, ia.property, ite_false, fermatChartOrientation, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

theorem fermatOrientInt_swap (i j : Fin 6) :
    fermatOrientInt j i = -fermatOrientInt i j := by
  decide +revert +kernel

theorem fermatEpsInt_swap_12 (i j r : Fin 6) :
    fermatEpsInt j i r = -fermatEpsInt i j r := by
  decide +revert +kernel

theorem fermatEpsInt_swap_23 (i j r : Fin 6) :
    fermatEpsInt i r j = -fermatEpsInt i j r := by
  decide +revert +kernel

theorem fermatEpsInt_cycle (i j r : Fin 6) :
    fermatEpsInt j r i = fermatEpsInt i j r := by
  decide +revert +kernel

theorem fermatEpsInt_insert_sign (i j r : Fin 6) (h : i ≠ j ∧ i ≠ r ∧ j ≠ r) :
    fermatEpsInt i j r * (-1 : ℤ) ^ ((fermatCoordinateSet i j).filter (· < r)).card =
      fermatOrientInt j i := by
  revert i j r h; decide +kernel

theorem fermatEpsInt_insert_first (i j r : Fin 6) (h : i ≠ j ∧ i ≠ r ∧ j ≠ r) :
    fermatEpsInt i j r * (-1 : ℤ) ^ ((fermatCoordinateSet j r).filter (· < i)).card =
      -fermatOrientInt j r := by
  revert i j r h; decide +kernel

theorem fermatEpsInt_insert_second (i j r : Fin 6) (h : i ≠ j ∧ i ≠ r ∧ j ≠ r) :
    fermatEpsInt i j r * (-1 : ℤ) ^ ((fermatCoordinateSet i r).filter (· < j)).card =
      fermatOrientInt i r := by
  revert i j r h; decide +kernel

theorem fermatEpsInt_insert_a_sign (i a t : Fin 6) (h : i ≠ a ∧ i ≠ t ∧ a ≠ t) :
    fermatEpsInt i a t * (-1 : ℤ) ^ ((fermatCoordinateSet i a).filter (· < t)).card =
      -fermatOrientInt i a := by
  revert i a t h; decide +kernel

theorem fermatOrientInt_glue_sign (i j a : Fin 6) (h : i ≠ j ∧ i ≠ a ∧ j ≠ a) :
    fermatOrientInt j a *
      (-1 : ℤ) ^ (1 + ((fermatCoordinateSet j a).filter (· < i)).card +
        ((fermatCoordinateSet i a).filter (· < j)).card) = fermatOrientInt i a := by
  revert i j a h; decide +kernel

theorem fermatEpsInt_scale_pair (i j r s : Fin 6)
    (h1 : i ≠ j ∧ i ≠ r ∧ j ≠ r) (h2 : s ∈ ((Finset.univ.erase i).erase j).erase r) :
    fermatEpsInt i j r *
        (-1 : ℤ) ^ ((((Finset.univ.erase i).erase j).erase r).filter (· < s)).card +
      fermatEpsInt i j s *
        (-1 : ℤ) ^ ((((Finset.univ.erase i).erase j).erase s).filter (· < r)).card = 0 := by
  revert i j r s h1 h2; decide +kernel

theorem fermatOrientInt_scale_pair (i r s : Fin 6)
    (h1 : i ≠ r) (h2 : s ∈ fermatCoordinateSet i r) :
    fermatOrientInt i r * (-1 : ℤ) ^ ((fermatCoordinateSet i r).filter (· < s)).card +
      fermatOrientInt i s * (-1 : ℤ) ^ ((fermatCoordinateSet i s).filter (· < r)).card = 0 := by
  revert i r s h1 h2; decide +kernel

theorem fermatCocycle_sign_i (i j k r : Fin 6)
    (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) (hr : r ∈ ((Finset.univ.erase i).erase j).erase k) :
    fermatEpsInt j k r *
      (-1 : ℤ) ^ ((((Finset.univ.erase j).erase k).erase r).filter (· < i)).card =
      -fermatEpsInt j k i *
        (-1 : ℤ) ^ ((((Finset.univ.erase i).erase j).erase k).filter (· < r)).card := by
  revert i j k r h hr; decide +kernel

theorem fermatTripleComplement_card {i j r : Fin 6} (h : i ≠ j ∧ i ≠ r ∧ j ≠ r) :
    (((Finset.univ.erase i).erase j).erase r).card = 3 := by
  have h1 : j ∈ (Finset.univ : Finset (Fin 6)).erase i := by simp [h.1.symm]
  have h2 : r ∈ ((Finset.univ : Finset (Fin 6)).erase i).erase j := by simp [h.2.1.symm, h.2.2.symm]
  rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
    Finset.card_erase_of_mem (Finset.mem_univ i)]
  decide

/-- Ordered exterior product of `D (v s)` over `s ∈ S` for any `S : Finset (Fin 6)`. -/
def fermatWedge (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (k : ℕ) (S : Finset (Fin 6)) (hS : S.card = k) :
    deRhamModule (ZMod p) A k :=
  exteriorPower.ιMulti A k
    (fun t : Fin k ↦ KaehlerDifferential.D (ZMod p) A (v (S.orderEmbOfFin hS t)))

theorem fermatWedge_natural (p : ℕ) {A B : Type} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (f : A →ₐ[ZMod p] B)
    (v : Fin 6 → A) (k : ℕ) (S : Finset (Fin 6)) (hS : S.card = k) :
    deRhamMap f k (fermatWedge p v k S hS) = fermatWedge p (f ∘ v) k S hS := by
  unfold fermatWedge
  rw [deRhamMap_ιMulti]
  congr 1
  funext t
  exact kaehlerMap_D f _

theorem fermatWedge_closed (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (k : ℕ) (S : Finset (Fin 6)) (hS : S.card = k) :
    deRhamDiff (ZMod p) A k (fermatWedge p v k S hS) = 0 :=
  Subtype.ext (exactDifferentialWedge_closed (ZMod p) A k (fun t ↦ v (S.orderEmbOfFin hS t)))

theorem fermatWedge_eq_zero_of_D_eq_zero (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (k : ℕ) (S : Finset (Fin 6)) (hS : S.card = k)
    {a : Fin 6} (ha : a ∈ S) (hD : KaehlerDifferential.D (ZMod p) A (v a) = 0) :
    fermatWedge p v k S hS = 0 := by
  let e := S.orderEmbOfFin hS
  have hmem : a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ha
  obtain ⟨t, ht⟩ := hmem
  unfold fermatWedge
  exact (exteriorPower.ιMulti A k).map_coord_zero t (by dsimp [e] at ht; rw [ht, hD])

/-- Wedging `D (v x)` on the left of `fermatWedge p v k S` inserts `x` with its ordered sign. -/
theorem fermatWedge_insert_coe (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (k : ℕ) (S : Finset (Fin 6)) (hS : S.card = k)
    {x : Fin 6} (_hx : x ∉ S) (hSx : (insert x S).card = k + 1) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v x)) *
        (fermatWedge p v k S hS).val =
      ((-1 : ℤ) ^ (S.filter (· < x)).card) • (fermatWedge p v (k + 1) (insert x S) hSx).val := by
  let e := (insert x S).orderEmbOfFin hSx
  have hxmem : x ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_self x S
  obtain ⟨idx, hidx⟩ := hxmem
  have hS_emb : (fun t : Fin k ↦ e (idx.succAbove t)) = S.orderEmbOfFin hS := by
    apply Finset.orderEmbOfFin_unique hS
    · intro t
      have hmem : e (idx.succAbove t) ∈ insert x S := Finset.orderEmbOfFin_mem _ hSx _
      rcases Finset.mem_insert.mp hmem with heq | hmemS
      · exfalso
        have : idx.succAbove t = idx := e.injective (heq.trans hidx.symm)
        exact idx.succAbove_ne t this
      · exact hmemS
    · exact e.strictMono.comp (Fin.strictMono_succAbove idx)
  have hcard_lt : (S.filter (· < x)).card = idx.val := by
    have himg : (Finset.univ.filter (fun t : Fin (k + 1) ↦ t < idx)).image e =
        S.filter (· < x) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hlt : e t < x := hidx ▸ e.strictMono ht
        have hmem : e t ∈ insert x S := Finset.orderEmbOfFin_mem _ hSx t
        rcases Finset.mem_insert.mp hmem with heq | hmemS
        · exact absurd heq (ne_of_lt hlt)
        · exact ⟨hmemS, hlt⟩
      · rintro ⟨hyS, hylt⟩
        have hymem : y ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_insert_of_mem hyS
        obtain ⟨t, rfl⟩ := hymem
        refine ⟨t, ?_, rfl⟩
        exact e.lt_iff_lt.mp (hidx.symm ▸ hylt)
    rw [← himg, Finset.card_image_of_injective _ e.injective]
    simpa only [Fin.card_Iio] using
      congrArg Finset.card (show Finset.univ.filter (fun t : Fin (k + 1) ↦ t < idx) =
        Finset.Iio idx by ext t; simp)
  rw [hcard_lt]
  let w : Fin (k + 1) → KaehlerDifferential (ZMod p) A :=
    fun t ↦ KaehlerDifferential.D (ZMod p) A (v (e t))
  have h1 : ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v x)) *
      (fermatWedge p v k S hS).val =
      ExteriorAlgebra.ιMulti A (k + 1) (Fin.cons (w idx) (idx.removeNth w)) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    change ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v x)) *
        ExteriorAlgebra.ιMulti A k (fun t ↦ KaehlerDifferential.D (ZMod p) A (v (S.orderEmbOfFin hS t))) =
      ExteriorAlgebra.ι A (w idx) * ExteriorAlgebra.ιMulti A k (idx.removeNth w)
    rw [← hS_emb]
    simp only [w, hidx]
    rfl
  rw [h1, Fin.cons_removeNth_eq_comp_cycleRange_symm, AlternatingMap.map_perm]
  simp only [Equiv.Perm.sign_symm, Fin.sign_cycleRange, Units.smul_def,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rfl

/-- Wedging `D (v x)` on the left of `fermatWedge p v k S` vanishes if `x ∈ S`. -/
theorem fermatWedge_mul_mem_coe (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (k : ℕ) (S : Finset (Fin 6)) (hS : S.card = k)
    {x : Fin 6} (hx : x ∈ S) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v x)) *
        (fermatWedge p v k S hS).val = 0 := by
  let e := S.orderEmbOfFin hS
  have hxmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨idx, hidx⟩ := hxmem
  let w : Fin k → KaehlerDifferential (ZMod p) A :=
    fun t ↦ KaehlerDifferential.D (ZMod p) A (v (e t))
  change ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v x)) *
      ExteriorAlgebra.ιMulti A k w = 0
  rw [← hidx]
  have h1 : ExteriorAlgebra.ι A (w idx) * ExteriorAlgebra.ιMulti A k w =
      ExteriorAlgebra.ιMulti A (k + 1) (Fin.cons (w idx) w) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rfl
  rw [h1]
  exact (ExteriorAlgebra.ιMulti A (k + 1)).map_eq_zero_of_eq (Fin.cons (w idx) w)
    (i := 0) (j := idx.succ) (by simp) (Fin.succ_ne_zero idx).symm

/-- Rewriting `fermatWedge` after swapping one coordinate in `S` via a linear relation. -/
theorem fermatWedge_replace_coe (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (k : ℕ) (S : Finset (Fin 6)) (hS : S.card = k + 1)
    {x : Fin 6} (hx : x ∈ S)
    (η : KaehlerDifferential (ZMod p) A)
    (hη : KaehlerDifferential.D (ZMod p) A (v x) = η) :
    (fermatWedge p v (k + 1) S hS).val =
      ((-1 : ℤ) ^ ((S.erase x).filter (· < x)).card) •
        (ExteriorAlgebra.ι A η *
          (fermatWedge p v k (S.erase x) (by rw [Finset.card_erase_of_mem hx, hS]; omega)).val) := by
  have hins : insert x (S.erase x) = S := Finset.insert_erase hx
  have hcard : (S.erase x).card = k := by rw [Finset.card_erase_of_mem hx, hS]; omega
  have h := fermatWedge_insert_coe p v k (S.erase x) hcard (Finset.notMem_erase x S)
    (by rw [hins, hS])
  rw [hη] at h
  have hcast : (fermatWedge p v (k + 1) (insert x (S.erase x)) (by rw [hins, hS])).val =
      (fermatWedge p v (k + 1) S hS).val := by
    congr 1
    simp only [hins]
  rw [hcast] at h
  have h2 := congrArg (fun z ↦ ((-1 : ℤ) ^ ((S.erase x).filter (· < x)).card) • z) h
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul] at h2
  exact h2.symm

/-- Scaling all 6 coordinates by `u` in `fermatWedge`: exact expansion in `u^k` and `du`. -/
theorem fermatWedge_scale_coe (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (u : A) (v : Fin 6 → A) (k : ℕ) (S : Finset (Fin 6)) (hS : S.card = k) :
    (fermatWedge p (fun r ↦ u * v r) k S hS).val =
      u ^ k • (fermatWedge p v k S hS).val +
        ∑ x ∈ S,
          if hx : x ∈ S then
            ((-1 : ℤ) ^ ((S.erase x).filter (· < x)).card) •
              ((u ^ (k - 1) * v x) •
                (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                  (fermatWedge p v (k - 1) (S.erase x)
                    (by rw [Finset.card_erase_of_mem hx, hS])).val))
          else 0 := by
  induction k generalizing S with
  | zero =>
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    simp [fermatWedge]
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let x0 := S.min' hne
    have hx0 : x0 ∈ S := Finset.min'_mem S hne
    let T := S.erase x0
    have hTcard : T.card = k := by rw [Finset.card_erase_of_mem hx0, hS]; omega
    have hx0T : x0 ∉ T := Finset.notMem_erase x0 S
    have hTlt : (T.filter (· < x0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy
      exact not_lt.mpr (Finset.min'_le S y (Finset.mem_of_mem_erase hy))
    have hsplit : (fermatWedge p (fun r ↦ u * v r) (k + 1) S hS).val =
        ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (u * v x0)) *
          (fermatWedge p (fun r ↦ u * v r) k T hTcard).val := by
      have h := fermatWedge_replace_coe p (fun r ↦ u * v r) k S hS hx0 _ rfl
      rw [hTlt, pow_zero, one_zsmul] at h
      exact h
    have hsplit_v : (fermatWedge p v (k + 1) S hS).val =
        ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v x0)) *
          (fermatWedge p v k T hTcard).val := by
      have h := fermatWedge_replace_coe p v k S hS hx0 _ rfl
      rw [hTlt, pow_zero, one_zsmul] at h
      exact h
    rw [hsplit, Derivation.leibniz, map_add, map_smul, map_smul, ih T hTcard, add_mul, mul_add,
      mul_add]
    have hsq : ∀ z : DeRhamAlg (ZMod p) A,
        ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
          (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) * z) = 0 := by
      intro z
      rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    have hanticomm : ∀ a b : KaehlerDifferential (ZMod p) A,
        ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b =
          -(ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A a) := by
      intro a b
      have h := ExteriorAlgebra.ι_sq_zero (R := A) (a + b)
      rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
        ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    -- The `du * du` sum vanishes completely
    have hkill : (v x0 • ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u)) *
        (∑ y ∈ T, if hy : y ∈ T then
          ((-1 : ℤ) ^ ((T.erase y).filter (· < y)).card) •
            ((u ^ (k - 1) * v y) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                (fermatWedge p v (k - 1) (T.erase y)
                  (by rw [Finset.card_erase_of_mem hy, hTcard])).val))
        else 0) = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro y hy
      rw [dite_eq_left hy, smul_mul_assoc, mul_smul_comm, mul_smul_comm, hsq,
        smul_zero, smul_zero, smul_zero]
    rw [hkill, add_zero]
    -- Rewrite the RHS sum by splitting off `x0`
    rw [← Finset.add_sum_erase _ _ hx0]
    have hx0_term :
        (if hx : x0 ∈ S then
          ((-1 : ℤ) ^ ((S.erase x0).filter (· < x0)).card) •
            ((u ^ (k + 1 - 1) * v x0) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                (fermatWedge p v (k + 1 - 1) (S.erase x0)
                  (by rw [Finset.card_erase_of_mem hx, hS])).val))
        else 0) =
        (v x0 • ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u)) *
          (u ^ k • (fermatWedge p v k T hTcard).val) := by
      rw [dite_eq_left hx0]
      change ((-1 : ℤ) ^ (T.filter (· < x0)).card) •
          ((u ^ k * v x0) •
            (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
              (fermatWedge p v k T hTcard).val)) = _
      rw [hTlt, pow_zero, one_zsmul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (v x0)]
    have hmain : (u • ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v x0))) *
        (u ^ k • (fermatWedge p v k T hTcard).val) =
        u ^ (k + 1) • (fermatWedge p v (k + 1) S hS).val := by
      rw [hsplit_v, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']
    have hrest : (u • ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v x0))) *
        (∑ y ∈ T, if hy : y ∈ T then
          ((-1 : ℤ) ^ ((T.erase y).filter (· < y)).card) •
            ((u ^ (k - 1) * v y) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                (fermatWedge p v (k - 1) (T.erase y)
                  (by rw [Finset.card_erase_of_mem hy, hTcard])).val))
        else 0) =
        ∑ y ∈ T, if hy : y ∈ S then
          ((-1 : ℤ) ^ ((S.erase y).filter (· < y)).card) •
            ((u ^ (k + 1 - 1) * v y) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                (fermatWedge p v (k + 1 - 1) (S.erase y)
                  (by rw [Finset.card_erase_of_mem hy, hS])).val))
        else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      have hyS : y ∈ S := Finset.mem_of_mem_erase hy
      have hyne : y ≠ x0 := Finset.ne_of_mem_erase hy
      have hx0_lt_y : x0 < y := lt_of_le_of_ne (Finset.min'_le S y hyS) hyne.symm
      rw [dite_eq_left hy, dite_eq_left hyS]
      have hk_pos : 1 ≤ k := by
        have : 0 < T.card := Finset.card_pos.mpr ⟨y, hy⟩
        omega
      have herase : S.erase y = insert x0 (T.erase y) := by
        ext z
        simp only [T, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hzy, hzS⟩
          by_cases hzx0 : z = x0
          · exact Or.inl hzx0
          · exact Or.inr ⟨hzy, hzx0, hzS⟩
        · rintro (rfl | ⟨hzy, _, hzS⟩)
          · exact ⟨hyne.symm, hx0⟩
          · exact ⟨hzy, hzS⟩
      have hx0_nmem : x0 ∉ T.erase y := fun h ↦ hx0T (Finset.mem_of_mem_erase h)
      have hcard_er : (T.erase y).card = k - 1 := by rw [Finset.card_erase_of_mem hy, hTcard]
      have hfilt_x0 : ((T.erase y).filter (· < x0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz
        exact not_lt.mpr (Finset.min'_le S z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
      have hw_ins : ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v x0)) *
          (fermatWedge p v (k - 1) (T.erase y) hcard_er).val =
          (fermatWedge p v k (S.erase y) (by rw [Finset.card_erase_of_mem hyS, hS]; omega)).val := by
        cases k with
        | zero => omega
        | succ k' =>
          have h := fermatWedge_insert_coe p v k' (T.erase y) hcard_er hx0_nmem
            (by rw [← herase, Finset.card_erase_of_mem hyS, hS]; omega)
          rw [hfilt_x0, pow_zero, one_zsmul] at h
          refine h.trans ?_
          congr 1
          simp only [herase]
      have hfilt_y : ((S.erase y).filter (· < y)).card = ((T.erase y).filter (· < y)).card + 1 := by
        rw [herase, Finset.filter_insert, ite_eq_left hx0_lt_y, Finset.card_insert_of_notMem]
        intro h
        exact hx0_nmem (Finset.mem_of_mem_filter _ h)
      have hu_pow : u * (u ^ (k - 1) * v y) = u ^ k * v y := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk_pos]
      rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, ← mul_assoc, hanticomm, neg_mul,
        mul_assoc, hw_ins, smul_neg, smul_neg, smul_neg, smul_comm u ((-1 : ℤ) ^ _), smul_smul,
        hu_pow, hfilt_y, pow_succ, mul_neg_one, neg_smul]
      rfl
    rw [hmain, hrest, ← hx0_term]
    abel

/-- Canonical homogeneous 3-form `Ω_{i, j}` on any Fermat algebra `(A, v)`. -/
def fermatOmega3 (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (i j : Fin 6) : deRhamModule (ZMod p) A 3 :=
  ∑ r : Fin 6, if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
    (fermatEpsInt i j r • v r) •
      fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r) (fermatTripleComplement_card h)
  else 0

/-- Canonical homogeneous 4-form `Ω_i` on any Fermat algebra `(A, v)`. -/
def fermatOmega4 (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (i : Fin 6) : deRhamModule (ZMod p) A 4 :=
  ∑ r : Fin 6, if h : i ≠ r then
    (fermatOrientInt i r • v r) •
      fermatWedge p v 4 (fermatCoordinateSet i r) (fermatCoordinateSet_card h)
  else 0

theorem fermatOmega3_natural (p : ℕ) {A B : Type} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (f : A →ₐ[ZMod p] B)
    (v : Fin 6 → A) (i j : Fin 6) :
    deRhamMap f 3 (fermatOmega3 p v i j) = fermatOmega3 p (f ∘ v) i j := by
  unfold fermatOmega3
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs with h
  · rw [deRhamMap_smul, map_zsmul, fermatWedge_natural]
    rfl
  · exact map_zero _

theorem fermatOmega4_natural (p : ℕ) {A B : Type} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (f : A →ₐ[ZMod p] B)
    (v : Fin 6 → A) (i : Fin 6) :
    deRhamMap f 4 (fermatOmega4 p v i) = fermatOmega4 p (f ∘ v) i := by
  unfold fermatOmega4
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs with h
  · rw [deRhamMap_smul, map_zsmul, fermatWedge_natural]
    rfl
  · exact map_zero _

theorem fermatOmega3_self (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (i : Fin 6) : fermatOmega3 p v i i = 0 := by
  unfold fermatOmega3
  apply Finset.sum_eq_zero
  intro r _
  simp

theorem fermatOmega3_swap (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (i j : Fin 6) :
    fermatOmega3 p v j i = -fermatOmega3 p v i j := by
  unfold fermatOmega3
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : i ≠ j ∧ i ≠ r ∧ j ≠ r
  · have h' : j ≠ i ∧ j ≠ r ∧ i ≠ r := ⟨h.1.symm, h.2.2, h.2.1⟩
    rw [dite_eq_left h', dite_eq_left h, fermatEpsInt_swap_12, neg_zsmul]
    refine (neg_smul (fermatEpsInt i j r • v r)
      (fermatWedge p v 3 (((Finset.univ.erase j).erase i).erase r)
        (fermatTripleComplement_card h'))).trans ?_
    congr 2
    have hset : ((Finset.univ.erase j).erase i).erase r = ((Finset.univ.erase i).erase j).erase r := by
      ext s; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    congr 1
  · have h' : ¬ (j ≠ i ∧ j ≠ r ∧ i ≠ r) := fun ⟨h1, h2, h3⟩ ↦ h ⟨h1.symm, h3, h2⟩
    rw [dite_eq_right h', dite_eq_right h, neg_zero]

/-- Double sum of an antisymmetric function with zero diagonal vanishes in any additive group. -/
theorem sum_antisymm_eq_zero {M : Type*} [AddCommGroup M] (F : Fin 6 → Fin 6 → M)
    (hanti : ∀ r s : Fin 6, F r s + F s r = 0) (hdiag : ∀ r : Fin 6, F r r = 0) :
    ∑ r : Fin 6, ∑ s : Fin 6, F r s = 0 := by
  have hsplit (r : Fin 6) : ∑ s : Fin 6, F r s =
      (∑ s ∈ Finset.univ.filter (r < ·), F r s) +
        (∑ s ∈ Finset.univ.filter (· < r), F r s) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 6)) (r < ·) (F r)).symm
    rw [h1]
    congr 1
    rw [← Finset.sum_subset (show Finset.univ.filter (· < r) ⊆ Finset.univ.filter (fun s ↦ ¬ r < s)
      from fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact not_lt.mpr (le_of_lt hs))]
    intro s hs hns
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs hns
    have : s = r := le_antisymm hs hns
    subst this
    exact hdiag s
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : ∑ r : Fin 6, ∑ s ∈ Finset.univ.filter (· < r), F r s =
      ∑ r : Fin 6, ∑ s ∈ Finset.univ.filter (r < ·), F s r := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro r _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro s _
  exact hanti r s

theorem fermatOmega3_scale (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (u : A) (v : Fin 6 → A) (i j : Fin 6) :
    fermatOmega3 p (fun r ↦ u * v r) i j = u ^ 4 • fermatOmega3 p v i j := by
  apply Subtype.ext
  change (∑ r : Fin 6, (if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
      (fermatEpsInt i j r • (u * v r)) •
        fermatWedge p (fun s ↦ u * v s) 3 (((Finset.univ.erase i).erase j).erase r)
          (fermatTripleComplement_card h)
    else 0)).val = u ^ 4 • (fermatOmega3 p v i j).val
  rw [Submodule.coe_sum]
  have hterm : ∀ r : Fin 6,
      (if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
        (fermatEpsInt i j r • (u * v r)) •
          fermatWedge p (fun s ↦ u * v s) 3 (((Finset.univ.erase i).erase j).erase r)
            (fermatTripleComplement_card h)
      else 0).val =
      (if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
        u ^ 4 • ((fermatEpsInt i j r • v r) •
          (fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r)
            (fermatTripleComplement_card h)).val)
      else 0) +
      (if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
        ∑ s ∈ ((Finset.univ.erase i).erase j).erase r,
          if hs : s ∈ ((Finset.univ.erase i).erase j).erase r then
            (fermatEpsInt i j r *
              (-1 : ℤ) ^ ((((Finset.univ.erase i).erase j).erase r).filter (· < s)).card) •
              ((u ^ 3 * (v r * v s)) •
                (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                  (fermatWedge p v 2 ((((Finset.univ.erase i).erase j).erase r).erase s)
                    (by rw [Finset.card_erase_of_mem hs, fermatTripleComplement_card h])).val))
          else 0
      else 0) := by
    intro r
    split_ifs with h
    · change (fermatEpsInt i j r • (u * v r)) •
          (fermatWedge p (fun s ↦ u * v s) 3 (((Finset.univ.erase i).erase j).erase r)
            (fermatTripleComplement_card h)).val = _
      rw [fermatWedge_scale_coe, smul_add, Finset.smul_sum]
      congr 1
      · rw [smul_smul, smul_smul]
        congr 1
        simp only [zsmul_eq_mul]
        ring
      · apply Finset.sum_congr rfl
        intro s hs
        rw [dite_eq_left hs, dite_eq_left hs]
        have hflt : (((((Finset.univ.erase i).erase j).erase r).erase s).filter (· < s)).card =
            ((((Finset.univ.erase i).erase j).erase r).filter (· < s)).card := by
          congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, ht⟩, hlt⟩ ↦ ⟨ht, hlt⟩, fun ⟨ht, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, ht⟩, hlt⟩⟩
        rw [hflt, ← Int.cast_smul_eq_zsmul A, ← Int.cast_smul_eq_zsmul A,
          ← Int.cast_smul_eq_zsmul A, smul_smul, smul_smul, smul_smul]
        congr 1
        push_cast
        ring
    · simp
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdu_zero : ∑ r : Fin 6, (if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
      ∑ s ∈ ((Finset.univ.erase i).erase j).erase r,
        if hs : s ∈ ((Finset.univ.erase i).erase j).erase r then
          (fermatEpsInt i j r *
            (-1 : ℤ) ^ ((((Finset.univ.erase i).erase j).erase r).filter (· < s)).card) •
            ((u ^ 3 * (v r * v s)) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                (fermatWedge p v 2 ((((Finset.univ.erase i).erase j).erase r).erase s)
                  (by rw [Finset.card_erase_of_mem hs, fermatTripleComplement_card h])).val))
        else 0
      else 0) = 0 := by
    let F : Fin 6 → Fin 6 → DeRhamAlg (ZMod p) A := fun r s ↦
      if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
        if hs : s ∈ ((Finset.univ.erase i).erase j).erase r then
          (fermatEpsInt i j r *
            (-1 : ℤ) ^ ((((Finset.univ.erase i).erase j).erase r).filter (· < s)).card) •
            ((u ^ 3 * (v r * v s)) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                (fermatWedge p v 2 ((((Finset.univ.erase i).erase j).erase r).erase s)
                  (by rw [Finset.card_erase_of_mem hs, fermatTripleComplement_card h])).val))
        else 0
      else 0
    have hrew : ∀ r : Fin 6, (if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
        ∑ s ∈ ((Finset.univ.erase i).erase j).erase r,
          if hs : s ∈ ((Finset.univ.erase i).erase j).erase r then
            (fermatEpsInt i j r *
              (-1 : ℤ) ^ ((((Finset.univ.erase i).erase j).erase r).filter (· < s)).card) •
              ((u ^ 3 * (v r * v s)) •
                (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                  (fermatWedge p v 2 ((((Finset.univ.erase i).erase j).erase r).erase s)
                    (by rw [Finset.card_erase_of_mem hs, fermatTripleComplement_card h])).val))
          else 0
        else 0) = ∑ s : Fin 6, F r s := by
      intro r
      split_ifs with h
      · rw [← Finset.sum_subset (Finset.subset_univ _)]
        · apply Finset.sum_congr rfl
          intro s hs
          simp only [F, dite_eq_left h, dite_eq_left hs]
        · intro s _ hs
          simp only [F, dite_eq_left h, dite_eq_right hs]
      · symm
        apply Finset.sum_eq_zero
        intro s _
        simp only [F, dite_eq_right h]
    simp_rw [hrew]
    apply sum_antisymm_eq_zero F
    · intro r s
      by_cases hr : i ≠ j ∧ i ≠ r ∧ j ≠ r
      · by_cases hs : s ∈ ((Finset.univ.erase i).erase j).erase r
        · have hs' : i ≠ j ∧ i ≠ s ∧ j ≠ s := by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs
            exact ⟨hr.1, hs.2.2.symm, hs.2.1.symm⟩
          have hr' : r ∈ ((Finset.univ.erase i).erase j).erase s := by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs ⊢
            exact ⟨hs.1.symm, hr.2.2.symm, hr.2.1.symm⟩
          simp only [F, dite_eq_left hr, dite_eq_left hs, dite_eq_left hs', dite_eq_left hr']
          have hset : ((((Finset.univ.erase i).erase j).erase r).erase s) =
              ((((Finset.univ.erase i).erase j).erase s).erase r) := by
            ext t; simp only [Finset.mem_erase]; tauto
          have hmul : v s * v r = v r * v s := mul_comm _ _
          have hw : (fermatWedge p v 2 ((((Finset.univ.erase i).erase j).erase s).erase r)
              (by rw [Finset.card_erase_of_mem hr', fermatTripleComplement_card hs'])).val =
              (fermatWedge p v 2 ((((Finset.univ.erase i).erase j).erase r).erase s)
                (by rw [Finset.card_erase_of_mem hs, fermatTripleComplement_card hr])).val := by
            congr 1; simp only [hset]
          rw [hmul, hw, ← add_smul, fermatEpsInt_scale_pair i j r s hr hs, zero_smul]
        · have hne : ¬ (i ≠ j ∧ i ≠ s ∧ j ≠ s ∧ r ∈ ((Finset.univ.erase i).erase j).erase s) := by
            rintro ⟨_, h2, h3, hr'⟩
            apply hs
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr' ⊢
            exact ⟨hr'.1.symm, h3.symm, h2.symm⟩
          simp only [F, dite_eq_left hr, dite_eq_right hs, zero_add]
          split_ifs with hs' hr'
          · exact (hne ⟨hs'.1, hs'.2.1, hs'.2.2, hr'⟩).elim
          · rfl
          · rfl
      · simp only [F, dite_eq_right hr, zero_add]
        split_ifs with hs' hr'
        · exfalso; apply hr
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr'
          exact ⟨hs'.1, hr'.2.2.symm, hr'.2.1.symm⟩
        · rfl
        · rfl
    · intro r
      simp only [F]
      split_ifs with hr hrr
      · exfalso; exact (Finset.notMem_erase r _) hrr
      · rfl
      · rfl
  rw [hdu_zero, add_zero]
  change (∑ r : Fin 6, if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
      u ^ 4 • ((fermatEpsInt i j r • v r) •
        (fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r)
          (fermatTripleComplement_card h)).val)
    else 0) = u ^ 4 • (∑ r : Fin 6, if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
      (fermatEpsInt i j r • v r) •
        fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r)
          (fermatTripleComplement_card h)
    else 0).val
  rw [Submodule.coe_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp

theorem fermatOmega4_scale (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (u : A) (v : Fin 6 → A) (i : Fin 6) :
    fermatOmega4 p (fun r ↦ u * v r) i = u ^ 5 • fermatOmega4 p v i := by
  apply Subtype.ext
  change (∑ r : Fin 6, (if h : i ≠ r then
      (fermatOrientInt i r • (u * v r)) •
        fermatWedge p (fun s ↦ u * v s) 4 (fermatCoordinateSet i r) (fermatCoordinateSet_card h)
    else 0)).val = u ^ 5 • (fermatOmega4 p v i).val
  rw [Submodule.coe_sum]
  have hterm : ∀ r : Fin 6,
      (if h : i ≠ r then
        (fermatOrientInt i r • (u * v r)) •
          fermatWedge p (fun s ↦ u * v s) 4 (fermatCoordinateSet i r) (fermatCoordinateSet_card h)
      else 0).val =
      (if h : i ≠ r then
        u ^ 5 • ((fermatOrientInt i r • v r) •
          (fermatWedge p v 4 (fermatCoordinateSet i r) (fermatCoordinateSet_card h)).val)
      else 0) +
      (if h : i ≠ r then
        ∑ s ∈ fermatCoordinateSet i r,
          if hs : s ∈ fermatCoordinateSet i r then
            (fermatOrientInt i r * (-1 : ℤ) ^ ((fermatCoordinateSet i r).filter (· < s)).card) •
              ((u ^ 4 * (v r * v s)) •
                (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                  (fermatWedge p v 3 ((fermatCoordinateSet i r).erase s)
                    (by rw [Finset.card_erase_of_mem hs, fermatCoordinateSet_card h])).val))
          else 0
      else 0) := by
    intro r
    split_ifs with h
    · change (fermatOrientInt i r • (u * v r)) •
          (fermatWedge p (fun s ↦ u * v s) 4 (fermatCoordinateSet i r) (fermatCoordinateSet_card h)).val = _
      rw [fermatWedge_scale_coe, smul_add, Finset.smul_sum]
      congr 1
      · rw [smul_smul, smul_smul]
        congr 1
        simp only [zsmul_eq_mul]
        ring
      · apply Finset.sum_congr rfl
        intro s hs
        rw [dite_eq_left hs, dite_eq_left hs]
        have hflt : (((fermatCoordinateSet i r).erase s).filter (· < s)).card =
            ((fermatCoordinateSet i r).filter (· < s)).card := by
          congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, ht⟩, hlt⟩ ↦ ⟨ht, hlt⟩, fun ⟨ht, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, ht⟩, hlt⟩⟩
        rw [hflt, ← Int.cast_smul_eq_zsmul A, ← Int.cast_smul_eq_zsmul A,
          ← Int.cast_smul_eq_zsmul A, smul_smul, smul_smul, smul_smul]
        congr 1
        push_cast
        ring
    · simp
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdu_zero : ∑ r : Fin 6, (if h : i ≠ r then
      ∑ s ∈ fermatCoordinateSet i r,
        if hs : s ∈ fermatCoordinateSet i r then
          (fermatOrientInt i r * (-1 : ℤ) ^ ((fermatCoordinateSet i r).filter (· < s)).card) •
            ((u ^ 4 * (v r * v s)) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                (fermatWedge p v 3 ((fermatCoordinateSet i r).erase s)
                  (by rw [Finset.card_erase_of_mem hs, fermatCoordinateSet_card h])).val))
        else 0
      else 0) = 0 := by
    let F : Fin 6 → Fin 6 → DeRhamAlg (ZMod p) A := fun r s ↦
      if h : i ≠ r then
        if hs : s ∈ fermatCoordinateSet i r then
          (fermatOrientInt i r * (-1 : ℤ) ^ ((fermatCoordinateSet i r).filter (· < s)).card) •
            ((u ^ 4 * (v r * v s)) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                (fermatWedge p v 3 ((fermatCoordinateSet i r).erase s)
                  (by rw [Finset.card_erase_of_mem hs, fermatCoordinateSet_card h])).val))
        else 0
      else 0
    have hrew : ∀ r : Fin 6, (if h : i ≠ r then
        ∑ s ∈ fermatCoordinateSet i r,
          if hs : s ∈ fermatCoordinateSet i r then
            (fermatOrientInt i r * (-1 : ℤ) ^ ((fermatCoordinateSet i r).filter (· < s)).card) •
              ((u ^ 4 * (v r * v s)) •
                (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A u) *
                  (fermatWedge p v 3 ((fermatCoordinateSet i r).erase s)
                    (by rw [Finset.card_erase_of_mem hs, fermatCoordinateSet_card h])).val))
          else 0
        else 0) = ∑ s : Fin 6, F r s := by
      intro r
      split_ifs with h
      · rw [← Finset.sum_subset (Finset.subset_univ _)]
        · apply Finset.sum_congr rfl
          intro s hs
          simp only [F, dite_eq_left h, dite_eq_left hs]
        · intro s _ hs
          simp only [F, dite_eq_left h, dite_eq_right hs]
      · symm
        apply Finset.sum_eq_zero
        intro s _
        simp only [F, dite_eq_right h]
    simp_rw [hrew]
    apply sum_antisymm_eq_zero F
    · intro r s
      by_cases hr : i ≠ r
      · by_cases hs : s ∈ fermatCoordinateSet i r
        · have hs' : i ≠ s := by
            simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hs
            exact hs.1.symm
          have hr' : r ∈ fermatCoordinateSet i s := by
            simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hs ⊢
            exact ⟨hr.symm, hs.2.symm⟩
          simp only [F, dite_eq_left hr, dite_eq_left hs, dite_eq_left hs', dite_eq_left hr']
          have hset : (fermatCoordinateSet i r).erase s = (fermatCoordinateSet i s).erase r := by
            ext t; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
          have hmul : v s * v r = v r * v s := mul_comm _ _
          have hw : (fermatWedge p v 3 ((fermatCoordinateSet i s).erase r)
              (by rw [Finset.card_erase_of_mem hr', fermatCoordinateSet_card hs'])).val =
              (fermatWedge p v 3 ((fermatCoordinateSet i r).erase s)
                (by rw [Finset.card_erase_of_mem hs, fermatCoordinateSet_card hr])).val := by
            congr 1; simp only [hset]
          rw [hmul, hw, ← add_smul, fermatOrientInt_scale_pair i r s hr hs, zero_smul]
        · simp only [F, dite_eq_left hr, dite_eq_right hs, zero_add]
          split_ifs with hs' hr'
          · exfalso; apply hs
            simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hr' ⊢
            exact ⟨hs'.symm, hr'.2.symm⟩
          · rfl
          · rfl
      · simp only [F, dite_eq_right hr, zero_add]
        split_ifs with hs' hr'
        · exfalso; apply hr
          simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hr'
          exact hr'.1.symm
        · rfl
        · rfl
    · intro r
      simp only [F]
      split_ifs with hr hrr
      · exfalso
        simp only [fermatCoordinateSet, Finset.mem_erase] at hrr
        exact hrr.2.1 rfl
      · rfl
      · rfl
  rw [hdu_zero, add_zero]
  change (∑ r : Fin 6, if h : i ≠ r then
      u ^ 5 • ((fermatOrientInt i r • v r) •
        (fermatWedge p v 4 (fermatCoordinateSet i r) (fermatCoordinateSet_card h)).val)
    else 0) = u ^ 5 • (∑ r : Fin 6, if h : i ≠ r then
      (fermatOrientInt i r • v r) •
        fermatWedge p v 4 (fermatCoordinateSet i r) (fermatCoordinateSet_card h)
    else 0).val
  rw [Submodule.coe_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp

/-- Specialization of `fermatOmega4` when `v a = 1` and `i ≠ a`. -/
theorem fermatOmega4_eq_of_one (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) {i a : Fin 6} (hia : i ≠ a) (hva : v a = 1) :
    fermatOmega4 p v i =
      fermatOrientInt i a • fermatWedge p v 4 (fermatCoordinateSet i a) (fermatCoordinateSet_card hia) := by
  unfold fermatOmega4
  rw [Finset.sum_eq_single a]
  · rw [dite_eq_left hia, hva, zsmul_eq_mul, mul_one]
    exact Int.cast_smul_eq_zsmul A (fermatOrientInt i a)
      (fermatWedge p v 4 (fermatCoordinateSet i a) (fermatCoordinateSet_card hia))
  · intro r _ hra
    split_ifs with hr
    · have ha_mem : a ∈ fermatCoordinateSet i r := by
        simp [fermatCoordinateSet, hia.symm, hra.symm]
      rw [fermatWedge_eq_zero_of_D_eq_zero p v 4 _ _ ha_mem (by rw [hva, Derivation.map_one_eq_zero]),
        smul_zero]
    · rfl
  · intro h; exact (h (Finset.mem_univ a)).elim

/-- Specialization of `fermatOmega3` when `v a = 1` and `i, j, a` are pairwise distinct. -/
theorem fermatOmega3_eq_of_one (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) {i j a : Fin 6} (h : i ≠ j ∧ i ≠ a ∧ j ≠ a) (hva : v a = 1) :
    fermatOmega3 p v i j =
      fermatEpsInt i j a •
        fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase a) (fermatTripleComplement_card h) := by
  unfold fermatOmega3
  rw [Finset.sum_eq_single a]
  · rw [dite_eq_left h, hva, zsmul_eq_mul, mul_one]
    exact Int.cast_smul_eq_zsmul A (fermatEpsInt i j a)
      (fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase a) (fermatTripleComplement_card h))
  · intro r _ hra
    split_ifs with hr
    · have ha_mem : a ∈ ((Finset.univ.erase i).erase j).erase r := by
        simp [h.2.1.symm, h.2.2.symm, hra.symm]
      rw [fermatWedge_eq_zero_of_D_eq_zero p v 3 _ _ ha_mem (by rw [hva, Derivation.map_one_eq_zero]),
        smul_zero]
    · rfl
  · intro hm; exact (hm (Finset.mem_univ a)).elim

/-- On a Fermat algebra (`∑ v_r^6 = 0` with `6` invertible), `∑ v_r^5 • D (v r) = 0`. -/
theorem fermat_kaehler_relation {p q : ℕ} (hq : p = 6 * q + 1)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (hsum : ∑ r : Fin 6, v r ^ 6 = 0) :
    ∑ r : Fin 6, v r ^ 5 • KaehlerDifferential.D (ZMod p) A (v r) = 0 := by
  have hD := congrArg (KaehlerDifferential.D (ZMod p) A) hsum
  rw [map_sum, map_zero] at hD
  have h6 : (6 : ZMod p) • ∑ r : Fin 6, v r ^ 5 • KaehlerDifferential.D (ZMod p) A (v r) = 0 := by
    rw [Finset.smul_sum]
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hD
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), Nat.cast_ofNat, smul_comm]
  have hinv := congrArg (fun x ↦ (-(q : ZMod p)) • x) h6
  rw [smul_zero, smul_smul, mul_comm, six_mul_neg_quotient hq, one_smul] at hinv
  exact hinv

/-- On a Fermat algebra, `v_j^5 • Ω4_i = v_i^5 • Ω4_j` (the Poincaré residue gluing law). -/
theorem fermatOmega4_fermat_glue {p q : ℕ} (hq : p = 6 * q + 1)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (hsum : ∑ r : Fin 6, v r ^ 6 = 0) (i j : Fin 6) :
    v j ^ 5 • fermatOmega4 p v i = v i ^ 5 • fermatOmega4 p v j := by
  by_cases hij : i = j
  · subst hij; rfl
  apply Subtype.ext
  have hrel := fermat_kaehler_relation hq v hsum
  -- Expand both sides; the `r = j` term on LHS and `r = i` term on RHS combine with the rest
  have hexpand : ∀ (u w : Fin 6) (huw : u ≠ w),
      (v w ^ 5 • fermatOmega4 p v u).val =
        (fermatOrientInt u w • (v w ^ 6)) •
          (fermatWedge p v 4 (fermatCoordinateSet u w) (fermatCoordinateSet_card huw)).val +
        ∑ r ∈ fermatCoordinateSet u w,
          if hr : r ∈ fermatCoordinateSet u w then
            (fermatOrientInt u r * (-1 : ℤ) ^ ((fermatCoordinateSet u r).filter (· < w)).card) •
              (v r • (ExteriorAlgebra.ι A (v w ^ 5 • KaehlerDifferential.D (ZMod p) A (v w)) *
                (fermatWedge p v 3 ((fermatCoordinateSet u r).erase w)
                  (by
                    have hw : w ∈ fermatCoordinateSet u r := by
                      simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hr ⊢
                      exact ⟨huw.symm, hr.2.symm⟩
                    rw [Finset.card_erase_of_mem hw,
                      fermatCoordinateSet_card (show u ≠ r by
                        simp only [fermatCoordinateSet, Finset.mem_erase] at hr; exact hr.1.symm)])).val))
          else 0 := by
    intro u w huw
    change v w ^ 5 • (∑ r : Fin 6, if h : u ≠ r then
        (fermatOrientInt u r • v r) •
          fermatWedge p v 4 (fermatCoordinateSet u r) (fermatCoordinateSet_card h)
      else 0).val = _
    rw [Submodule.coe_sum, Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      dite_eq_right (not_not.mpr rfl), Submodule.coe_zero, smul_zero, zero_add,
      ← Finset.add_sum_erase _ _ (show w ∈ Finset.univ.erase u by simp [huw.symm]),
      dite_eq_left huw]
    have hset_eq : (Finset.univ.erase u).erase w = fermatCoordinateSet u w := by
      ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    rw [hset_eq]
    congr 1
    · change v w ^ 5 • ((fermatOrientInt u w • v w) • _) = _
      rw [smul_smul, zsmul_eq_mul, zsmul_eq_mul]
      congr 1
      ring
    · apply Finset.sum_congr rfl
      intro r hr
      have hur : u ≠ r := by
        simp only [fermatCoordinateSet, Finset.mem_erase] at hr; exact hr.1.symm
      have hw : w ∈ fermatCoordinateSet u r := by
        simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hr ⊢
        exact ⟨huw.symm, hr.2.symm⟩
      rw [dite_eq_left hur, dite_eq_left hr]
      change v w ^ 5 • ((fermatOrientInt u r • v r) •
        (fermatWedge p v 4 (fermatCoordinateSet u r) (fermatCoordinateSet_card hur)).val) = _
      rw [fermatWedge_replace_coe p v 3 (fermatCoordinateSet u r) (fermatCoordinateSet_card hur) hw _ rfl,
        map_smul, smul_mul_assoc]
      have hflt : (((fermatCoordinateSet u r).erase w).filter (· < w)).card =
          ((fermatCoordinateSet u r).filter (· < w)).card := by
        congr 1
        ext s
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hs⟩, hlt⟩ ↦ ⟨hs, hlt⟩, fun ⟨hs, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hs⟩, hlt⟩⟩
      rw [hflt, ← Int.cast_smul_eq_zsmul A, ← Int.cast_smul_eq_zsmul A,
        ← Int.cast_smul_eq_zsmul A, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
  have hij' : j ≠ i := Ne.symm hij
  rw [hexpand i j hij, hexpand j i hij']
  -- Move RHS to LHS and combine terms!
  apply sub_eq_zero.mp
  have hS_eq : fermatCoordinateSet j i = fermatCoordinateSet i j := by
    ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hcard_ir : ∀ (u w : Fin 6) (huw : u ≠ w) {r : Fin 6} (hr : r ∈ fermatCoordinateSet u w),
      ((fermatCoordinateSet u r).erase w).card = 3 := by
    intro u w huw r hr
    have hset : (fermatCoordinateSet u r).erase w = (fermatCoordinateSet u w).erase r := by
      ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    rw [hset, Finset.card_erase_of_mem hr, fermatCoordinateSet_card huw]
  have hcomb :
      ((fermatOrientInt i j • v j ^ 6) •
          (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val +
        ∑ r ∈ fermatCoordinateSet i j,
          if hr : r ∈ fermatCoordinateSet i j then
            (fermatOrientInt i r * (-1 : ℤ) ^ ((fermatCoordinateSet i r).filter (· < j)).card) •
              (v r • (ExteriorAlgebra.ι A (v j ^ 5 • KaehlerDifferential.D (ZMod p) A (v j)) *
                (fermatWedge p v 3 ((fermatCoordinateSet i r).erase j) (hcard_ir i j hij hr)).val))
          else 0) -
      ((fermatOrientInt j i • v i ^ 6) •
          (fermatWedge p v 4 (fermatCoordinateSet j i) (fermatCoordinateSet_card hij')).val +
        ∑ r ∈ fermatCoordinateSet j i,
          if hr : r ∈ fermatCoordinateSet j i then
            (fermatOrientInt j r * (-1 : ℤ) ^ ((fermatCoordinateSet j r).filter (· < i)).card) •
              (v r • (ExteriorAlgebra.ι A (v i ^ 5 • KaehlerDifferential.D (ZMod p) A (v i)) *
                (fermatWedge p v 3 ((fermatCoordinateSet j r).erase i) (hcard_ir j i hij' hr)).val))
          else 0) =
      (fermatOrientInt i j • (∑ s : Fin 6, v s ^ 6)) •
        (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
    have hsum6 : ∑ s : Fin 6, v s ^ 6 =
        v i ^ 6 + v j ^ 6 + ∑ r ∈ fermatCoordinateSet i j, v r ^ 6 := by
      have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin 6)) (fun s ↦ v s ^ 6) (Finset.mem_univ j)
      have h2 := Finset.sum_erase_add (Finset.univ.erase j) (fun s ↦ v s ^ 6)
        (show i ∈ Finset.univ.erase j by simp [hij])
      change (∑ r ∈ fermatCoordinateSet i j, v r ^ 6) + v i ^ 6 = _ at h2
      linear_combination -h1 - h2
    rw [hsum6, smul_add, smul_add, Finset.smul_sum, add_smul, add_smul, Finset.sum_smul]
    -- Rewrite the difference of the two `r ∈ fermatCoordinateSet i j` sums
    have hdiff_r :
        (∑ r ∈ fermatCoordinateSet i j,
          if hr : r ∈ fermatCoordinateSet i j then
            (fermatOrientInt i r * (-1 : ℤ) ^ ((fermatCoordinateSet i r).filter (· < j)).card) •
              (v r • (ExteriorAlgebra.ι A (v j ^ 5 • KaehlerDifferential.D (ZMod p) A (v j)) *
                (fermatWedge p v 3 ((fermatCoordinateSet i r).erase j) (hcard_ir i j hij hr)).val))
          else 0) -
        (∑ r ∈ fermatCoordinateSet j i,
          if hr : r ∈ fermatCoordinateSet j i then
            (fermatOrientInt j r * (-1 : ℤ) ^ ((fermatCoordinateSet j r).filter (· < i)).card) •
              (v r • (ExteriorAlgebra.ι A (v i ^ 5 • KaehlerDifferential.D (ZMod p) A (v i)) *
                (fermatWedge p v 3 ((fermatCoordinateSet j r).erase i) (hcard_ir j i hij' hr)).val))
          else 0) =
        ∑ r ∈ fermatCoordinateSet i j, (fermatOrientInt i j • v r ^ 6) •
          (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
      simp_rw [hS_eq]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hir : i ≠ r := by simp only [fermatCoordinateSet, Finset.mem_erase] at hr; exact hr.1.symm
      have hjr : j ≠ r := by simp only [fermatCoordinateSet, Finset.mem_erase] at hr; exact hr.2.1.symm
      have htriple : i ≠ j ∧ i ≠ r ∧ j ≠ r := ⟨hij, hir, hjr⟩
      rw [dite_eq_left hr, dite_eq_left (hS_eq ▸ hr)]
      have hset3 : (fermatCoordinateSet j r).erase i = (fermatCoordinateSet i r).erase j := by
        ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      have hset3_alt : (fermatCoordinateSet i r).erase j = (fermatCoordinateSet i j).erase r := by
        ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      have hcard3 : ((fermatCoordinateSet i r).erase j).card = 3 := hcard_ir i j hij hr
      have hw3 : (fermatWedge p v 3 ((fermatCoordinateSet j r).erase i) (hcard_ir j i hij' (hS_eq ▸ hr))).val =
          (fermatWedge p v 3 ((fermatCoordinateSet i r).erase j) hcard3).val := by
        congr 1; simp only [hset3]
      rw [hw3]
      -- Signs: orient(i, r) * (-1)^{pos(j, S_{i,r})} = eps(i, j, r), and
      -- orient(j, r) * (-1)^{pos(i, S_{j,r})} = -eps(i, j, r)!
      have hs1 : fermatOrientInt i r * (-1 : ℤ) ^ ((fermatCoordinateSet i r).filter (· < j)).card =
          fermatEpsInt i j r := by
        have h := fermatEpsInt_insert_second i j r htriple
        have h2 := congrArg (· * (-1 : ℤ) ^ ((fermatCoordinateSet i r).filter (· < j)).card) h
        rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one] at h2
        exact h2.symm
      have hs2 : fermatOrientInt j r * (-1 : ℤ) ^ ((fermatCoordinateSet j r).filter (· < i)).card =
          -fermatEpsInt i j r := by
        have h := fermatEpsInt_insert_first i j r htriple
        have h2 := congrArg (· * (-1 : ℤ) ^ ((fermatCoordinateSet j r).filter (· < i)).card) h
        rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one] at h2
        linear_combination h2
      rw [hs1, hs2, neg_smul, sub_neg_eq_add, ← smul_add, ← smul_add, ← add_mul, ← map_add]
      -- Now use `v_i^5 dv_i + v_j^5 dv_j = -∑_{s ∈ S_{i,j}} v_s^5 dv_s`!
      have hrel2 : v j ^ 5 • KaehlerDifferential.D (ZMod p) A (v j) +
          v i ^ 5 • KaehlerDifferential.D (ZMod p) A (v i) =
          -(∑ s ∈ fermatCoordinateSet i j, v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s)) := by
        have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
          (fun s ↦ v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s)) (Finset.mem_univ j)
        have h2 := Finset.sum_erase_add (Finset.univ.erase j)
          (fun s ↦ v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s))
          (show i ∈ Finset.univ.erase j by simp [hij])
        rw [hrel] at h1
        change (∑ s ∈ fermatCoordinateSet i j, v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s)) +
          v i ^ 5 • KaehlerDifferential.D (ZMod p) A (v i) = _ at h2
        rw [← h2, add_assoc] at h1
        have h3 := eq_neg_of_add_eq_zero_right h1
        rw [add_comm] at h3
        exact h3
      rw [hrel2, map_neg, map_sum, neg_mul, Finset.sum_mul]
      -- Only `s = r` survives in `∑ s ∈ fermatCoordinateSet i j`!
      rw [Finset.sum_eq_single r]
      · rw [map_smul, smul_mul_assoc]
        have hw3' : (fermatWedge p v 3 ((fermatCoordinateSet i r).erase j) hcard3).val =
            (fermatWedge p v 3 ((fermatCoordinateSet i j).erase r)
              (by rw [Finset.card_erase_of_mem hr, fermatCoordinateSet_card hij])).val := by
          congr 1; simp only [hset3_alt]
        rw [hw3']
        have hins := fermatWedge_insert_coe p v 3 ((fermatCoordinateSet i j).erase r)
          (by rw [Finset.card_erase_of_mem hr, fermatCoordinateSet_card hij])
          (Finset.notMem_erase r _)
          (by rw [Finset.insert_erase hr, fermatCoordinateSet_card hij])
        have hcast : (fermatWedge p v 4 (insert r ((fermatCoordinateSet i j).erase r))
            (by rw [Finset.insert_erase hr, fermatCoordinateSet_card hij])).val =
            (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
          congr 1; simp only [Finset.insert_erase hr]
        rw [hcast] at hins
        have hflt : (((fermatCoordinateSet i j).erase r).filter (· < r)).card =
            ((fermatCoordinateSet i j).filter (· < r)).card := by
          congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hs⟩, hlt⟩ ↦ ⟨hs, hlt⟩, fun ⟨hs, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hs⟩, hlt⟩⟩
        rw [hins, hflt, smul_neg, smul_neg, ← Int.cast_smul_eq_zsmul A (fermatEpsInt i j r),
          ← Int.cast_smul_eq_zsmul A ((-1 : ℤ) ^ ((fermatCoordinateSet i j).filter (· < r)).card),
          smul_smul, smul_smul, smul_smul, ← neg_smul]
        congr 1
        have hsign_r := fermatEpsInt_insert_sign i j r htriple
        rw [fermatOrientInt_swap] at hsign_r
        have hsign_cast := congrArg (fun z : ℤ ↦ (z : A)) hsign_r
        push_cast at hsign_cast ⊢
        rw [zsmul_eq_mul]
        calc
          -((fermatEpsInt i j r : A) * v r * v r ^ 5 *
              (-1 : A) ^ ((fermatCoordinateSet i j).filter (· < r)).card) =
            -((fermatEpsInt i j r : A) *
              (-1 : A) ^ ((fermatCoordinateSet i j).filter (· < r)).card) * v r ^ 6 := by ring
          _ = (fermatOrientInt i j : A) * v r ^ 6 := by rw [hsign_cast, neg_neg]
      · intro s hs hsr
        have hs_mem : s ∈ (fermatCoordinateSet i r).erase j := by
          rw [hset3_alt]
          exact Finset.mem_erase.mpr ⟨hsr, hs⟩
        rw [map_smul, smul_mul_assoc, fermatWedge_mul_mem_coe p v 3 _ _ hs_mem, smul_zero]
      · intro h; exact (h hr).elim
    have hw4_eq : (fermatWedge p v 4 (fermatCoordinateSet j i) (fermatCoordinateSet_card hij')).val =
        (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
      congr 1; simp only [hS_eq]
    rw [hw4_eq, fermatOrientInt_swap i j, neg_zsmul, neg_smul]
    have hrearr : ∀ (a b c d : DeRhamAlg (ZMod p) A),
        (a + b) - (-c + d) = (c + a) + (b - d) := fun a b c d ↦ by abel
    rw [hrearr, hdiff_r]
  rw [hcomb, hsum, smul_zero, zero_smul]

private theorem fermatOmega3_scaled_expansion (p : ℕ)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A] (v : Fin 6 → A) :
    ∀ (u w x : Fin 6) (huw : u ≠ w) (hux : u ≠ x) (hwx : w ≠ x),
      (v x ^ 5 • fermatOmega3 p v u w).val =
      (fermatEpsInt u w x • v x ^ 6) •
        (fermatWedge p v 3 (((Finset.univ.erase u).erase w).erase x)
          (fermatTripleComplement_card ⟨huw, hux, hwx⟩)).val +
      ∑ r ∈ ((Finset.univ.erase u).erase w).erase x,
        if hr : r ∈ ((Finset.univ.erase u).erase w).erase x then
          (fermatEpsInt u w r *
            (-1 : ℤ) ^ ((((Finset.univ.erase u).erase w).erase r).filter (· < x)).card) •
            (v r • (ExteriorAlgebra.ι A (v x ^ 5 • KaehlerDifferential.D (ZMod p) A (v x)) *
              (fermatWedge p v 2 ((((Finset.univ.erase u).erase w).erase r).erase x)
                (by
                  have hur : u ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1.symm
                  have hwr : w ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm
                  have hxr : x ≠ r := (Finset.mem_erase.mp hr).1.symm
                  have hxmem : x ∈ ((Finset.univ.erase u).erase w).erase r :=
                    Finset.mem_erase.mpr ⟨hxr, Finset.mem_erase.mpr
                      ⟨hwx.symm, Finset.mem_erase.mpr ⟨hux.symm, Finset.mem_univ x⟩⟩⟩
                  rw [Finset.card_erase_of_mem hxmem, fermatTripleComplement_card ⟨huw, hur, hwr⟩])).val))
        else 0 := by
  intro u w x huw hux hwx
  change v x ^ 5 • (∑ r : Fin 6, if h : u ≠ w ∧ u ≠ r ∧ w ≠ r then
      (fermatEpsInt u w r • v r) •
        fermatWedge p v 3 (((Finset.univ.erase u).erase w).erase r)
          (fermatTripleComplement_card h)
    else 0).val = _
  rw [Submodule.coe_sum, Finset.smul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    dite_eq_right (fun h ↦ h.2.1 rfl), Submodule.coe_zero, smul_zero, zero_add,
    ← Finset.add_sum_erase _ _ (show w ∈ Finset.univ.erase u by simp [huw.symm]),
    dite_eq_right (fun h ↦ h.2.2 rfl), Submodule.coe_zero, smul_zero, zero_add,
    ← Finset.add_sum_erase _ _ (show x ∈ (Finset.univ.erase u).erase w by simp [hux.symm, hwx.symm]),
    dite_eq_left ⟨huw, hux, hwx⟩]
  congr 1
  · change v x ^ 5 • ((fermatEpsInt u w x • v x) • _) = _
    rw [smul_smul, zsmul_eq_mul, zsmul_eq_mul]
    congr 1; ring
  · apply Finset.sum_congr rfl
    intro r hr
    have hur : u ≠ r := by simp only [Finset.mem_erase] at hr; exact hr.2.2.1.symm
    have hwr : w ≠ r := by simp only [Finset.mem_erase] at hr; exact hr.2.1.symm
    have hxr : x ≠ r := by simp only [Finset.mem_erase] at hr; exact hr.1.symm
    have hxmem : x ∈ ((Finset.univ.erase u).erase w).erase r := by
      simp [hux.symm, hwx.symm, hxr]
    rw [dite_eq_left ⟨huw, hur, hwr⟩, dite_eq_left hr]
    change v x ^ 5 • ((fermatEpsInt u w r • v r) •
      (fermatWedge p v 3 (((Finset.univ.erase u).erase w).erase r)
        (fermatTripleComplement_card ⟨huw, hur, hwr⟩)).val) = _
    rw [fermatWedge_replace_coe p v 2 _ _ hxmem _ rfl, map_smul, smul_mul_assoc]
    have hflt : (((((Finset.univ.erase u).erase w).erase r).erase x).filter (· < x)).card =
        ((((Finset.univ.erase u).erase w).erase r).filter (· < x)).card := by
      congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hs⟩, hlt⟩ ↦ ⟨hs, hlt⟩, fun ⟨hs, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hs⟩, hlt⟩⟩
    rw [hflt, ← Int.cast_smul_eq_zsmul A, ← Int.cast_smul_eq_zsmul A,
      ← Int.cast_smul_eq_zsmul A, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    push_cast; ring

/-- On a Fermat algebra, `Ω3` satisfies the Čech cocycle identity `v_i^5 Ω_{j,k} - v_j^5 Ω_{i,k} + v_k^5 Ω_{i,j} = 0`. -/
theorem fermatOmega3_fermat_cocycle {p q : ℕ} (hq : p = 6 * q + 1)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (hsum : ∑ r : Fin 6, v r ^ 6 = 0) (i j k : Fin 6) :
    v i ^ 5 • fermatOmega3 p v j k - v j ^ 5 • fermatOmega3 p v i k +
      v k ^ 5 • fermatOmega3 p v i j = 0 := by
  by_cases hij : i = j
  · subst hij; rw [fermatOmega3_self, smul_zero, add_zero, sub_self]
  by_cases hik : i = k
  · subst hik; rw [fermatOmega3_self, smul_zero, sub_zero, fermatOmega3_swap, smul_neg, neg_add_cancel]
  by_cases hjk : j = k
  · subst hjk; rw [fermatOmega3_self, smul_zero, zero_sub, neg_add_cancel]
  have hijk : i ≠ j ∧ i ≠ k ∧ j ≠ k := ⟨hij, hik, hjk⟩
  let S := ((Finset.univ.erase i).erase j).erase k
  have hS_card : S.card = 3 := fermatTripleComplement_card hijk
  have hrel := fermat_kaehler_relation hq v hsum
  apply Subtype.ext
  change (v i ^ 5 • fermatOmega3 p v j k).val - (v j ^ 5 • fermatOmega3 p v i k).val +
      (v k ^ 5 • fermatOmega3 p v i j).val = 0
  have hexp := fermatOmega3_scaled_expansion p v
  rw [hexp j k i hjk (Ne.symm hij) (Ne.symm hik),
    hexp i k j hik hij (Ne.symm hjk),
    hexp i j k hij hik hjk]
  have hS1 : ((Finset.univ.erase j).erase k).erase i = S := by
    ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hS2 : ((Finset.univ.erase i).erase k).erase j = S := by
    ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hcard_2 : ∀ (u w x : Fin 6) (huw : u ≠ w) (hux : u ≠ x) (hwx : w ≠ x)
      {r : Fin 6} (hr : r ∈ ((Finset.univ.erase u).erase w).erase x),
      ((((Finset.univ.erase u).erase w).erase r).erase x).card = 2 := by
    intro u w x huw hux hwx r hr
    have hset : (((Finset.univ.erase u).erase w).erase r).erase x =
        (((Finset.univ.erase u).erase w).erase x).erase r := by
      ext s; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    rw [hset, Finset.card_erase_of_mem hr, fermatTripleComplement_card ⟨huw, hux, hwx⟩]
  have hw1 : (fermatWedge p v 3 (((Finset.univ.erase j).erase k).erase i)
      (fermatTripleComplement_card ⟨hjk, Ne.symm hij, Ne.symm hik⟩)).val =
      (fermatWedge p v 3 S hS_card).val := by congr 1; simp only [hS1]
  have hw2 : (fermatWedge p v 3 (((Finset.univ.erase i).erase k).erase j)
      (fermatTripleComplement_card ⟨hik, hij, Ne.symm hjk⟩)).val =
      (fermatWedge p v 3 S hS_card).val := by congr 1; simp only [hS2]
  rw [hw1, hw2]
  have he1 : fermatEpsInt i k j = -fermatEpsInt j k i := by
    rw [fermatEpsInt_swap_23, ← fermatEpsInt_cycle]
  have he2 : fermatEpsInt i j k = fermatEpsInt j k i := by
    rw [← fermatEpsInt_cycle]
  -- Combine the 3 `r ∈ S` sums into `∑ r ∈ S, (fermatEpsInt j k i • v r ^ 6) • wedge S`
  have hsum_r :
      (∑ r ∈ ((Finset.univ.erase j).erase k).erase i,
        if hr : r ∈ ((Finset.univ.erase j).erase k).erase i then
          (fermatEpsInt j k r *
            (-1 : ℤ) ^ ((((Finset.univ.erase j).erase k).erase r).filter (· < i)).card) •
            (v r • (ExteriorAlgebra.ι A (v i ^ 5 • KaehlerDifferential.D (ZMod p) A (v i)) *
              (fermatWedge p v 2 ((((Finset.univ.erase j).erase k).erase r).erase i)
                (hcard_2 j k i hjk (Ne.symm hij) (Ne.symm hik) hr)).val))
        else 0) -
      (∑ r ∈ ((Finset.univ.erase i).erase k).erase j,
        if hr : r ∈ ((Finset.univ.erase i).erase k).erase j then
          (fermatEpsInt i k r *
            (-1 : ℤ) ^ ((((Finset.univ.erase i).erase k).erase r).filter (· < j)).card) •
            (v r • (ExteriorAlgebra.ι A (v j ^ 5 • KaehlerDifferential.D (ZMod p) A (v j)) *
              (fermatWedge p v 2 ((((Finset.univ.erase i).erase k).erase r).erase j)
                (hcard_2 i k j hik hij (Ne.symm hjk) hr)).val))
        else 0) +
      (∑ r ∈ S,
        if hr : r ∈ S then
          (fermatEpsInt i j r *
            (-1 : ℤ) ^ ((((Finset.univ.erase i).erase j).erase r).filter (· < k)).card) •
            (v r • (ExteriorAlgebra.ι A (v k ^ 5 • KaehlerDifferential.D (ZMod p) A (v k)) *
              (fermatWedge p v 2 ((((Finset.univ.erase i).erase j).erase r).erase k)
                (hcard_2 i j k hij hik hjk hr)).val))
        else 0) =
      ∑ r ∈ S, (fermatEpsInt j k i • v r ^ 6) • (fermatWedge p v 3 S hS_card).val := by
    simp_rw [hS1, hS2]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [dite_eq_left (hS1.symm ▸ hr), dite_eq_left (hS2.symm ▸ hr), dite_eq_left hr]
    have hSr1 : (((Finset.univ.erase j).erase k).erase r).erase i = S.erase r := by
      ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have hSr2 : (((Finset.univ.erase i).erase k).erase r).erase j = S.erase r := by
      ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have hSr3 : (((Finset.univ.erase i).erase j).erase r).erase k = S.erase r := by
      ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have hSrcard : (S.erase r).card = 2 := by rw [Finset.card_erase_of_mem hr, hS_card]
    have hwr1 : (fermatWedge p v 2 ((((Finset.univ.erase j).erase k).erase r).erase i)
        (hcard_2 j k i hjk (Ne.symm hij) (Ne.symm hik) (hS1.symm ▸ hr))).val =
        (fermatWedge p v 2 (S.erase r) hSrcard).val := by congr 1; simp only [hSr1]
    have hwr2 : (fermatWedge p v 2 ((((Finset.univ.erase i).erase k).erase r).erase j)
        (hcard_2 i k j hik hij (Ne.symm hjk) (hS2.symm ▸ hr))).val =
        (fermatWedge p v 2 (S.erase r) hSrcard).val := by congr 1; simp only [hSr2]
    have hwr3 : (fermatWedge p v 2 ((((Finset.univ.erase i).erase j).erase r).erase k)
        (hcard_2 i j k hij hik hjk hr)).val =
        (fermatWedge p v 2 (S.erase r) hSrcard).val := by congr 1; simp only [hSr3]
    rw [hwr1, hwr2, hwr3]
    have hs1 := fermatCocycle_sign_i i j k r hijk hr
    have hs2 : fermatEpsInt i k r *
        (-1 : ℤ) ^ ((((Finset.univ.erase i).erase k).erase r).filter (· < j)).card =
        fermatEpsInt j k i * (-1 : ℤ) ^ (S.filter (· < r)).card := by
      have h := fermatCocycle_sign_i j i k r ⟨Ne.symm hij, hjk, hik⟩ (by
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hr ⊢; tauto)
      have hset : ((Finset.univ.erase j).erase i).erase k = S := by
        ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      rw [hset, he1, neg_neg] at h
      exact h
    have hs3 : fermatEpsInt i j r *
        (-1 : ℤ) ^ ((((Finset.univ.erase i).erase j).erase r).filter (· < k)).card =
        -fermatEpsInt j k i * (-1 : ℤ) ^ (S.filter (· < r)).card := by
      have h := fermatCocycle_sign_i k i j r ⟨Ne.symm hik, Ne.symm hjk, hij⟩ (by
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hr ⊢; tauto)
      have hset : ((Finset.univ.erase k).erase i).erase j = S := by
        ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      rw [hset, he2] at h
      exact h
    rw [hs1, hs2, hs3, neg_mul, neg_zsmul, neg_zsmul, sub_eq_add_neg,
      ← neg_add, ← neg_add, ← smul_add, ← smul_add, ← smul_add, ← smul_add,
      ← add_mul, ← add_mul, ← map_add, ← map_add]
    have hrel3 : v i ^ 5 • KaehlerDifferential.D (ZMod p) A (v i) +
        v j ^ 5 • KaehlerDifferential.D (ZMod p) A (v j) +
        v k ^ 5 • KaehlerDifferential.D (ZMod p) A (v k) =
        -(∑ s ∈ S, v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s)) := by
      have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
        (fun s ↦ v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s)) (Finset.mem_univ i)
      have h2 := Finset.sum_erase_add (Finset.univ.erase i)
        (fun s ↦ v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s))
        (show j ∈ Finset.univ.erase i by simp [Ne.symm hij])
      have h3 := Finset.sum_erase_add ((Finset.univ.erase i).erase j)
        (fun s ↦ v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s))
        (show k ∈ (Finset.univ.erase i).erase j by simp [Ne.symm hik, Ne.symm hjk])
      rw [hrel] at h1
      change (∑ s ∈ S, v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s)) + _ = _ at h3
      rw [← h2, ← h3] at h1
      apply eq_neg_of_add_eq_zero_left
      rw [← h1]; abel
    rw [hrel3, map_neg, neg_mul, smul_neg, smul_neg, neg_neg, map_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single r]
    · rw [map_smul, smul_mul_assoc]
      have hins := fermatWedge_insert_coe p v 2 (S.erase r) hSrcard (Finset.notMem_erase r S)
        (by rw [Finset.insert_erase hr, hS_card])
      have hcast : (fermatWedge p v 3 (insert r (S.erase r))
          (by rw [Finset.insert_erase hr, hS_card])).val =
          (fermatWedge p v 3 S hS_card).val := by
        congr 1; simp only [Finset.insert_erase hr]
      rw [hcast] at hins
      have hflt : ((S.erase r).filter (· < r)).card = (S.filter (· < r)).card := by
        congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hs⟩, hlt⟩ ↦ ⟨hs, hlt⟩, fun ⟨hs, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hs⟩, hlt⟩⟩
      rw [hins, hflt, ← Int.cast_smul_eq_zsmul A, ← Int.cast_smul_eq_zsmul A,
        smul_smul, smul_smul, smul_smul]
      congr 1
      have hsq1 : ((-1 : A) ^ (S.filter (· < r)).card) * ((-1 : A) ^ (S.filter (· < r)).card) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [zsmul_eq_mul]
      push_cast
      change (fermatEpsInt j k i : A) * (-1 : A) ^ (S.filter (· < r)).card * v r * v r ^ 5 *
          (-1 : A) ^ (S.filter (· < r)).card = _
      calc
        (fermatEpsInt j k i : A) * (-1 : A) ^ (S.filter (· < r)).card * v r * v r ^ 5 *
            (-1 : A) ^ (S.filter (· < r)).card =
          (fermatEpsInt j k i : A) * v r ^ 6 *
            ((-1 : A) ^ (S.filter (· < r)).card * (-1 : A) ^ (S.filter (· < r)).card) := by ring
        _ = (fermatEpsInt j k i : A) * v r ^ 6 := by rw [hsq1, mul_one]
    · intro s hs hsr
      have hsmem : s ∈ S.erase r := Finset.mem_erase.mpr ⟨hsr, hs⟩
      rw [map_smul, smul_mul_assoc, fermatWedge_mul_mem_coe p v 2 (S.erase r) hSrcard hsmem,
        smul_zero]
    · intro hm; exact (hm hr).elim
  have hsum6 : ∑ s : Fin 6, v s ^ 6 =
      v i ^ 6 + v j ^ 6 + v k ^ 6 + ∑ r ∈ S, v r ^ 6 := by
    have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin 6)) (fun s ↦ v s ^ 6) (Finset.mem_univ i)
    have h2 := Finset.sum_erase_add (Finset.univ.erase i) (fun s ↦ v s ^ 6)
      (show j ∈ Finset.univ.erase i by simp [Ne.symm hij])
    have h3 := Finset.sum_erase_add ((Finset.univ.erase i).erase j) (fun s ↦ v s ^ 6)
      (show k ∈ (Finset.univ.erase i).erase j by simp [Ne.symm hik, Ne.symm hjk])
    change (∑ r ∈ S, v r ^ 6) + v k ^ 6 = _ at h3
    linear_combination -h1 - h2 - h3
  rw [he1, he2, neg_zsmul, neg_smul]
  have hrearr : ∀ (a b c d e f : DeRhamAlg (ZMod p) A),
      (a + b) - (-c + d) + (e + f) = (a + c + e) + ((b - d) + f) := fun a b c d e f ↦ by abel
  rw [hrearr, hsum_r, ← add_smul, ← add_smul, ← Finset.sum_smul, ← add_smul,
    ← smul_add, ← smul_add, ← Finset.smul_sum, ← smul_add, ← hsum6, hsum, smul_zero, zero_smul]

/-- Exterior derivative of `fermatOmega3 p v i j`. -/
theorem fermatOmega3_diff_coe (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) {i j : Fin 6} (hij : i ≠ j) :
    (deRhamDiff (ZMod p) A 3 (fermatOmega3 p v i j)).val =
      (4 * fermatOrientInt j i) •
        (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
  change deRhamTotalDiff (ZMod p) A (∑ r : Fin 6, if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
      (fermatEpsInt i j r • v r) •
        fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r)
          (fermatTripleComplement_card h)
    else 0).val = _
  rw [Submodule.coe_sum, map_sum, ← Finset.sum_subset (show fermatCoordinateSet i j ⊆ Finset.univ from Finset.subset_univ _)]
  · have hterm : ∀ r ∈ fermatCoordinateSet i j,
        deRhamTotalDiff (ZMod p) A (if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
          (fermatEpsInt i j r • v r) •
            fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r)
              (fermatTripleComplement_card h)
        else 0).val =
        fermatOrientInt j i •
          (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
      intro r hr
      have hir : i ≠ r := by simp only [fermatCoordinateSet, Finset.mem_erase] at hr; exact hr.1.symm
      have hjr : j ≠ r := by simp only [fermatCoordinateSet, Finset.mem_erase] at hr; exact hr.2.1.symm
      have htriple : i ≠ j ∧ i ≠ r ∧ j ≠ r := ⟨hij, hir, hjr⟩
      rw [dite_eq_left htriple]
      change deRhamTotalDiff (ZMod p) A ((fermatEpsInt i j r • v r) •
        (fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r)
          (fermatTripleComplement_card htriple)).val) = _
      have hcl : deRhamTotalDiff (ZMod p) A
          (fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r)
            (fermatTripleComplement_card htriple)).val = 0 :=
        congrArg Subtype.val (fermatWedge_closed p v 3 _ _)
      rw [Algebra.smul_def, deRhamTotalDiff_mul, hcl, mul_zero, add_zero,
        deRhamTotalDiff_algebraMap, map_zsmul, map_zsmul, smul_mul_assoc]
      have hset : ((Finset.univ.erase i).erase j).erase r = (fermatCoordinateSet i j).erase r := by
        ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      have hcard : ((fermatCoordinateSet i j).erase r).card = 3 := by
        rw [Finset.card_erase_of_mem hr, fermatCoordinateSet_card hij]
      have hw : (fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r)
          (fermatTripleComplement_card htriple)).val =
          (fermatWedge p v 3 ((fermatCoordinateSet i j).erase r) hcard).val := by
        congr 1; simp only [hset]
      rw [hw]
      have hins := fermatWedge_insert_coe p v 3 ((fermatCoordinateSet i j).erase r) hcard
        (Finset.notMem_erase r _) (by rw [Finset.insert_erase hr, fermatCoordinateSet_card hij])
      have hcast : (fermatWedge p v 4 (insert r ((fermatCoordinateSet i j).erase r))
          (by rw [Finset.insert_erase hr, fermatCoordinateSet_card hij])).val =
          (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
        congr 1; simp only [Finset.insert_erase hr]
      rw [hcast] at hins
      have hflt : (((fermatCoordinateSet i j).erase r).filter (· < r)).card =
          ((fermatCoordinateSet i j).filter (· < r)).card := by
        congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hs⟩, hlt⟩ ↦ ⟨hs, hlt⟩, fun ⟨hs, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hs⟩, hlt⟩⟩
      rw [hins, hflt, smul_smul, fermatEpsInt_insert_sign i j r htriple]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, fermatCoordinateSet_card hij,
      ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, Nat.cast_ofNat]
  · intro r _ hr
    have hnot : ¬ (i ≠ j ∧ i ≠ r ∧ j ≠ r) := by
      rintro ⟨_, h1, h2⟩
      exact hr (by simp [fermatCoordinateSet, h1.symm, h2.symm])
    rw [dite_eq_right hnot, Submodule.coe_zero, map_zero]

/-- Wedging `D (v t)` on the left of `fermatOmega3 p v i j` for any `t : Fin 6`. -/
theorem dv_mul_fermatOmega3_of_mem (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) {i j t : Fin 6} (hij : i ≠ j) (ht : t ∈ fermatCoordinateSet i j) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v t)) * (fermatOmega3 p v i j).val =
      (fermatOrientInt j i • v t) •
        (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
  change ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v t)) *
      (∑ r : Fin 6, if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
        (fermatEpsInt i j r • v r) •
          fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r)
            (fermatTripleComplement_card h)
      else 0).val = _
  rw [Submodule.coe_sum, Finset.mul_sum, Finset.sum_eq_single t]
  · have hit : i ≠ t := by simp only [fermatCoordinateSet, Finset.mem_erase] at ht; exact ht.1.symm
    have hjt : j ≠ t := by simp only [fermatCoordinateSet, Finset.mem_erase] at ht; exact ht.2.1.symm
    have htriple : i ≠ j ∧ i ≠ t ∧ j ≠ t := ⟨hij, hit, hjt⟩
    rw [dite_eq_left htriple]
    change ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v t)) *
      ((fermatEpsInt i j t • v t) •
        (fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase t)
          (fermatTripleComplement_card htriple)).val) = _
    rw [mul_smul_comm]
    have hset : ((Finset.univ.erase i).erase j).erase t = (fermatCoordinateSet i j).erase t := by
      ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have hcard : ((fermatCoordinateSet i j).erase t).card = 3 := by
      rw [Finset.card_erase_of_mem ht, fermatCoordinateSet_card hij]
    have hw : (fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase t)
        (fermatTripleComplement_card htriple)).val =
        (fermatWedge p v 3 ((fermatCoordinateSet i j).erase t) hcard).val := by
      congr 1; simp only [hset]
    rw [hw]
    have hins := fermatWedge_insert_coe p v 3 ((fermatCoordinateSet i j).erase t) hcard
      (Finset.notMem_erase t _) (by rw [Finset.insert_erase ht, fermatCoordinateSet_card hij])
    have hcast : (fermatWedge p v 4 (insert t ((fermatCoordinateSet i j).erase t))
        (by rw [Finset.insert_erase ht, fermatCoordinateSet_card hij])).val =
        (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
      congr 1; simp only [Finset.insert_erase ht]
    rw [hcast] at hins
    have hflt : (((fermatCoordinateSet i j).erase t).filter (· < t)).card =
        ((fermatCoordinateSet i j).filter (· < t)).card := by
      congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hs⟩, hlt⟩ ↦ ⟨hs, hlt⟩, fun ⟨hs, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hs⟩, hlt⟩⟩
    rw [hins, hflt, zsmul_eq_mul, ← Int.cast_smul_eq_zsmul A, smul_smul]
    congr 1
    rw [zsmul_eq_mul]
    have hs := congrArg (fun z : ℤ ↦ (z : A)) (fermatEpsInt_insert_sign i j t htriple)
    push_cast at hs ⊢
    calc
      (fermatEpsInt i j t : A) * v t * (-1 : A) ^ ((fermatCoordinateSet i j).filter (· < t)).card =
        ((fermatEpsInt i j t : A) * (-1 : A) ^ ((fermatCoordinateSet i j).filter (· < t)).card) * v t := by ring
      _ = (fermatOrientInt j i : A) * v t := by rw [hs]
  · intro r _ hrt
    split_ifs with hr
    · have ht_mem : t ∈ ((Finset.univ.erase i).erase j).erase r := by
        simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at ht ⊢
        exact ⟨hrt.symm, ht.2, ht.1⟩
      change ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v t)) *
        ((fermatEpsInt i j r • v r) • _) = 0
      rw [mul_smul_comm, fermatWedge_mul_mem_coe p v 3 _ _ ht_mem, smul_zero]
    · simp
  · intro hm; exact (hm (Finset.mem_univ t)).elim

theorem dv_mul_fermatOmega3_first (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) {i j : Fin 6} (hij : i ≠ j) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v i)) * (fermatOmega3 p v i j).val =
      -(fermatOmega4 p v j).val +
        (fermatOrientInt j i • v i) •
          (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
  change ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v i)) *
      (∑ r : Fin 6, if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
        (fermatEpsInt i j r • v r) •
          fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r)
            (fermatTripleComplement_card h)
      else 0).val = _
  rw [Submodule.coe_sum, Finset.mul_sum]
  have hRHS : -(fermatOmega4 p v j).val +
      (fermatOrientInt j i • v i) •
        (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val =
      ∑ r : Fin 6, if h : i ≠ j ∧ i ≠ r ∧ j ≠ r then
        -((fermatOrientInt j r • v r) •
          (fermatWedge p v 4 (fermatCoordinateSet j r) (fermatCoordinateSet_card h.2.2)).val)
      else 0 := by
    change -(∑ r : Fin 6, if h : j ≠ r then
        (fermatOrientInt j r • v r) •
          fermatWedge p v 4 (fermatCoordinateSet j r) (fermatCoordinateSet_card h)
      else 0).val + _ = _
    rw [Submodule.coe_sum, ← Finset.sum_neg_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      dite_eq_right (not_not.mpr rfl), Submodule.coe_zero, neg_zero, zero_add,
      ← Finset.add_sum_erase _ _ (show i ∈ Finset.univ.erase j by simp [hij]),
      dite_eq_left (Ne.symm hij)]
    have hset : fermatCoordinateSet j i = fermatCoordinateSet i j := by
      ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have hw : (fermatWedge p v 4 (fermatCoordinateSet j i) (fermatCoordinateSet_card (Ne.symm hij))).val =
        (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
      congr 1; simp only [hset]
    change -((fermatOrientInt j i • v i) •
        (fermatWedge p v 4 (fermatCoordinateSet j i) (fermatCoordinateSet_card (Ne.symm hij))).val) + _ + _ = _
    rw [hw, add_comm (-_), add_assoc, neg_add_cancel, add_zero]
    rw [← Finset.sum_subset (show (Finset.univ.erase j).erase i ⊆ Finset.univ from Finset.subset_univ _)]
    · apply Finset.sum_congr rfl
      intro r hr
      have hir : i ≠ r := by simp only [Finset.mem_erase] at hr; exact hr.1.symm
      have hjr : j ≠ r := by simp only [Finset.mem_erase] at hr; exact hr.2.1.symm
      rw [dite_eq_left hjr, dite_eq_left ⟨hij, hir, hjr⟩]
      rfl
    · intro r _ hr
      have hnot : ¬ (i ≠ j ∧ i ≠ r ∧ j ≠ r) := by
        rintro ⟨_, h1, h2⟩; exact hr (by simp [h1.symm, h2.symm])
      rw [dite_eq_right hnot]
  rw [hRHS]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs with h
  · change ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v i)) *
        ((fermatEpsInt i j r • v r) •
          (fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r)
            (fermatTripleComplement_card h)).val) = _
    rw [mul_smul_comm]
    have hset : ((Finset.univ.erase i).erase j).erase r = (fermatCoordinateSet j r).erase i := by
      ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have hi_mem : i ∈ fermatCoordinateSet j r := by
      simp [fermatCoordinateSet, h.1, h.2.1]
    have hcard : ((fermatCoordinateSet j r).erase i).card = 3 := by
      rw [Finset.card_erase_of_mem hi_mem, fermatCoordinateSet_card h.2.2]
    have hw : (fermatWedge p v 3 (((Finset.univ.erase i).erase j).erase r)
        (fermatTripleComplement_card h)).val =
        (fermatWedge p v 3 ((fermatCoordinateSet j r).erase i) hcard).val := by
      congr 1; simp only [hset]
    rw [hw]
    have hins := fermatWedge_insert_coe p v 3 ((fermatCoordinateSet j r).erase i) hcard
      (Finset.notMem_erase i _) (by rw [Finset.insert_erase hi_mem, fermatCoordinateSet_card h.2.2])
    have hcast : (fermatWedge p v 4 (insert i ((fermatCoordinateSet j r).erase i))
        (by rw [Finset.insert_erase hi_mem, fermatCoordinateSet_card h.2.2])).val =
        (fermatWedge p v 4 (fermatCoordinateSet j r) (fermatCoordinateSet_card h.2.2)).val := by
      congr 1; simp only [Finset.insert_erase hi_mem]
    rw [hcast] at hins
    have hflt : (((fermatCoordinateSet j r).erase i).filter (· < i)).card =
        ((fermatCoordinateSet j r).filter (· < i)).card := by
      congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hs⟩, hlt⟩ ↦ ⟨hs, hlt⟩, fun ⟨hs, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hs⟩, hlt⟩⟩
    rw [hins, hflt, zsmul_eq_mul, ← Int.cast_smul_eq_zsmul A, smul_smul, ← neg_smul]
    congr 1
    rw [zsmul_eq_mul]
    have hs := congrArg (fun z : ℤ ↦ (z : A)) (fermatEpsInt_insert_first i j r h)
    push_cast at hs ⊢
    calc
      (fermatEpsInt i j r : A) * v r * (-1 : A) ^ ((fermatCoordinateSet j r).filter (· < i)).card =
        ((fermatEpsInt i j r : A) * (-1 : A) ^ ((fermatCoordinateSet j r).filter (· < i)).card) * v r := by ring
      _ = -(fermatOrientInt j r : A) * v r := by rw [hs]
      _ = -((fermatOrientInt j r : A) * v r) := by ring
  · simp

theorem dv_mul_fermatOmega3_second (p : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) {i j : Fin 6} (hij : i ≠ j) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v j)) * (fermatOmega3 p v i j).val =
      (fermatOmega4 p v i).val +
        (fermatOrientInt j i • v j) •
          (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
  have h := dv_mul_fermatOmega3_first p v (Ne.symm hij)
  rw [fermatOmega3_swap, Submodule.coe_neg, mul_neg] at h
  have hset : fermatCoordinateSet j i = fermatCoordinateSet i j := by
    ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hw : (fermatWedge p v 4 (fermatCoordinateSet j i) (fermatCoordinateSet_card (Ne.symm hij))).val =
      (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
    congr 1; simp only [hset]
  rw [hw, fermatOrientInt_swap j i, neg_zsmul, neg_smul] at h
  have hneg := congrArg Neg.neg h
  simpa only [neg_neg, neg_add, add_comm] using hneg

private theorem fermat_product_derivative (p : ℕ)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (e : Fin 6 → ℕ) :
    KaehlerDifferential.D (ZMod p) A (∏ r : Fin 6, v r ^ e r) =
      ∑ t : Fin 6, ((e t : A) * v t ^ (e t - 1) * ∏ r ∈ Finset.univ.erase t, v r ^ e r) •
      KaehlerDifferential.D (ZMod p) A (v t) := by
  have hgen : ∀ S : Finset (Fin 6),
      KaehlerDifferential.D (ZMod p) A (∏ r ∈ S, v r ^ e r) =
        ∑ t ∈ S, ((e t : A) * v t ^ (e t - 1) * ∏ r ∈ S.erase t, v r ^ e r) •
          KaehlerDifferential.D (ZMod p) A (v t) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      rw [Finset.prod_insert hx, Derivation.leibniz, ih, Finset.sum_insert hx,
        Finset.erase_insert hx, Finset.smul_sum]
      have hDx : KaehlerDifferential.D (ZMod p) A (v x ^ e x) =
          ((e x : A) * v x ^ (e x - 1)) • KaehlerDifferential.D (ZMod p) A (v x) := by
        cases h : e x with
        | zero => simp
        | succ n =>
          rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, smul_smul]
      rw [hDx, smul_smul, add_comm]
      congr 1
      · congr 1; ring
      · apply Finset.sum_congr rfl
        intro t ht
        have htx : t ≠ x := fun h ↦ hx (h ▸ ht)
        rw [smul_smul, Finset.erase_insert_of_ne htx.symm, Finset.prod_insert (by simp [hx])]
        congr 1; ring
  exact hgen Finset.univ

private theorem fermat_inverse_derivative (p : ℕ)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (x y : A) (hxy : x * y = 1) :
    KaehlerDifferential.D (ZMod p) A y =
      -(y ^ 2) • KaehlerDifferential.D (ZMod p) A x := by
  have h0 := congrArg (KaehlerDifferential.D (ZMod p) A) hxy
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h0
  have h1 := congrArg (y • ·) h0
  rw [smul_add, smul_smul, smul_smul, smul_zero, mul_comm y x, hxy, one_smul] at h1
  rw [← sq] at h1
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h1

/-- Master exterior-derivative formula for `fermatGamma` on any Fermat algebra. -/
theorem fermatGamma_diff_general {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (hsum_v : ∑ r : Fin 6, v r ^ 6 = 0)
    (e : Fin 6 → ℕ) (hsum_e : ∑ r : Fin 6, e r = 6)
    {i j : Fin 6} (hij : i ≠ j)
    (hi : IsRingUnit (v i)) (hj : IsRingUnit (v j)) :
    let ui := hi.unit
    let uj := hj.unit
    let c36 : A := algebraMap (ZMod p) A (36 : ZMod p)⁻¹
    deRhamDiff (ZMod p) A 3
      ((c36 * (∏ r : Fin 6, v r ^ e r) *
        (@Units.val A (ringMonoid A) (ui⁻¹ ^ 5)) *
        (@Units.val A (ringMonoid A) (uj⁻¹ ^ 5))) • fermatOmega3 p v i j) =
      (c36 * algebraMap (ZMod p) A ((e j : ZMod p) - 5) * (∏ r : Fin 6, v r ^ e r) *
        (@Units.val A (ringMonoid A) (uj⁻¹ ^ 11))) • fermatOmega4 p v j -
      (c36 * algebraMap (ZMod p) A ((e i : ZMod p) - 5) * (∏ r : Fin 6, v r ^ e r) *
        (@Units.val A (ringMonoid A) (ui⁻¹ ^ 11))) • fermatOmega4 p v i := by
  intro ui uj c36
  have hui_val : (@Units.val A (ringMonoid A) ui) = v i := hi.unit_spec
  have huj_val : (@Units.val A (ringMonoid A) uj) = v j := hj.unit_spec
  let inv_i : A := @Units.val A (ringMonoid A) ui⁻¹
  let inv_j : A := @Units.val A (ringMonoid A) uj⁻¹
  have hmul_i : v i * inv_i = 1 := isRingUnit_mul_inv hi
  have hmul_j : v j * inv_j = 1 := isRingUnit_mul_inv hj
  have hD_inv_i := fermat_inverse_derivative p (v i) inv_i hmul_i
  have hD_inv_j := fermat_inverse_derivative p (v j) inv_j hmul_j
  let P : A := ∏ r : Fin 6, v r ^ e r
  have hP_split (t : Fin 6) : P = v t ^ e t * ∏ r ∈ Finset.univ.erase t, v r ^ e r :=
    (Finset.mul_prod_erase Finset.univ (fun r ↦ v r ^ e r) (Finset.mem_univ t)).symm
  have hD_P := fermat_product_derivative p v e
  let coeff : A := c36 * P * inv_i ^ 5 * inv_j ^ 5
  have hcoeff_eq : c36 * P * (@Units.val A (ringMonoid A) (ui⁻¹ ^ 5)) *
      (@Units.val A (ringMonoid A) (uj⁻¹ ^ 5)) = coeff := rfl
  have hD_coeff : KaehlerDifferential.D (ZMod p) A coeff =
      (c36 * inv_i ^ 5 * inv_j ^ 5) • KaehlerDifferential.D (ZMod p) A P +
      (-(5 : A) * coeff * inv_i) • KaehlerDifferential.D (ZMod p) A (v i) +
      (-(5 : A) * coeff * inv_j) • KaehlerDifferential.D (ZMod p) A (v j) := by
    have hDc36 : KaehlerDifferential.D (ZMod p) A c36 = 0 := Derivation.map_algebraMap _ _
    have hD5i : KaehlerDifferential.D (ZMod p) A (inv_i ^ 5) =
        (-(5 : A) * inv_i ^ 6) • KaehlerDifferential.D (ZMod p) A (v i) := by
      rw [Derivation.leibniz_pow, hD_inv_i, ← Nat.cast_smul_eq_nsmul A, smul_smul, smul_smul]
      congr 1; push_cast; ring
    have hD5j : KaehlerDifferential.D (ZMod p) A (inv_j ^ 5) =
        (-(5 : A) * inv_j ^ 6) • KaehlerDifferential.D (ZMod p) A (v j) := by
      rw [Derivation.leibniz_pow, hD_inv_j, ← Nat.cast_smul_eq_nsmul A, smul_smul, smul_smul]
      congr 1; push_cast; ring
    change KaehlerDifferential.D (ZMod p) A (c36 * P * inv_i ^ 5 * inv_j ^ 5) = _
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hDc36, hD5i, hD5j]
    simp only [smul_zero, add_zero, smul_add, smul_smul, coeff]
    have h1 : inv_j ^ 5 * (inv_i ^ 5 * c36) = c36 * inv_i ^ 5 * inv_j ^ 5 := by ring
    have h2 : inv_j ^ 5 * (c36 * P * (-5 * inv_i ^ 6)) = -(5 : A) * (c36 * P * inv_i ^ 5 * inv_j ^ 5) * inv_i := by ring
    have h3 : c36 * P * inv_i ^ 5 * (-5 * inv_j ^ 6) = -(5 : A) * (c36 * P * inv_i ^ 5 * inv_j ^ 5) * inv_j := by ring
    rw [h1, h2, h3]
    abel
  -- Now compute `deRhamDiff (coeff • fermatOmega3 p v i j)` using `deRhamTotalDiff_mul`
  apply Subtype.ext
  rw [hcoeff_eq]
  change deRhamTotalDiff (ZMod p) A (coeff • (fermatOmega3 p v i j).val) = _
  rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes,
    ← Algebra.smul_def]
  have hdiff3 := fermatOmega3_diff_coe p v hij
  change deRhamTotalDiff (ZMod p) A (fermatOmega3 p v i j).val = _ at hdiff3
  rw [hdiff3, hD_coeff, hD_P, Finset.smul_sum, map_add, map_add, map_sum,
    add_mul, add_mul, Finset.sum_mul]
  -- Split the `∑ t : Fin 6` into `t = i`, `t = j`, and `t ∈ fermatCoordinateSet i j`
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (show i ∈ Finset.univ.erase j by simp [hij])]
  change _ + (_ + ∑ t ∈ fermatCoordinateSet i j, _) + _ + _ + _ = _
  have hterm_t : ∀ t ∈ fermatCoordinateSet i j,
      ExteriorAlgebra.ι A
          ((c36 * inv_i ^ 5 * inv_j ^ 5) •
            (((e t : A) * v t ^ (e t - 1) * ∏ r ∈ Finset.univ.erase t, v r ^ e r) •
              KaehlerDifferential.D (ZMod p) A (v t))) *
        (fermatOmega3 p v i j).val =
      ((e t : A) * coeff * (fermatOrientInt j i : A)) •
        (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
    intro t ht
    rw [smul_smul, map_smul, smul_mul_assoc, dv_mul_fermatOmega3_of_mem p v hij ht, smul_smul]
    congr 1
    simp only [zsmul_eq_mul, coeff]
    cases het : e t with
    | zero => simp
    | succ n =>
      have hP' := hP_split t
      rw [het, pow_succ'] at hP'
      calc
        c36 * inv_i ^ 5 * inv_j ^ 5 *
            (((n + 1 : ℕ) : A) * v t ^ n * ∏ r ∈ Finset.univ.erase t, v r ^ e r) *
            ((fermatOrientInt j i : A) * v t) =
          ((n + 1 : ℕ) : A) * (c36 * (v t * v t ^ n * ∏ r ∈ Finset.univ.erase t, v r ^ e r) *
            inv_i ^ 5 * inv_j ^ 5) * (fermatOrientInt j i : A) := by ring
        _ = ((n + 1 : ℕ) : A) * (c36 * P * inv_i ^ 5 * inv_j ^ 5) * (fermatOrientInt j i : A) := by
            rw [← hP']
  have hterm_i :
      ExteriorAlgebra.ι A
          ((c36 * inv_i ^ 5 * inv_j ^ 5) •
            (((e i : A) * v i ^ (e i - 1) * ∏ r ∈ Finset.univ.erase i, v r ^ e r) •
              KaehlerDifferential.D (ZMod p) A (v i))) *
        (fermatOmega3 p v i j).val =
      ((e i : A) * coeff * inv_i) •
        (-(fermatOmega4 p v j).val +
          (fermatOrientInt j i • v i) •
            (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val) := by
    rw [smul_smul, map_smul, smul_mul_assoc, dv_mul_fermatOmega3_first p v hij]
    congr 1
    simp only [coeff]
    cases hei : e i with
    | zero => simp
    | succ n =>
      have hP' := hP_split i
      rw [hei, pow_succ'] at hP'
      calc
        c36 * inv_i ^ 5 * inv_j ^ 5 *
            (((n + 1 : ℕ) : A) * v i ^ n * ∏ r ∈ Finset.univ.erase i, v r ^ e r) =
          ((n + 1 : ℕ) : A) * (c36 * ((v i * inv_i) * v i ^ n *
            ∏ r ∈ Finset.univ.erase i, v r ^ e r) * inv_i ^ 5 * inv_j ^ 5) := by
              rw [hmul_i, one_mul]; ring
        _ = ((n + 1 : ℕ) : A) * (c36 * P * inv_i ^ 5 * inv_j ^ 5) * inv_i := by
              rw [hP']; ring
  have hterm_j :
      ExteriorAlgebra.ι A
          ((c36 * inv_i ^ 5 * inv_j ^ 5) •
            (((e j : A) * v j ^ (e j - 1) * ∏ r ∈ Finset.univ.erase j, v r ^ e r) •
              KaehlerDifferential.D (ZMod p) A (v j))) *
        (fermatOmega3 p v i j).val =
      ((e j : A) * coeff * inv_j) •
        ((fermatOmega4 p v i).val +
          (fermatOrientInt j i • v j) •
            (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val) := by
    rw [smul_smul, map_smul, smul_mul_assoc, dv_mul_fermatOmega3_second p v hij]
    congr 1
    simp only [coeff]
    cases hej : e j with
    | zero => simp
    | succ n =>
      have hP' := hP_split j
      rw [hej, pow_succ'] at hP'
      calc
        c36 * inv_i ^ 5 * inv_j ^ 5 *
            (((n + 1 : ℕ) : A) * v j ^ n * ∏ r ∈ Finset.univ.erase j, v r ^ e r) =
          ((n + 1 : ℕ) : A) * (c36 * ((v j * inv_j) * v j ^ n *
            ∏ r ∈ Finset.univ.erase j, v r ^ e r) * inv_i ^ 5 * inv_j ^ 5) := by
              rw [hmul_j, one_mul]; ring
        _ = ((n + 1 : ℕ) : A) * (c36 * P * inv_i ^ 5 * inv_j ^ 5) * inv_j := by
              rw [hP']; ring
  rw [Finset.sum_congr rfl hterm_t, hterm_i, hterm_j, map_smul, map_smul,
    smul_mul_assoc, smul_mul_assoc, dv_mul_fermatOmega3_first p v hij,
    dv_mul_fermatOmega3_second p v hij]
  -- Now simplify the wedge4 coefficient: `(∑_{t ∈ S} e t) + (e i - 5) + (e j - 5) + 4 = 0`!
  have hsum_zero : (∑ t ∈ fermatCoordinateSet i j, (e t : A)) +
      ((e i : A) - 5) + ((e j : A) - 5) + 4 = 0 := by
    have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin 6)) e (Finset.mem_univ j)
    have h2 := Finset.sum_erase_add (Finset.univ.erase j) e
      (show i ∈ Finset.univ.erase j by simp [hij])
    rw [hsum_e] at h1
    change (∑ t ∈ fermatCoordinateSet i j, e t) + e i = _ at h2
    have hnat : (∑ t ∈ fermatCoordinateSet i j, e t) + e i + e j = 6 := by omega
    have hcast := congrArg (fun n : ℕ ↦ (n : A)) hnat
    push_cast at hcast
    linear_combination hcast
  -- Simplify `inv_i^5 • Ω4_j` and `inv_j^5 • Ω4_i` via `fermatOmega4_fermat_glue`!
  have hglue := congrArg Subtype.val (fermatOmega4_fermat_glue hq v hsum_v i j)
  change v j ^ 5 • (fermatOmega4 p v i).val = v i ^ 5 • (fermatOmega4 p v j).val at hglue
  have hglue_i : (inv_i ^ 5 * inv_j ^ 6) • (fermatOmega4 p v i).val =
      (inv_j ^ 11) • (fermatOmega4 p v j).val := by
    calc
      (inv_i ^ 5 * inv_j ^ 6) • (fermatOmega4 p v i).val
          = (inv_i ^ 5 * inv_j ^ 11) • (v j ^ 5 • (fermatOmega4 p v i).val) := by
              rw [smul_smul]
              congr 1
              calc
                inv_i ^ 5 * inv_j ^ 6 = inv_i ^ 5 * inv_j ^ 6 * (v j * inv_j) ^ 5 := by
                  rw [hmul_j, one_pow, mul_one]
                _ = inv_i ^ 5 * inv_j ^ 11 * v j ^ 5 := by ring
      _ = (inv_i ^ 5 * inv_j ^ 11) • (v i ^ 5 • (fermatOmega4 p v j).val) := by rw [hglue]
      _ = (inv_j ^ 11) • (fermatOmega4 p v j).val := by
          rw [smul_smul]
          congr 1
          calc
            inv_i ^ 5 * inv_j ^ 11 * v i ^ 5 = inv_j ^ 11 * (v i * inv_i) ^ 5 := by ring
            _ = inv_j ^ 11 := by rw [hmul_i, one_pow, mul_one]
  have hglue_j : (inv_i ^ 6 * inv_j ^ 5) • (fermatOmega4 p v j).val =
      (inv_i ^ 11) • (fermatOmega4 p v i).val := by
    calc
      (inv_i ^ 6 * inv_j ^ 5) • (fermatOmega4 p v j).val
          = (inv_i ^ 11 * inv_j ^ 5) • (v i ^ 5 • (fermatOmega4 p v j).val) := by
              rw [smul_smul]
              congr 1
              calc
                inv_i ^ 6 * inv_j ^ 5 = inv_i ^ 6 * inv_j ^ 5 * (v i * inv_i) ^ 5 := by
                  rw [hmul_i, one_pow, mul_one]
                _ = inv_i ^ 11 * inv_j ^ 5 * v i ^ 5 := by ring
      _ = (inv_i ^ 11 * inv_j ^ 5) • (v j ^ 5 • (fermatOmega4 p v i).val) := by rw [← hglue]
      _ = (inv_i ^ 11) • (fermatOmega4 p v i).val := by
          rw [smul_smul]
          congr 1
          calc
            inv_i ^ 11 * inv_j ^ 5 * v j ^ 5 = inv_i ^ 11 * (v j * inv_j) ^ 5 := by ring
            _ = inv_i ^ 11 := by rw [hmul_j, one_pow, mul_one]
  -- Collect the 3 pieces: Ω4_i, Ω4_j, and wedge4!
  simp only [smul_add, smul_neg, smul_smul, ← Finset.sum_smul]
  have hw4_coeff :
      (∑ t ∈ fermatCoordinateSet i j, (e t : A) * coeff * (fermatOrientInt j i : A)) +
      ((e i : A) * coeff * inv_i * (fermatOrientInt j i • v i) +
       -(5 : A) * coeff * inv_i * (fermatOrientInt j i • v i)) +
      ((e j : A) * coeff * inv_j * (fermatOrientInt j i • v j) +
       -(5 : A) * coeff * inv_j * (fermatOrientInt j i • v j)) +
      coeff * ((4 * fermatOrientInt j i : ℤ) : A) = 0 := by
    have hsum_fac : ∑ t ∈ fermatCoordinateSet i j, (e t : A) * coeff * (fermatOrientInt j i : A) =
        (∑ t ∈ fermatCoordinateSet i j, (e t : A)) * coeff * (fermatOrientInt j i : A) := by
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hsum_fac]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    calc
      (∑ t ∈ fermatCoordinateSet i j, (e t : A)) * coeff * (fermatOrientInt j i : A) +
          ((e i : A) * coeff * inv_i * ((fermatOrientInt j i : A) * v i) +
            -(5 : A) * coeff * inv_i * ((fermatOrientInt j i : A) * v i)) +
          ((e j : A) * coeff * inv_j * ((fermatOrientInt j i : A) * v j) +
            -(5 : A) * coeff * inv_j * ((fermatOrientInt j i : A) * v j)) +
          coeff * (4 * (fermatOrientInt j i : A)) =
        ((∑ t ∈ fermatCoordinateSet i j, (e t : A)) + ((e i : A) - 5) * (v i * inv_i) +
          ((e j : A) - 5) * (v j * inv_j) + 4) * coeff * (fermatOrientInt j i : A) := by ring
      _ = 0 := by rw [hmul_i, hmul_j, mul_one, mul_one, hsum_zero, zero_mul, zero_mul]
  have hLHS_collect :
      ((e j : A) * coeff * inv_j) • (fermatOmega4 p v i).val +
        ((e j : A) * coeff * inv_j * (fermatOrientInt j i • v j)) •
          (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val +
      (-(((e i : A) * coeff * inv_i) • (fermatOmega4 p v j).val) +
        ((e i : A) * coeff * inv_i * (fermatOrientInt j i • v i)) •
          (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val +
        (∑ t ∈ fermatCoordinateSet i j, (e t : A) * coeff * (fermatOrientInt j i : A)) •
          (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val) +
      (-((-(5 : A) * coeff * inv_i) • (fermatOmega4 p v j).val) +
        (-(5 : A) * coeff * inv_i * (fermatOrientInt j i • v i)) •
          (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val) +
      ((-(5 : A) * coeff * inv_j) • (fermatOmega4 p v i).val +
        (-(5 : A) * coeff * inv_j * (fermatOrientInt j i • v j)) •
          (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val) +
      coeff • ((4 * fermatOrientInt j i) •
        (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val) =
      (((e j : A) - 5) * c36 * P) • ((inv_i ^ 5 * inv_j ^ 6) • (fermatOmega4 p v i).val) -
      (((e i : A) - 5) * c36 * P) • ((inv_i ^ 6 * inv_j ^ 5) • (fermatOmega4 p v j).val) +
      ((∑ t ∈ fermatCoordinateSet i j, (e t : A) * coeff * (fermatOrientInt j i : A)) +
        ((e i : A) * coeff * inv_i * (fermatOrientInt j i • v i) +
          -(5 : A) * coeff * inv_i * (fermatOrientInt j i • v i)) +
        ((e j : A) * coeff * inv_j * (fermatOrientInt j i • v j) +
          -(5 : A) * coeff * inv_j * (fermatOrientInt j i • v j)) +
        coeff * ((4 * fermatOrientInt j i : ℤ) : A)) •
        (fermatWedge p v 4 (fermatCoordinateSet i j) (fermatCoordinateSet_card hij)).val := by
    rw [← Int.cast_smul_eq_zsmul A (4 * fermatOrientInt j i), smul_smul]
    simp only [smul_smul, coeff]
    have hA : (((e j : A) * (c36 * P * inv_i ^ 5 * inv_j ^ 5) * inv_j) • (fermatOmega4 p v i).val +
        (-(5 : A) * (c36 * P * inv_i ^ 5 * inv_j ^ 5) * inv_j) • (fermatOmega4 p v i).val) =
        (((e j : A) - 5) * c36 * P * (inv_i ^ 5 * inv_j ^ 6)) • (fermatOmega4 p v i).val := by
      rw [← add_smul]; congr 1; ring
    have hB : (-(((e i : A) * (c36 * P * inv_i ^ 5 * inv_j ^ 5) * inv_i) • (fermatOmega4 p v j).val) +
        -((-(5 : A) * (c36 * P * inv_i ^ 5 * inv_j ^ 5) * inv_i) • (fermatOmega4 p v j).val)) =
        -((((e i : A) - 5) * c36 * P * (inv_i ^ 6 * inv_j ^ 5)) • (fermatOmega4 p v j).val) := by
      rw [← neg_add, ← add_smul]; congr 2; ring
    rw [sub_eq_add_neg, ← hA, ← hB]
    simp only [add_smul]
    abel
  rw [hLHS_collect, hw4_coeff, zero_smul, add_zero, hglue_i, hglue_j]
  change _ = (c36 * algebraMap (ZMod p) A ((e j : ZMod p) - 5) * P *
      (@Units.val A (ringMonoid A) (uj⁻¹ ^ 11))) • (fermatOmega4 p v j).val -
    (c36 * algebraMap (ZMod p) A ((e i : ZMod p) - 5) * P *
      (@Units.val A (ringMonoid A) (ui⁻¹ ^ 11))) • (fermatOmega4 p v i).val
  rw [smul_smul, smul_smul]
  have h11i : (@Units.val A (ringMonoid A) (ui⁻¹ ^ 11)) = inv_i ^ 11 := rfl
  have h11j : (@Units.val A (ringMonoid A) (uj⁻¹ ^ 11)) = inv_j ^ 11 := rfl
  rw [h11i, h11j]
  congr 2
  · simp only [map_sub, map_natCast, map_ofNat]; ring
  · simp only [map_sub, map_natCast, map_ofNat]; ring

/-- Expressing `fermatPhi p e ia` in terms of `fermatOmega4`. -/
theorem fermatPhi_eq_omega4 {p : ℕ} [Fact p.Prime] (e : Fin 6 → ℕ) (ia : FermatChartIndex) :
    fermatPhi p e ia =
      (algebraMap (ZMod p) (fermatChartRing p ia) (36 : ZMod p)⁻¹ *
        algebraMap (ZMod p) (fermatChartRing p ia) ((e ia.val.1 : ZMod p) - 5) *
        (∏ r : Fin 6, fermatChartVariable p ia r ^ e r) *
        (@Units.val _ (ringMonoid _)
          ((IsLocalization.Away.algebraMap_isUnit (S := fermatChartRing p ia)
            (AdjoinRoot.mk (fermatChartEquation p) Polynomial.X)).unit⁻¹ ^ 11))) •
        fermatOmega4 p (fermatChartVariable p ia) ia.val.1 := by
  have hmon : fermatChartCoordinates p ia (MvPolynomial.monomial (fermatTopExponent e ia 0) (1 : ZMod p)) =
      ∏ r ∈ fermatCoordinateSet ia.val.1 ia.val.2, fermatChartVariable p ia r ^ e r := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
      Finsupp.prod_fintype _ _ (by simp), map_prod]
    trans (∏ s : Fin 4, fermatChartVariable p ia (fermatCoordinateEquiv ia s).val ^
        e (fermatCoordinateEquiv ia s).val)
    · apply Finset.prod_congr rfl
      intro s _
      rw [map_pow, ← fermatChartVariable_independent]
      change fermatChartVariable p ia (fermatCoordinateEquiv ia s).val ^
          (e (fermatCoordinateEquiv ia s).val + 6 * 0) = _
      simp
    · exact (Equiv.prod_comp (fermatCoordinateEquiv ia)
        (fun s : ↥(fermatCoordinateSet ia.val.1 ia.val.2) ↦
          fermatChartVariable p ia s.val ^ e s.val)).trans
        (Finset.prod_coe_sort (fermatCoordinateSet ia.val.1 ia.val.2)
          (fun r ↦ fermatChartVariable p ia r ^ e r))
  have hbasis : deRhamMap (fermatChartCoordinates p ia) 4
      (polyFormBasis (ZMod p) 4 4 (polyTopIndex 4)) =
      fermatWedge p (fermatChartVariable p ia) 4 (fermatCoordinateSet ia.val.1 ia.val.2)
        (fermatCoordinateSet_card ia.property) := by
    apply Subtype.ext
    rw [deRhamMap_coe, polyFormBasis_top_coe, deRhamAlgMap_ιMulti]
    change ExteriorAlgebra.ιMulti (fermatChartRing p ia) 4
      (fun s : Fin 4 ↦ kaehlerMap (fermatChartCoordinates p ia)
        (KaehlerDifferential.D (ZMod p) (FermatBase p) (MvPolynomial.X s))) = _
    unfold fermatWedge
    rw [exteriorPower.ιMulti_apply_coe]
    congr 1
    funext s
    rw [kaehlerMap_D, ← fermatChartVariable_independent]
    rfl
  rw [fermatOmega4_eq_of_one p (fermatChartVariable p ia) ia.property
    (fermatChartVariable_projective p ia)]
  unfold fermatPhi fermatPhiScalar
  rw [deRhamMap_smul, hmon, hbasis, ← Int.cast_smul_eq_zsmul (fermatChartRing p ia),
    smul_smul, smul_smul]
  congr 1
  have hprod6 : ∏ r : Fin 6, fermatChartVariable p ia r ^ e r =
      fermatChartImplicit p ia ^ e ia.val.1 *
        ∏ r ∈ fermatCoordinateSet ia.val.1 ia.val.2, fermatChartVariable p ia r ^ e r := by
    have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin 6))
      (fun r ↦ fermatChartVariable p ia r ^ e r) (Finset.mem_univ ia.val.2)
    have h2 := Finset.mul_prod_erase (Finset.univ.erase ia.val.2)
      (fun r ↦ fermatChartVariable p ia r ^ e r)
      (show ia.val.1 ∈ Finset.univ.erase ia.val.2 by simp [ia.property])
    rw [fermatChartVariable_projective, one_pow, one_mul] at h1
    rw [fermatChartVariable_implicit] at h2
    exact h1.symm.trans h2.symm
  rw [hprod6]
  -- Reconcile the unit powers `u^(e_i - 11)` vs `u^{e_i} * u^{-11}`
  let u1 := fermatChartImplicitUnit p ia
  let u2 := (IsLocalization.Away.algebraMap_isUnit (S := fermatChartRing p ia)
    (AdjoinRoot.mk (fermatChartEquation p) Polynomial.X)).unit
  have hu12 : (u1 : fermatChartRing p ia) = (@Units.val _ (ringMonoid _) u2) := by
    rw [fermatChartImplicitUnit_val]
    exact (IsLocalization.Away.algebraMap_isUnit (S := fermatChartRing p ia)
      (AdjoinRoot.mk (fermatChartEquation p) Polynomial.X)).unit_spec.symm
  have hinv_eq : ((u1 ^ ((e ia.val.1 : ℤ) - 11) : (fermatChartRing p ia)ˣ) : fermatChartRing p ia) =
      fermatChartImplicit p ia ^ e ia.val.1 * (@Units.val _ (ringMonoid _) (u2⁻¹ ^ 11)) := by
    have hmul_u2 : fermatChartImplicit p ia * (@Units.val _ (ringMonoid _) u2⁻¹) = 1 :=
      isRingUnit_mul_inv (IsLocalization.Away.algebraMap_isUnit (S := fermatChartRing p ia)
        (AdjoinRoot.mk (fermatChartEquation p) Polynomial.X))
    have hinv_u12 : ((u1⁻¹ : (fermatChartRing p ia)ˣ) : fermatChartRing p ia) =
        (@Units.val _ (ringMonoid _) u2⁻¹) := by
      calc
        ((u1⁻¹ : (fermatChartRing p ia)ˣ) : fermatChartRing p ia)
            = ((u1⁻¹ : (fermatChartRing p ia)ˣ) : fermatChartRing p ia) *
                (fermatChartImplicit p ia * (@Units.val _ (ringMonoid _) u2⁻¹)) := by
                rw [hmul_u2, mul_one]
        _ = (((u1⁻¹ : (fermatChartRing p ia)ˣ) : fermatChartRing p ia) * (u1 : fermatChartRing p ia)) *
              (@Units.val _ (ringMonoid _) u2⁻¹) := by
              rw [fermatChartImplicitUnit_val, mul_assoc]
        _ = (@Units.val _ (ringMonoid _) u2⁻¹) := by rw [Units.inv_mul, one_mul]
    rw [zpow_sub, zpow_natCast, zpow_ofNat, Units.val_mul, Units.val_pow_eq_pow_val,
      fermatChartImplicitUnit_val, ← inv_pow, Units.val_pow_eq_pow_val, hinv_u12]
    rfl
  rw [hinv_eq]
  have horient : (fermatOrientInt ia.val.1 ia.val.2 : fermatChartRing p ia) =
      algebraMap (ZMod p) (fermatChartRing p ia) (fermatChartOrientation p ia) := by
    rw [← fermatOrientInt_cast p ia, map_intCast]
  rw [horient, div_eq_mul_inv, map_mul, map_mul]
  ring

/-- Generic Griffiths 3-form expression on any algebra with 6 Fermat coordinates. -/
def fermatGammaExpr (p : ℕ) [Fact p.Prime] (e : Fin 6 → ℕ)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (i j : Fin 6) (hi : IsRingUnit (v i)) (hj : IsRingUnit (v j)) :
    deRhamModule (ZMod p) A 3 :=
  (algebraMap (ZMod p) A (36 : ZMod p)⁻¹ *
    (∏ r : Fin 6, v r ^ e r) *
    (@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) *
    (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5))) •
    fermatOmega3 p v i j

/-- Generic descent 4-form expression on any algebra with 6 Fermat coordinates. -/
def fermatPhiExpr (p : ℕ) [Fact p.Prime] (e : Fin 6 → ℕ)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (j : Fin 6) (hj : IsRingUnit (v j)) :
    deRhamModule (ZMod p) A 4 :=
  (algebraMap (ZMod p) A (36 : ZMod p)⁻¹ *
    algebraMap (ZMod p) A ((e j : ZMod p) - 5) *
    (∏ r : Fin 6, v r ^ e r) *
    (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 11))) •
    fermatOmega4 p v j

theorem ringUnit_inv_pow_congr {R : Type*} [CommRing R] {x y : R}
    (hx : IsRingUnit x) (hy : IsRingUnit y) (hxy : x = y) (k : ℕ) :
    @Units.val R (ringMonoid R) (hx.unit⁻¹ ^ k) =
      @Units.val R (ringMonoid R) (hy.unit⁻¹ ^ k) := by
  have h1 : @Units.val R (ringMonoid R) hx.unit⁻¹ = @Units.val R (ringMonoid R) hy.unit⁻¹ := by
    have hm : y * @Units.val R (ringMonoid R) hx.unit⁻¹ = 1 := hxy ▸ isRingUnit_mul_inv hx
    calc
      @Units.val R (ringMonoid R) hx.unit⁻¹
          = (@Units.val R (ringMonoid R) hy.unit⁻¹ * y) * @Units.val R (ringMonoid R) hx.unit⁻¹ := by
              rw [isRingUnit_inv_mul hy, one_mul]
      _ = @Units.val R (ringMonoid R) hy.unit⁻¹ * (y * @Units.val R (ringMonoid R) hx.unit⁻¹) :=
              mul_assoc _ _ _
      _ = @Units.val R (ringMonoid R) hy.unit⁻¹ := by rw [hm, mul_one]
  change (@Units.val R (ringMonoid R) hx.unit⁻¹) ^ k = (@Units.val R (ringMonoid R) hy.unit⁻¹) ^ k
  rw [h1]

theorem fermatChartVariable_isUnit_i (p : ℕ) (ia : FermatChartIndex) :
    IsRingUnit (fermatChartVariable p ia ia.val.1) := by
  rw [fermatChartVariable_implicit]
  exact IsLocalization.Away.algebraMap_isUnit (S := fermatChartRing p ia)
    (AdjoinRoot.mk (fermatChartEquation p) Polynomial.X)

theorem fermatPhi_eq_phiExpr {p : ℕ} [Fact p.Prime] (e : Fin 6 → ℕ) (ia : FermatChartIndex) :
    fermatPhi p e ia =
      fermatPhiExpr p e (fermatChartVariable p ia) ia.val.1
        (fermatChartVariable_isUnit_i p ia) := by
  refine (fermatPhi_eq_omega4 e ia).trans ?_
  unfold fermatPhiExpr
  have hu : (@Units.val _ (ringMonoid _)
      ((IsLocalization.Away.algebraMap_isUnit (S := fermatChartRing p ia)
        (AdjoinRoot.mk (fermatChartEquation p) Polynomial.X)).unit⁻¹ ^ 11)) =
      (@Units.val _ (ringMonoid _) ((fermatChartVariable_isUnit_i p ia).unit⁻¹ ^ 11)) :=
    ringUnit_inv_pow_congr
      (IsLocalization.Away.algebraMap_isUnit (S := fermatChartRing p ia)
        (AdjoinRoot.mk (fermatChartEquation p) Polynomial.X))
      (fermatChartVariable_isUnit_i p ia)
      (fermatChartVariable_implicit p ia).symm 11
  rw [hu]

/-- The global Fermat Griffiths 1-cocycle `fermatGamma` on all 30 × 30 pairwise overlaps. -/
def fermatGamma (p : ℕ) [Fact p.Prime] (e : Fin 6 → ℕ) (ia jb : FermatChartIndex) :
    deRhamModule (ZMod p) (fermatOverlapRing p ia jb) 3 :=
  fermatGammaExpr p e (fermatOverlapVar p ia jb) ia.val.1 jb.val.1
    (fermatOverlapVar_isUnit_i p ia jb) (fermatOverlapVar_isUnit_j p ia jb)

theorem fermatGammaExpr_same_i (p : ℕ) [Fact p.Prime] (e : Fin 6 → ℕ)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) {i j : Fin 6} (h : i = j)
    (hi : IsRingUnit (v i)) (hj : IsRingUnit (v j)) :
    fermatGammaExpr p e v i j hi hj = 0 := by
  subst h
  unfold fermatGammaExpr
  rw [fermatOmega3_self, smul_zero]

theorem fermatGamma_same_i (p : ℕ) [Fact p.Prime] (e : Fin 6 → ℕ)
    {ia jb : FermatChartIndex} (h : ia.val.1 = jb.val.1) :
    fermatGamma p e ia jb = 0 :=
  fermatGammaExpr_same_i p e (fermatOverlapVar p ia jb) h
    (fermatOverlapVar_isUnit_i p ia jb) (fermatOverlapVar_isUnit_j p ia jb)

/-- Scaling invariance of `fermatGammaExpr` under rescaling all 6 coordinates by a unit. -/
theorem fermatGamma_rescaled {p : ℕ} [Fact p.Prime] (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A] (v : Fin 6 → A) (i j : Fin 6)
    (hi : IsRingUnit (v i)) (hj : IsRingUnit (v j))
    (s : A) (hs : IsRingUnit s)
    (his : IsRingUnit (v i * s)) (hjs : IsRingUnit (v j * s)) :
    fermatGammaExpr p e (fun r ↦ v r * s) i j his hjs = fermatGammaExpr p e v i j hi hj := by
  unfold fermatGammaExpr
  have hprod : ∏ r : Fin 6, (v r * s) ^ e r = (∏ r : Fin 6, v r ^ e r) * s ^ 6 := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  have hscale : fermatOmega3 p (fun r ↦ v r * s) i j = s ^ 4 • fermatOmega3 p v i j := by
    simpa only [mul_comm] using fermatOmega3_scale p s v i j
  have hinv_eq : ∀ (x : A) (hx : IsRingUnit x) (hxs : IsRingUnit (x * s)),
      (@Units.val A (ringMonoid A) hxs.unit⁻¹) =
        (@Units.val A (ringMonoid A) hx.unit⁻¹) * (@Units.val A (ringMonoid A) hs.unit⁻¹) := by
    intro x hx hxs
    let ix := @Units.val A (ringMonoid A) hx.unit⁻¹
    let is_ := @Units.val A (ringMonoid A) hs.unit⁻¹
    let ixs := @Units.val A (ringMonoid A) hxs.unit⁻¹
    have h1 : (x * s) * (ix * is_) = 1 := by
      calc
        (x * s) * (ix * is_) = (x * ix) * (s * is_) := by ring
        _ = 1 := by rw [isRingUnit_mul_inv hx, isRingUnit_mul_inv hs, mul_one]
    calc
      ixs = ixs * ((x * s) * (ix * is_)) := by rw [h1, mul_one]
      _ = (ixs * (x * s)) * (ix * is_) := (mul_assoc _ _ _).symm
      _ = ix * is_ := by rw [isRingUnit_inv_mul hxs, one_mul]
  have hi_inv : (@Units.val A (ringMonoid A) (his.unit⁻¹ ^ 5)) =
      (@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) * (@Units.val A (ringMonoid A) (hs.unit⁻¹ ^ 5)) := by
    change (@Units.val A (ringMonoid A) his.unit⁻¹) ^ 5 = _
    rw [hinv_eq (v i) hi his, mul_pow]
    rfl
  have hj_inv : (@Units.val A (ringMonoid A) (hjs.unit⁻¹ ^ 5)) =
      (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5)) * (@Units.val A (ringMonoid A) (hs.unit⁻¹ ^ 5)) := by
    change (@Units.val A (ringMonoid A) hjs.unit⁻¹) ^ 5 = _
    rw [hinv_eq (v j) hj hjs, mul_pow]
    rfl
  rw [hprod, hscale, hi_inv, hj_inv, smul_smul]
  congr 1
  have hss : s * (@Units.val A (ringMonoid A) hs.unit⁻¹) = 1 := isRingUnit_mul_inv hs
  have hcancel : s ^ 6 * (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 5 *
      (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 5 * s ^ 4 = 1 := by
    calc
      s ^ 6 * (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 5 *
          (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 5 * s ^ 4 =
        (s * (@Units.val A (ringMonoid A) hs.unit⁻¹)) ^ 10 := by ring
      _ = 1 := by rw [hss, one_pow]
  change algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * ((∏ r : Fin 6, v r ^ e r) * s ^ 6) *
      ((@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) * (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 5) *
      ((@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5)) * (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 5) *
      s ^ 4 = _
  calc
    algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * ((∏ r : Fin 6, v r ^ e r) * s ^ 6) *
        ((@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) * (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 5) *
        ((@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5)) * (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 5) *
        s ^ 4 =
      (algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * (∏ r : Fin 6, v r ^ e r) *
        (@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) *
        (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5))) *
      (s ^ 6 * (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 5 *
        (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 5 * s ^ 4) := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- Scaling invariance of `fermatPhiExpr` under rescaling all 6 coordinates by a unit. -/
theorem fermatPhi_rescaled {p : ℕ} [Fact p.Prime] (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A] (v : Fin 6 → A) (j : Fin 6)
    (hj : IsRingUnit (v j)) (s : A) (hs : IsRingUnit s) (hjs : IsRingUnit (v j * s)) :
    fermatPhiExpr p e (fun r ↦ v r * s) j hjs = fermatPhiExpr p e v j hj := by
  unfold fermatPhiExpr
  have hprod : ∏ r : Fin 6, (v r * s) ^ e r = (∏ r : Fin 6, v r ^ e r) * s ^ 6 := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  have hscale : fermatOmega4 p (fun r ↦ v r * s) j = s ^ 5 • fermatOmega4 p v j := by
    simpa only [mul_comm] using fermatOmega4_scale p s v j
  have hinv : (@Units.val A (ringMonoid A) hjs.unit⁻¹) =
      (@Units.val A (ringMonoid A) hj.unit⁻¹) * (@Units.val A (ringMonoid A) hs.unit⁻¹) := by
    let ij := @Units.val A (ringMonoid A) hj.unit⁻¹
    let is_ := @Units.val A (ringMonoid A) hs.unit⁻¹
    let ijs := @Units.val A (ringMonoid A) hjs.unit⁻¹
    have h1 : (v j * s) * (ij * is_) = 1 := by
      calc
        (v j * s) * (ij * is_) = (v j * ij) * (s * is_) := by ring
        _ = 1 := by rw [isRingUnit_mul_inv hj, isRingUnit_mul_inv hs, mul_one]
    calc
      ijs = ijs * ((v j * s) * (ij * is_)) := by rw [h1, mul_one]
      _ = (ijs * (v j * s)) * (ij * is_) := (mul_assoc _ _ _).symm
      _ = ij * is_ := by rw [isRingUnit_inv_mul hjs, one_mul]
  have hj_inv : (@Units.val A (ringMonoid A) (hjs.unit⁻¹ ^ 11)) =
      (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 11)) *
        (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 11 := by
    change (@Units.val A (ringMonoid A) hjs.unit⁻¹) ^ 11 = _
    rw [hinv, mul_pow]
    rfl
  rw [hprod, hscale, hj_inv, smul_smul]
  congr 1
  have hss : s * (@Units.val A (ringMonoid A) hs.unit⁻¹) = 1 := isRingUnit_mul_inv hs
  have hcancel : s ^ 6 * (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 11 * s ^ 5 = 1 := by
    calc
      s ^ 6 * (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 11 * s ^ 5 =
        (s * (@Units.val A (ringMonoid A) hs.unit⁻¹)) ^ 11 := by ring
      _ = 1 := by rw [hss, one_pow]
  calc
    algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * algebraMap (ZMod p) A ((e j : ZMod p) - 5) *
        ((∏ r : Fin 6, v r ^ e r) * s ^ 6) *
        ((@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 11)) *
          (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 11) * s ^ 5 =
      (algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * algebraMap (ZMod p) A ((e j : ZMod p) - 5) *
        (∏ r : Fin 6, v r ^ e r) * (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 11))) *
      (s ^ 6 * (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ 11 * s ^ 5) := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- Helper: mapping `u⁻¹ ^ k` along a ring homomorphism gives `(f u)⁻¹ ^ k`. -/
theorem map_ringUnit_inv_pow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {x : R} (hx : IsRingUnit x) (hfx : IsRingUnit (f x)) (k : ℕ) :
    f (@Units.val R (ringMonoid R) (hx.unit⁻¹ ^ k)) =
      @Units.val S (ringMonoid S) (hfx.unit⁻¹ ^ k) := by
  have h1 : f (@Units.val R (ringMonoid R) hx.unit⁻¹) = @Units.val S (ringMonoid S) hfx.unit⁻¹ := by
    have hm : f x * f (@Units.val R (ringMonoid R) hx.unit⁻¹) = 1 := by
      rw [← map_mul, isRingUnit_mul_inv hx, map_one]
    calc
      f (@Units.val R (ringMonoid R) hx.unit⁻¹)
          = (@Units.val S (ringMonoid S) hfx.unit⁻¹ * f x) *
              f (@Units.val R (ringMonoid R) hx.unit⁻¹) := by
              rw [isRingUnit_inv_mul hfx, one_mul]
      _ = @Units.val S (ringMonoid S) hfx.unit⁻¹ *
            (f x * f (@Units.val R (ringMonoid R) hx.unit⁻¹)) := mul_assoc _ _ _
      _ = @Units.val S (ringMonoid S) hfx.unit⁻¹ := by rw [hm, mul_one]
  change f ((@Units.val R (ringMonoid R) hx.unit⁻¹) ^ k) =
    (@Units.val S (ringMonoid S) hfx.unit⁻¹) ^ k
  rw [map_pow, h1]

theorem map_ringUnit_inv_pow_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {x : R} {y : S} (hx : IsRingUnit x) (hy : IsRingUnit y) (hxy : f x = y) (k : ℕ) :
    f (@Units.val R (ringMonoid R) (hx.unit⁻¹ ^ k)) =
      @Units.val S (ringMonoid S) (hy.unit⁻¹ ^ k) :=
  (map_ringUnit_inv_pow f hx (hxy.symm ▸ hy) k).trans
    (ringUnit_inv_pow_congr (hxy.symm ▸ hy) hy hxy k)

theorem map_ringUnit_inv_pow_algHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    {x : R} {y : S} (hx : IsRingUnit x) (hy : IsRingUnit y) (hxy : f x = y) (k : ℕ) :
    f (@Units.val R (ringMonoid R) (hx.unit⁻¹ ^ k)) =
      @Units.val S (ringMonoid S) (hy.unit⁻¹ ^ k) :=
  map_ringUnit_inv_pow_eq f.toRingHom hx hy hxy k

/-- Generic naturality of `fermatGammaExpr` along an algebra map matching coordinates. -/
theorem fermatGammaExpr_map {p : ℕ} [Fact p.Prime] (e : Fin 6 → ℕ)
    {A B : Type} [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (f : A →ₐ[ZMod p] B) (v : Fin 6 → A) (w : Fin 6 → B) (hf : ∀ r, f (v r) = w r)
    (i j : Fin 6) (hi : IsRingUnit (v i)) (hj : IsRingUnit (v j))
    (hwi : IsRingUnit (w i)) (hwj : IsRingUnit (w j)) :
    deRhamMap f 3 (fermatGammaExpr p e v i j hi hj) = fermatGammaExpr p e w i j hwi hwj := by
  unfold fermatGammaExpr
  rw [deRhamMap_smul, fermatOmega3_natural, map_mul, map_mul, map_mul, AlgHom.commutes, map_prod]
  have hfn : f ∘ v = w := funext hf
  have hp : ∏ r : Fin 6, f (v r ^ e r) = ∏ r : Fin 6, w r ^ e r :=
    Finset.prod_congr rfl fun r _ ↦ by rw [map_pow, hf]
  rw [hfn, hp, map_ringUnit_inv_pow_algHom f hi hwi (hf i) 5,
    map_ringUnit_inv_pow_algHom f hj hwj (hf j) 5]

/-- Generic naturality of `fermatGammaExpr` under a rescaled coordinate map `f (v r) = w r * s`. -/
theorem fermatGammaExpr_map_rescaled {p : ℕ} [Fact p.Prime] (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    {A B : Type} [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (f : A →ₐ[ZMod p] B) (v : Fin 6 → A) (w : Fin 6 → B) (s : B) (hs : IsRingUnit s)
    (hf : ∀ r, f (v r) = w r * s)
    (i j : Fin 6) (hi : IsRingUnit (v i)) (hj : IsRingUnit (v j))
    (hwi : IsRingUnit (w i)) (hwj : IsRingUnit (w j)) :
    deRhamMap f 3 (fermatGammaExpr p e v i j hi hj) = fermatGammaExpr p e w i j hwi hwj :=
  (fermatGammaExpr_map e f v (fun r ↦ w r * s) hf i j hi hj
    (isRingUnit_mul hwi hs) (isRingUnit_mul hwj hs)).trans
    (fermatGamma_rescaled (p := p) e hsum w i j hwi hwj s hs
      (isRingUnit_mul hwi hs) (isRingUnit_mul hwj hs))

/-- Generic antisymmetry of `fermatGammaExpr`. -/
theorem fermatGammaExpr_swap {p : ℕ} [Fact p.Prime] (e : Fin 6 → ℕ)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (i j : Fin 6) (hi : IsRingUnit (v i)) (hj : IsRingUnit (v j)) :
    fermatGammaExpr p e v j i hj hi = -fermatGammaExpr p e v i j hi hj := by
  unfold fermatGammaExpr
  rw [fermatOmega3_swap, smul_neg]
  congr 2
  ring

/-- Generic Čech cocycle identity for `fermatGammaExpr` on any Fermat algebra. -/
theorem fermatGammaExpr_cocycle {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (hsum_v : ∑ r : Fin 6, v r ^ 6 = 0) (e : Fin 6 → ℕ)
    (i j k : Fin 6) (hi : IsRingUnit (v i)) (hj : IsRingUnit (v j)) (hk : IsRingUnit (v k)) :
    fermatGammaExpr p e v j k hj hk - fermatGammaExpr p e v i k hi hk +
      fermatGammaExpr p e v i j hi hj = 0 := by
  unfold fermatGammaExpr
  let c0 := algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * (∏ r : Fin 6, v r ^ e r) *
      (@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) *
      (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5)) *
      (@Units.val A (ringMonoid A) (hk.unit⁻¹ ^ 5))
  have h1 : (algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * (∏ r : Fin 6, v r ^ e r) *
        (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5)) *
        (@Units.val A (ringMonoid A) (hk.unit⁻¹ ^ 5))) • fermatOmega3 p v j k =
      c0 • (v i ^ 5 • fermatOmega3 p v j k) := by
    rw [smul_smul]; congr 1
    have hmul : (@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) * v i ^ 5 = 1 := by
      change (@Units.val A (ringMonoid A) hi.unit⁻¹) ^ 5 * v i ^ 5 = 1
      rw [← mul_pow, isRingUnit_inv_mul hi, one_pow]
    calc
      algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * (∏ r : Fin 6, v r ^ e r) *
          (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5)) *
          (@Units.val A (ringMonoid A) (hk.unit⁻¹ ^ 5)) =
        algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * (∏ r : Fin 6, v r ^ e r) *
          (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5)) *
          (@Units.val A (ringMonoid A) (hk.unit⁻¹ ^ 5)) *
          ((@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) * v i ^ 5) := by rw [hmul, mul_one]
      _ = c0 * v i ^ 5 := by simp only [c0]; ring
  have h2 : (algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * (∏ r : Fin 6, v r ^ e r) *
        (@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) *
        (@Units.val A (ringMonoid A) (hk.unit⁻¹ ^ 5))) • fermatOmega3 p v i k =
      c0 • (v j ^ 5 • fermatOmega3 p v i k) := by
    rw [smul_smul]; congr 1
    have hmul : (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5)) * v j ^ 5 = 1 := by
      change (@Units.val A (ringMonoid A) hj.unit⁻¹) ^ 5 * v j ^ 5 = 1
      rw [← mul_pow, isRingUnit_inv_mul hj, one_pow]
    calc
      algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * (∏ r : Fin 6, v r ^ e r) *
          (@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) *
          (@Units.val A (ringMonoid A) (hk.unit⁻¹ ^ 5)) =
        algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * (∏ r : Fin 6, v r ^ e r) *
          (@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) *
          (@Units.val A (ringMonoid A) (hk.unit⁻¹ ^ 5)) *
          ((@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5)) * v j ^ 5) := by rw [hmul, mul_one]
      _ = c0 * v j ^ 5 := by simp only [c0]; ring
  have h3 : (algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * (∏ r : Fin 6, v r ^ e r) *
        (@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) *
        (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5))) • fermatOmega3 p v i j =
      c0 • (v k ^ 5 • fermatOmega3 p v i j) := by
    rw [smul_smul]; congr 1
    have hmul : (@Units.val A (ringMonoid A) (hk.unit⁻¹ ^ 5)) * v k ^ 5 = 1 := by
      change (@Units.val A (ringMonoid A) hk.unit⁻¹) ^ 5 * v k ^ 5 = 1
      rw [← mul_pow, isRingUnit_inv_mul hk, one_pow]
    calc
      algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * (∏ r : Fin 6, v r ^ e r) *
          (@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) *
          (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5)) =
        algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * (∏ r : Fin 6, v r ^ e r) *
          (@Units.val A (ringMonoid A) (hi.unit⁻¹ ^ 5)) *
          (@Units.val A (ringMonoid A) (hj.unit⁻¹ ^ 5)) *
          ((@Units.val A (ringMonoid A) (hk.unit⁻¹ ^ 5)) * v k ^ 5) := by rw [hmul, mul_one]
      _ = c0 * v k ^ 5 := by simp only [c0]; ring
  have hcoc := congrArg (c0 • ·) (fermatOmega3_fermat_cocycle hq v hsum_v i j k)
  rw [smul_add, smul_sub, smul_zero] at hcoc
  rw [h1, h2, h3]
  exact hcoc

/-- Generic naturality of `fermatPhiExpr` along an algebra map matching coordinates. -/
theorem fermatPhiExpr_map {p : ℕ} [Fact p.Prime] (e : Fin 6 → ℕ)
    {A B : Type} [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (f : A →ₐ[ZMod p] B) (v : Fin 6 → A) (w : Fin 6 → B) (hf : ∀ r, f (v r) = w r)
    (j : Fin 6) (hj : IsRingUnit (v j)) (hwj : IsRingUnit (w j)) :
    deRhamMap f 4 (fermatPhiExpr p e v j hj) = fermatPhiExpr p e w j hwj := by
  unfold fermatPhiExpr
  rw [deRhamMap_smul, fermatOmega4_natural, map_mul, map_mul, map_mul, AlgHom.commutes,
    AlgHom.commutes, map_prod]
  have hfn : f ∘ v = w := funext hf
  have hp : ∏ r : Fin 6, f (v r ^ e r) = ∏ r : Fin 6, w r ^ e r :=
    Finset.prod_congr rfl fun r _ ↦ by rw [map_pow, hf]
  rw [hfn, hp, map_ringUnit_inv_pow_algHom f hj hwj (hf j) 11]

/-- Generic naturality of `fermatPhiExpr` under a rescaled coordinate map `f (v r) = w r * s`. -/
theorem fermatPhiExpr_map_rescaled {p : ℕ} [Fact p.Prime] (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    {A B : Type} [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (f : A →ₐ[ZMod p] B) (v : Fin 6 → A) (w : Fin 6 → B) (s : B) (hs : IsRingUnit s)
    (hf : ∀ r, f (v r) = w r * s)
    (j : Fin 6) (hj : IsRingUnit (v j)) (hwj : IsRingUnit (w j)) :
    deRhamMap f 4 (fermatPhiExpr p e v j hj) = fermatPhiExpr p e w j hwj :=
  (fermatPhiExpr_map e f v (fun r ↦ w r * s) hf j hj (isRingUnit_mul hwj hs)).trans
    (fermatPhi_rescaled (p := p) e hsum w j hwj s hs (isRingUnit_mul hwj hs))

/-- Generic exterior derivative of `fermatGammaExpr` on any Fermat algebra (for all `i, j`). -/
theorem fermatGammaExpr_diff {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (hsum_v : ∑ r : Fin 6, v r ^ 6 = 0)
    (e : Fin 6 → ℕ) (hsum_e : ∑ r : Fin 6, e r = 6)
    (i j : Fin 6) (hi : IsRingUnit (v i)) (hj : IsRingUnit (v j)) :
    deRhamDiff (ZMod p) A 3 (fermatGammaExpr p e v i j hi hj) =
      fermatPhiExpr p e v j hj - fermatPhiExpr p e v i hi := by
  by_cases hij : i = j
  · subst hij
    rw [fermatGammaExpr_same_i p e v rfl hi hj, map_zero, sub_self]
  · exact fermatGamma_diff_general hq v hsum_v e hsum_e hij hi hj

/-- Antisymmetry of `fermatGamma` under swapping the two overlapping charts. -/
theorem fermatGamma_swap {p : ℕ} [Fact p.Prime] (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6)
    (ia jb : FermatChartIndex) :
    deRhamMap (fermatOverlapSwap p ia jb).toAlgHom 3 (fermatGamma p e jb ia) =
      -fermatGamma p e ia jb := by
  let s := @Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p ia jb).unit⁻¹
  have hs : IsRingUnit s := isRingUnit_inv_val (fermatOverlapVar_isUnit_b p ia jb)
  have hf (r : Fin 6) : (fermatOverlapSwap p ia jb).toAlgHom (fermatOverlapVar p jb ia r) =
      fermatOverlapVar p ia jb r * s := by
    change fermatOverlapSwapHom p ia jb (fermatOverlapResLeft p jb ia (fermatChartVariable p jb r)) = _
    rw [← AlgHom.comp_apply, fermatOverlapSwapHom_resLeft, fermatOverlapResRight_variable]
  exact (fermatGammaExpr_map_rescaled e hsum (fermatOverlapSwap p ia jb).toAlgHom
      (fermatOverlapVar p jb ia) (fermatOverlapVar p ia jb) s hs hf jb.val.1 ia.val.1
      (fermatOverlapVar_isUnit_i p jb ia) (fermatOverlapVar_isUnit_j p jb ia)
      (fermatOverlapVar_isUnit_j p ia jb) (fermatOverlapVar_isUnit_i p ia jb)).trans
    (fermatGammaExpr_swap e (fermatOverlapVar p ia jb) ia.val.1 jb.val.1
      (fermatOverlapVar_isUnit_i p ia jb) (fermatOverlapVar_isUnit_j p ia jb))

/-- `fermatGamma` is a Čech 1-cocycle on every triple overlap `V_{ia} ∩ V_{jb} ∩ V_{kc}`. -/
theorem fermatGamma_cech_closed {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (ia jb kc : FermatChartIndex) :
    deRhamMap (fermatTripleRes12 p ia jb kc) 3 (fermatGamma p e jb kc) -
      deRhamMap (fermatTripleRes02 p ia jb kc) 3 (fermatGamma p e ia kc) +
      deRhamMap (fermatTripleRes01 p ia jb kc) 3 (fermatGamma p e ia jb) = 0 := by
  let v := fermatTripleVar p ia jb kc
  have hsum_v : ∑ r : Fin 6, v r ^ 6 = 0 := by
    simpa only [v, fermatTripleVar, map_sum, map_pow, map_zero] using
      congrArg (fermatTripleRes0 p ia jb kc) (fermatChart_sum_sixth_powers p ia)
  have h01_var (r : Fin 6) : fermatTripleRes01 p ia jb kc (fermatOverlapVar p ia jb r) = v r :=
    AlgHom.congr_fun (fermatTripleRes01_resLeft p ia jb kc) (fermatChartVariable p ia r)
  have h02_var (r : Fin 6) : fermatTripleRes02 p ia jb kc (fermatOverlapVar p ia kc r) = v r :=
    AlgHom.congr_fun (fermatTripleRes02_resLeft p ia jb kc) (fermatChartVariable p ia r)
  have hi : IsRingUnit (v ia.val.1) :=
    h01_var ia.val.1 ▸ isRingUnit_map (fermatTripleRes01 p ia jb kc).toRingHom
      (fermatOverlapVar_isUnit_i p ia jb)
  have hj : IsRingUnit (v jb.val.1) :=
    isRingUnit_of_mul_left (by
      simpa only [v, fermatTripleVar, map_mul] using fermatTripleVar_isUnit_jb p ia jb kc)
  have hk : IsRingUnit (v kc.val.1) :=
    isRingUnit_of_mul_left (by
      simpa only [v, fermatTripleVar, map_mul] using fermatTripleVar_isUnit_kc p ia jb kc)
  let s := fermatTripleRes01 p ia jb kc
    (@Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p ia jb).unit⁻¹)
  have hs : IsRingUnit s :=
    isRingUnit_map (fermatTripleRes01 p ia jb kc).toRingHom (isRingUnit_inv_val _)
  have h12_var (r : Fin 6) : fermatTripleRes12 p ia jb kc (fermatOverlapVar p jb kc r) = v r * s := by
    change ((fermatTripleRes12 p ia jb kc).comp (fermatOverlapResLeft p jb kc))
      (fermatChartVariable p jb r) = _
    rw [fermatTripleRes12_resLeft, AlgHom.comp_apply, fermatOverlapResRight_variable,
      map_mul, h01_var]
  have h01 := fermatGammaExpr_map e (fermatTripleRes01 p ia jb kc)
    (fermatOverlapVar p ia jb) v h01_var ia.val.1 jb.val.1
    (fermatOverlapVar_isUnit_i p ia jb) (fermatOverlapVar_isUnit_j p ia jb) hi hj
  have h02 := fermatGammaExpr_map e (fermatTripleRes02 p ia jb kc)
    (fermatOverlapVar p ia kc) v h02_var ia.val.1 kc.val.1
    (fermatOverlapVar_isUnit_i p ia kc) (fermatOverlapVar_isUnit_j p ia kc) hi hk
  have h12 := fermatGammaExpr_map_rescaled e hsum (fermatTripleRes12 p ia jb kc)
    (fermatOverlapVar p jb kc) v s hs h12_var jb.val.1 kc.val.1
    (fermatOverlapVar_isUnit_i p jb kc) (fermatOverlapVar_isUnit_j p jb kc) hj hk
  exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) h12 h02) h01).trans
    (fermatGammaExpr_cocycle hq v hsum_v e ia.val.1 jb.val.1 kc.val.1 hi hj hk)

/-- Exterior derivative of `fermatGamma` equals the Čech coboundary of `fermatPhi`. -/
theorem fermatGamma_diff {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (ia jb : FermatChartIndex) :
    deRhamDiff (ZMod p) (fermatOverlapRing p ia jb) 3 (fermatGamma p e ia jb) =
      deRhamMap (fermatOverlapResRight p ia jb) 4 (fermatPhi p e jb) -
        deRhamMap (fermatOverlapResLeft p ia jb) 4 (fermatPhi p e ia) := by
  let v := fermatOverlapVar p ia jb
  have hL : deRhamMap (fermatOverlapResLeft p ia jb) 4 (fermatPhi p e ia) =
      fermatPhiExpr p e v ia.val.1 (fermatOverlapVar_isUnit_i p ia jb) :=
    (congrArg (deRhamMap (fermatOverlapResLeft p ia jb) 4) (fermatPhi_eq_phiExpr e ia)).trans
      (fermatPhiExpr_map e (fermatOverlapResLeft p ia jb) (fermatChartVariable p ia) v
        (fun _ ↦ rfl) ia.val.1
        (fermatChartVariable_isUnit_i p ia)
        (fermatOverlapVar_isUnit_i p ia jb))
  let s := @Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p ia jb).unit⁻¹
  have hs : IsRingUnit s := isRingUnit_inv_val (fermatOverlapVar_isUnit_b p ia jb)
  have hR : deRhamMap (fermatOverlapResRight p ia jb) 4 (fermatPhi p e jb) =
      fermatPhiExpr p e v jb.val.1 (fermatOverlapVar_isUnit_j p ia jb) :=
    (congrArg (deRhamMap (fermatOverlapResRight p ia jb) 4) (fermatPhi_eq_phiExpr e jb)).trans
      (fermatPhiExpr_map_rescaled e hsum (fermatOverlapResRight p ia jb) (fermatChartVariable p jb) v
        s hs (fermatOverlapResRight_variable p ia jb) jb.val.1
        (fermatChartVariable_isUnit_i p jb)
        (fermatOverlapVar_isUnit_j p ia jb))
  exact (fermatGammaExpr_diff hq v (fermatOverlapVar_sum_sixth_powers p ia jb) e hsum
      ia.val.1 jb.val.1 (fermatOverlapVar_isUnit_i p ia jb) (fermatOverlapVar_isUnit_j p ia jb)).trans
    (congrArg₂ (· - ·) hR.symm hL.symm)

/-- The closed 3-form lift `β_{ia, jb} = γ_{ia, jb} - (resRight ξ_{jb} - resLeft ξ_{ia})`. -/
def fermatBeta {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (ia jb : FermatChartIndex) :
    deRhamModule (ZMod p) (fermatOverlapRing p ia jb) 3 :=
  fermatGamma p e ia jb -
    (deRhamMap (fermatOverlapResRight p ia jb) 3 (fermatXi hq e jb) -
      deRhamMap (fermatOverlapResLeft p ia jb) 3 (fermatXi hq e ia))

private theorem linearMap_sub_sub {R M N : Type*} [Semiring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) (a b c : M) :
    f (a - (b - c)) = f a - (f b - f c) := by
  rw [map_sub, map_sub]

/-- `fermatBeta` is a Čech 1-cocycle on every triple overlap `V_{ia} ∩ V_{jb} ∩ V_{kc}`. -/
theorem fermatBeta_cech_closed {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (ia jb kc : FermatChartIndex) :
    deRhamMap (fermatTripleRes12 p ia jb kc) 3 (fermatBeta hq e jb kc) -
      deRhamMap (fermatTripleRes02 p ia jb kc) 3 (fermatBeta hq e ia kc) +
      deRhamMap (fermatTripleRes01 p ia jb kc) 3 (fermatBeta hq e ia jb) = 0 := by
  have hcomp_apply : ∀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
      [Algebra (ZMod p) A] [Algebra (ZMod p) B] [Algebra (ZMod p) C]
      (f : A →ₐ[ZMod p] B) (g : B →ₐ[ZMod p] C) (ω : deRhamModule (ZMod p) A 3),
      deRhamMap g 3 (deRhamMap f 3 ω) = deRhamMap (g.comp f) 3 ω := by
    intro A B C _ _ _ _ _ _ f g ω
    exact (LinearMap.congr_fun (deRhamMap_comp g f 3) ω).symm
  have h12 : deRhamMap (fermatTripleRes12 p ia jb kc) 3 (fermatBeta hq e jb kc) =
      deRhamMap (fermatTripleRes12 p ia jb kc) 3 (fermatGamma p e jb kc) -
        (deRhamMap ((fermatTripleRes02 p ia jb kc).comp (fermatOverlapResRight p ia kc)) 3 (fermatXi hq e kc) -
          deRhamMap ((fermatTripleRes01 p ia jb kc).comp (fermatOverlapResRight p ia jb)) 3 (fermatXi hq e jb)) :=
    (linearMap_sub_sub (deRhamMap (fermatTripleRes12 p ia jb kc) 3) _ _ _).trans
      (congrArg₂ (· - ·) rfl (congrArg₂ (· - ·)
        ((hcomp_apply _ _ _).trans (congrArg (fun φ ↦ deRhamMap φ 3 (fermatXi hq e kc))
          (fermatTripleRes12_resRight p ia jb kc)))
        ((hcomp_apply _ _ _).trans (congrArg (fun φ ↦ deRhamMap φ 3 (fermatXi hq e jb))
          (fermatTripleRes12_resLeft p ia jb kc)))))
  have h02 : deRhamMap (fermatTripleRes02 p ia jb kc) 3 (fermatBeta hq e ia kc) =
      deRhamMap (fermatTripleRes02 p ia jb kc) 3 (fermatGamma p e ia kc) -
        (deRhamMap ((fermatTripleRes02 p ia jb kc).comp (fermatOverlapResRight p ia kc)) 3 (fermatXi hq e kc) -
          deRhamMap (fermatTripleRes0 p ia jb kc) 3 (fermatXi hq e ia)) :=
    (linearMap_sub_sub (deRhamMap (fermatTripleRes02 p ia jb kc) 3) _ _ _).trans
      (congrArg₂ (· - ·) rfl (congrArg₂ (· - ·)
        (hcomp_apply _ _ _)
        ((hcomp_apply _ _ _).trans (congrArg (fun φ ↦ deRhamMap φ 3 (fermatXi hq e ia))
          (fermatTripleRes02_resLeft p ia jb kc)))))
  have h01 : deRhamMap (fermatTripleRes01 p ia jb kc) 3 (fermatBeta hq e ia jb) =
      deRhamMap (fermatTripleRes01 p ia jb kc) 3 (fermatGamma p e ia jb) -
        (deRhamMap ((fermatTripleRes01 p ia jb kc).comp (fermatOverlapResRight p ia jb)) 3 (fermatXi hq e jb) -
          deRhamMap (fermatTripleRes0 p ia jb kc) 3 (fermatXi hq e ia)) :=
    (linearMap_sub_sub (deRhamMap (fermatTripleRes01 p ia jb kc) 3) _ _ _).trans
      (congrArg₂ (· - ·) rfl (congrArg₂ (· - ·)
        (hcomp_apply _ _ _)
        ((hcomp_apply _ _ _).trans (congrArg (fun φ ↦ deRhamMap φ 3 (fermatXi hq e ia))
          (fermatTripleRes01_resLeft p ia jb kc)))))
  have halg : ∀ {M : Type} [AddCommGroup M] (g12 g02 g01 x0 x1 x2 : M),
      (g12 - (x2 - x1)) - (g02 - (x2 - x0)) + (g01 - (x1 - x0)) = g12 - g02 + g01 :=
    fun _ _ _ _ _ _ ↦ by abel
  exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) h12 h02) h01).trans
    ((halg _ _ _ _ _ _).trans (fermatGamma_cech_closed hq e hsum ia jb kc))

/-- `fermatBeta` is de Rham closed on every pairwise overlap `V_{ia} ∩ V_{jb}`. -/
theorem fermatBeta_deRham_closed {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4) (ia jb : FermatChartIndex) :
    deRhamDiff (ZMod p) (fermatOverlapRing p ia jb) 3 (fermatBeta hq e ia jb) = 0 := by
  have h1 := linearMap_sub_sub (deRhamDiff (ZMod p) (fermatOverlapRing p ia jb) 3)
    (fermatGamma p e ia jb)
    (deRhamMap (fermatOverlapResRight p ia jb) 3 (fermatXi hq e jb))
    (deRhamMap (fermatOverlapResLeft p ia jb) 3 (fermatXi hq e ia))
  have hR : deRhamDiff (ZMod p) (fermatOverlapRing p ia jb) 3
        (deRhamMap (fermatOverlapResRight p ia jb) 3 (fermatXi hq e jb)) =
      deRhamMap (fermatOverlapResRight p ia jb) 4 (fermatPhi p e jb) :=
    (deRhamMap_diff (fermatOverlapResRight p ia jb) 3 (fermatXi hq e jb)).symm.trans
      (congrArg (deRhamMap (fermatOverlapResRight p ia jb) 4) (fermatXi_diff hq e hsum he jb))
  have hL : deRhamDiff (ZMod p) (fermatOverlapRing p ia jb) 3
        (deRhamMap (fermatOverlapResLeft p ia jb) 3 (fermatXi hq e ia)) =
      deRhamMap (fermatOverlapResLeft p ia jb) 4 (fermatPhi p e ia) :=
    (deRhamMap_diff (fermatOverlapResLeft p ia jb) 3 (fermatXi hq e ia)).symm.trans
      (congrArg (deRhamMap (fermatOverlapResLeft p ia jb) 4) (fermatXi_diff hq e hsum he ia))
  exact h1.trans ((congrArg₂ (· - ·) (fermatGamma_diff hq e hsum ia jb)
    (congrArg₂ (· - ·) hR hL)).trans (sub_self _))

/-- `fermatBeta` packaged as a cycle in the Frobenius-linear de Rham complex. -/
def fermatBetaClosed {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4) (ia jb : FermatChartIndex) :
    (deRhamFrobComplex (ZMod p) p (fermatOverlapRing p ia jb)).cycles (Int.ofNat 3) :=
  ⟨fermatBeta hq e ia jb, fermatBeta_deRham_closed hq e hsum he ia jb⟩

/-- The Frobenius-twisted Griffiths 1-cocycle `γ_{ia, jb}^{(1)}` on `FrobTwist (ZMod p) p (V_{ia} ∩ V_{jb})`. -/
def fermatGammaTwist (p : ℕ) [Fact p.Prime] (e : Fin 6 → ℕ) (ia jb : FermatChartIndex) :
    deRhamModule (ZMod p) (FrobTwist (ZMod p) p (fermatOverlapRing p ia jb)) 3 :=
  deRhamMap (fermatFrobTwistEquiv p (fermatOverlapRing p ia jb)).toAlgHom 3 (fermatGamma p e ia jb)

/-! ## Section 4: Global 30-Open Fermat Cartier Identity -/

/-! ### Section 4A: Vanishing of Cartier on the Polynomial Integration Homotopy -/

theorem polyCartier_comp_polyCartierHomotopyMonomial
    {R : Type*} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
    (n r : ℕ) (S : Set.powersetCard (Fin n) (r + 1)) (d : Fin n →₀ ℕ) :
    polyCartier R p n r (polyCartierHomotopyMonomial R p n r S d) = 0 := by
  classical
  unfold polyCartierHomotopyMonomial
  dsimp only
  split_ifs with hb hi
  · set i := (polyCartierNonzeroWeights p S.val d).min' hb
    have himem : (d i + 1) % p ≠ 0 := by
      have h1 := (Finset.mem_filter.mp (Finset.min'_mem _ hb)).2
      change (d i + if i ∈ S.val then 1 else 0) % p ≠ 0 at h1
      rwa [ite_eq_left hi] at h1
    change polyFormMap R n r (fun T ↦ polyCoefficientCartier R p T.val)
      (MvPolynomial.monomial (d + Finsupp.single i 1) _ • polyFormBasis R n r _) = 0
    rw [polyFormMap_smul_basis, polyCoefficientCartier_monomial]
    have hnot : ¬ polyCartierDigits p (S.val.erase i) (d + Finsupp.single i 1) := by
      intro hdig
      have hdi := hdig i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and, ↓reduceIte] at hdi
      exact himem hdi
    rw [ite_eq_right hnot, zero_smul]
  · exact map_zero _
  · exact map_zero _

theorem polyCartier_comp_polyCartierHomotopy
    {R : Type*} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
    (n r : ℕ) (ω : deRhamModule R (MvPolynomial (Fin n) R) (r + 1)) :
    polyCartier R p n r (polyCartierHomotopy R p n r ω) = 0 := by
  obtain ⟨x, rfl⟩ := (polyFormBasis R n (r + 1)).repr.symm.surjective ω
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single S f =>
    rw [Module.Basis.repr_symm_single]
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg => simp only [add_smul, map_add, hf, hg, add_zero]
    | monomial d a =>
      rw [polyCartierHomotopy_monomial_smul_basis, map_smul,
        polyCartier_comp_polyCartierHomotopyMonomial, smul_zero]

theorem etaleCartierCoefficients_comp_etaleCartierHomotopy
    {R : Type} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
    {B : Type} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ]
    (r : ℕ) (ω : deRhamModule R B (r + 1)) :
    etaleCartierCoefficients R p n φ r (etaleCartierHomotopy R p n φ r ω) = 0 := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  obtain ⟨x, rfl⟩ := (etaleFormFrobBaseChange R p n φ (r + 1)).surjective ω
  rw [etaleCartierHomotopy_baseChange, etaleCartierCoefficients_baseChange]
  induction x using TensorProduct.inductionOn with
  | tmul c η =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    have h0 : polyCartierFrob R p n r (polyCartierFrobHomotopy R p n r η) = 0 := by
      change polynomialTwistFormEquiv R p n r
        (polyCartier R p n r (polyCartierHomotopy R p n r η)) = 0
      rw [polyCartier_comp_polyCartierHomotopy, map_zero]
    rw [h0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem etaleCartierCoordinateMap_comp_etaleCartierHomotopy
    {R : Type} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
    {B : Type} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ]
    (r : ℕ) (ω : deRhamModule R B (r + 1)) :
    etaleCartierCoordinateMap R p n φ r (etaleCartierHomotopy R p n φ r ω) = 0 := by
  change etaleCartierSourceMap R p n φ r
    (etaleCartierCoefficients R p n φ r (etaleCartierHomotopy R p n φ r ω)) = 0
  rw [etaleCartierCoefficients_comp_etaleCartierHomotopy, map_zero]

/-- On every Fermat chart `V_{i,a}`, the coordinate Cartier operator kills `fermatXi`. -/
theorem fermatXi_coordinateCartier_zero {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (ia : FermatChartIndex) :
    letI := fermatChart_hasEtaleFrobSquare hq ia
    etaleCartierCoordinateMap (ZMod p) p 4 (fermatChartCoordinates p ia) 3
      (fermatXi hq e ia) = 0 := by
  unfold fermatXi
  have hsq := fermatChart_hasEtaleFrobSquare hq ia
  exact @etaleCartierCoordinateMap_comp_etaleCartierHomotopy (ZMod p) _ p _ _
    (fermatChartRing p ia) _ _ 4 (fermatChartCoordinates p ia) hsq 3 (fermatPhi p e ia)

/-! ### Section 4B: Global Ordered Primitives `fermatOrderedXi` on `U_k = D_+(x_k)` -/

/-- The Cartier threshold `b_s = (e_s + 1) q` for coordinate `s`. -/
def fermatB (q : ℕ) (e : Fin 6 → ℕ) (s : Fin 6) : ℕ := (e s + 1) * q

/-- The multinomial degree `N_k = q (5 - e_k) - 1 = p - 2 - b_k`. -/
def fermatN (q : ℕ) (e : Fin 6 → ℕ) (k : Fin 6) : ℕ := q * (5 - e k) - 1

theorem fermatN_add_one {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (he : ∀ r, e r ≤ 4) (k : Fin 6) :
    fermatN q e k + 1 = q * (5 - e k) := by
  have hqpos := quotient_pos hq
  have hk := he k
  have hge : 1 ≤ q * (5 - e k) := by
    have : 1 ≤ 5 - e k := by omega
    nlinarith
  exact Nat.sub_add_cancel hge

theorem fermatN_add_fermatB {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (he : ∀ r, e r ≤ 4) (k : Fin 6) :
    fermatN q e k + fermatB q e k = p - 2 := by
  have h1 := fermatN_add_one hq e he k
  have hk := he k
  have hqpos := quotient_pos hq
  have hsub : 5 - e k + e k = 5 := Nat.sub_add_cancel (by omega)
  have hsum_q : q * (5 - e k) + (e k + 1) * q = 6 * q := by nlinarith
  unfold fermatB
  omega

theorem fermatN_lt_prime {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (he : ∀ r, e r ≤ 4) (k : Fin 6) :
    fermatN q e k < p := by
  have h := fermatN_add_fermatB hq e he k
  have hp := (Fact.out : p.Prime).two_le
  omega

theorem fermatB_sum_erase {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4) (k : Fin 6) :
    ∑ s ∈ Finset.univ.erase k, fermatB q e s = fermatN q e k + p := by
  have htot : ∑ r : Fin 6, fermatB q e r = 2 * p - 2 := scaled_exponent_sum hq e hsum
  have hsp := Finset.sum_erase_add (Finset.univ : Finset (Fin 6)) (fermatB q e) (Finset.mem_univ k)
  rw [htot] at hsp
  have hnb := fermatN_add_fermatB hq e he k
  have hp := (Fact.out : p.Prime).two_le
  omega

theorem fermatOrdered_degree_sum {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4) (k : Fin 6)
    (c : Fin 6 → ℕ) (hc : ∑ s ∈ Finset.univ.erase k, c s = fermatN q e k) :
    ∑ s ∈ Finset.univ.erase k, (e s + 6 * c s) + 5 = p * (5 - e k) := by
  have h1 := fermatN_add_one hq e he k
  have he_erase : ∑ s ∈ Finset.univ.erase k, e s + e k = 6 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ k), hsum]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc]
  have hk := he k
  have hsub : 5 - e k + e k = 5 := Nat.sub_add_cancel (by omega)
  nlinarith

/-- Given an ordering `ord` of `{r ≠ k}`, the first index `m : Fin 5` where `c (ord m) ≠ b (ord m)`. -/
def fermatPickIndex {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (k : Fin 6) (ord : Fin 5 ≃ {r : Fin 6 // r ≠ k})
    (c : Fin 6 → ℕ) (hc : c ∈ finsetCompositions (Finset.univ.erase k) (fermatN q e k)) : Fin 5 :=
  (Finset.univ.filter fun m : Fin 5 ↦ c (ord m).val ≠ fermatB q e (ord m).val).min' (by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall : ∀ m : Fin 5, c (ord m).val = fermatB q e (ord m).val := by
      intro m
      by_contra h
      have hm : m ∈ Finset.univ.filter (fun m : Fin 5 ↦ c (ord m).val ≠ fermatB q e (ord m).val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩
      rw [hne] at hm
      exact Finset.notMem_empty m hm
    have hsum_eq : ∑ s ∈ Finset.univ.erase k, c s = ∑ s ∈ Finset.univ.erase k, fermatB q e s := by
      have hbi : ∀ f : Fin 6 → ℕ, ∑ s ∈ Finset.univ.erase k, f s = ∑ m : Fin 5, f (ord m).val := by
        intro f
        rw [← Finset.sum_coe_sort (Finset.univ.erase k) f]
        let e' : Fin 5 ≃ ↥(Finset.univ.erase k) :=
          ord.trans (Equiv.subtypeEquivRight fun r ↦ by simp)
        exact (Equiv.sum_comp e' (fun s : ↥(Finset.univ.erase k) ↦ f s.val)).symm
      rw [hbi c, hbi (fermatB q e)]
      exact Finset.sum_congr rfl fun m _ ↦ hall m
    rw [(mem_finsetCompositions.mp hc).2, fermatB_sum_erase hq e hsum he k] at hsum_eq
    have hp := (Fact.out : p.Prime).pos
    omega)

theorem fermatPickIndex_ne {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (k : Fin 6) (ord : Fin 5 ≃ {r : Fin 6 // r ≠ k})
    (c : Fin 6 → ℕ) (hc : c ∈ finsetCompositions (Finset.univ.erase k) (fermatN q e k)) :
    c (ord (fermatPickIndex hq e hsum he k ord c hc)).val ≠
      fermatB q e (ord (fermatPickIndex hq e hsum he k ord c hc)).val := by
  unfold fermatPickIndex
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun m : Fin 5 ↦ c (ord m).val ≠ fermatB q e (ord m).val) _)).2

theorem fermatPickIndex_eq_of_lt {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (k : Fin 6) (ord : Fin 5 ≃ {r : Fin 6 // r ≠ k})
    (c : Fin 6 → ℕ) (hc : c ∈ finsetCompositions (Finset.univ.erase k) (fermatN q e k))
    {m : Fin 5} (hm : m < fermatPickIndex hq e hsum he k ord c hc) :
    c (ord m).val = fermatB q e (ord m).val := by
  by_contra hne
  have hmem : m ∈ Finset.univ.filter (fun m : Fin 5 ↦ c (ord m).val ≠ fermatB q e (ord m).val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩
  exact not_le_of_gt hm (Finset.min'_le _ m hmem)

theorem fermatPickCoord_weight_ne_zero {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (k : Fin 6) (ord : Fin 5 ≃ {r : Fin 6 // r ≠ k})
    (c : Fin 6 → ℕ) (hc : c ∈ finsetCompositions (Finset.univ.erase k) (fermatN q e k)) :
    let r := (ord (fermatPickIndex hq e hsum he k ord c hc)).val
    ((e r + 6 * c r + 1 : ℕ) : ZMod p) ≠ 0 := by
  intro r hzero
  have hne := fermatPickIndex_ne hq e hsum he k ord c hc
  have h6b : (6 : ZMod p) * (fermatB q e r : ZMod p) = -((e r : ZMod p) + 1) := by
    unfold fermatB
    push_cast
    have h6q : (6 : ZMod p) * (q : ZMod p) = -1 := by
      have : ((6 * q + 1 : ℕ) : ZMod p) = 0 := by rw [← hq, CharP.cast_eq_zero]
      push_cast at this
      linear_combination this
    linear_combination ((e r : ZMod p) + 1) * h6q
  have hdiff : (6 : ZMod p) * ((c r : ZMod p) - (fermatB q e r : ZMod p)) = 0 := by
    have hz : (e r : ZMod p) + 6 * (c r : ZMod p) + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hzero
    linear_combination hz - h6b
  have heq_mod : (c r : ZMod p) = (fermatB q e r : ZMod p) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (six_ne_zero hq))
  have hcr_lt : c r < p := by
    have hmem : r ∈ Finset.univ.erase k :=
      Finset.mem_erase.mpr ⟨(ord (fermatPickIndex hq e hsum he k ord c hc)).property, Finset.mem_univ _⟩
    have hle : c r ≤ ∑ s ∈ Finset.univ.erase k, c s :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    rw [(mem_finsetCompositions.mp hc).2] at hle
    exact lt_of_le_of_lt hle (fermatN_lt_prime hq e he k)
  have hbr_lt : fermatB q e r < p := (scaled_exponent_bounds hq e he r).2
  have heq_nat : c r = fermatB q e r := by
    have hval := congrArg ZMod.val heq_mod
    rwa [ZMod.val_natCast_of_lt hcr_lt, ZMod.val_natCast_of_lt hbr_lt] at hval
  exact hne heq_nat

/-- Scalar coefficient for each term in `fermatOrderedXiExpr`. -/
def fermatOrderedXiCoeff (p q : ℕ) [Fact p.Prime]
    (e : Fin 6 → ℕ) (k : Fin 6) (c : Fin 6 → ℕ) (r : Fin 6) : ZMod p :=
  (36 : ZMod p)⁻¹ * ((e k : ZMod p) - 5) * (-1 : ZMod p) ^ fermatN q e k *
    (Nat.multinomial (Finset.univ.erase k) c : ZMod p) *
    ((e r + 6 * c r + 1 : ℕ) : ZMod p)⁻¹

/-- Explicit global primitive for `fermatPhiExpr` on `U_k = D_+(x_k)`, parameterized by an ordering `ord`. -/
def fermatOrderedXiExpr {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (k : Fin 6) (ord : Fin 5 ≃ {r : Fin 6 // r ≠ k})
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (uk : IsRingUnit (v k)) : deRhamModule (ZMod p) A 3 :=
  ∑ c ∈ (finsetCompositions (Finset.univ.erase k) (fermatN q e k)).attach,
    let r := (ord (fermatPickIndex hq e hsum he k ord c.val c.property)).val
    (algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e k c.val r) *
      (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
      (∏ s ∈ Finset.univ.erase k, v s ^ (e s + 6 * c.val s)) * v r) •
      fermatOmega3 p v k r

/-- Naturality of `fermatOrderedXiExpr` along any algebra map matching coordinates. -/
theorem fermatOrderedXiExpr_map {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (k : Fin 6) (ord : Fin 5 ≃ {r : Fin 6 // r ≠ k})
    {A B : Type} [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (f : A →ₐ[ZMod p] B) (v : Fin 6 → A) (w : Fin 6 → B) (hf : ∀ r, f (v r) = w r)
    (uk : IsRingUnit (v k)) (uwk : IsRingUnit (w k)) :
    deRhamMap f 3 (fermatOrderedXiExpr hq e hsum he k ord v uk) =
      fermatOrderedXiExpr hq e hsum he k ord w uwk := by
  unfold fermatOrderedXiExpr
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro c _
  dsimp only
  rw [deRhamMap_smul, fermatOmega3_natural, map_mul, map_mul, map_mul, AlgHom.commutes, map_prod]
  have hfn : f ∘ v = w := funext hf
  have hp : ∏ s ∈ Finset.univ.erase k, f (v s ^ (e s + 6 * c.val s)) =
      ∏ s ∈ Finset.univ.erase k, w s ^ (e s + 6 * c.val s) :=
    Finset.prod_congr rfl fun s _ ↦ by rw [map_pow, hf]
  rw [hfn, hp, hf, map_ringUnit_inv_pow_algHom f uk uwk (hf k) (p * (5 - e k))]

/-- Scaling invariance of `fermatOrderedXiExpr` under rescaling all 6 coordinates by a unit `s`. -/
theorem fermatOrderedXiExpr_rescaled {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (k : Fin 6) (ord : Fin 5 ≃ {r : Fin 6 // r ≠ k})
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (uk : IsRingUnit (v k))
    (s : A) (hs : IsRingUnit s) (uks : IsRingUnit (v k * s)) :
    fermatOrderedXiExpr hq e hsum he k ord (fun r ↦ v r * s) uks =
      fermatOrderedXiExpr hq e hsum he k ord v uk := by
  unfold fermatOrderedXiExpr
  apply Finset.sum_congr rfl
  intro c _
  dsimp only
  set r := (ord (fermatPickIndex hq e hsum he k ord c.val c.property)).val
  have hdeg : ∑ t ∈ Finset.univ.erase k, (e t + 6 * c.val t) + 5 = p * (5 - e k) :=
    fermatOrdered_degree_sum hq e hsum he k c.val (mem_finsetCompositions.mp c.property).2
  have hprod : ∏ t ∈ Finset.univ.erase k, (v t * s) ^ (e t + 6 * c.val t) =
      (∏ t ∈ Finset.univ.erase k, v t ^ (e t + 6 * c.val t)) *
        s ^ (∑ t ∈ Finset.univ.erase k, (e t + 6 * c.val t)) := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hscale : fermatOmega3 p (fun t ↦ v t * s) k r = s ^ 4 • fermatOmega3 p v k r := by
    simpa only [mul_comm] using fermatOmega3_scale p s v k r
  have hinv_one : (@Units.val A (ringMonoid A) uks.unit⁻¹) =
      (@Units.val A (ringMonoid A) uk.unit⁻¹) * (@Units.val A (ringMonoid A) hs.unit⁻¹) := by
    let ik := @Units.val A (ringMonoid A) uk.unit⁻¹
    let is_ := @Units.val A (ringMonoid A) hs.unit⁻¹
    let iks := @Units.val A (ringMonoid A) uks.unit⁻¹
    have h1 : (v k * s) * (ik * is_) = 1 := by
      calc
        (v k * s) * (ik * is_) = (v k * ik) * (s * is_) := by ring
        _ = 1 := by rw [isRingUnit_mul_inv uk, isRingUnit_mul_inv hs, mul_one]
    calc
      iks = iks * ((v k * s) * (ik * is_)) := by rw [h1, mul_one]
      _ = (iks * (v k * s)) * (ik * is_) := (mul_assoc _ _ _).symm
      _ = ik * is_ := by rw [isRingUnit_inv_mul uks, one_mul]
  have hk_inv : (@Units.val A (ringMonoid A) (uks.unit⁻¹ ^ (p * (5 - e k)))) =
      (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
        (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ (p * (5 - e k)) := by
    change (@Units.val A (ringMonoid A) uks.unit⁻¹) ^ (p * (5 - e k)) = _
    rw [hinv_one, mul_pow]
    rfl
  rw [hprod, hscale, hk_inv, smul_smul]
  congr 1
  have hss : s * (@Units.val A (ringMonoid A) hs.unit⁻¹) = 1 := isRingUnit_mul_inv hs
  have hcancel : s ^ (∑ t ∈ Finset.univ.erase k, (e t + 6 * c.val t)) * s * s ^ 4 *
      (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ (p * (5 - e k)) = 1 := by
    have hpow : s ^ (∑ t ∈ Finset.univ.erase k, (e t + 6 * c.val t)) * s * s ^ 4 =
        s ^ (p * (5 - e k)) := by
      rw [← hdeg, pow_add]
      ring
    rw [hpow, ← mul_pow, hss, one_pow]
  calc
    algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e k c.val r) *
        ((@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
          (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ (p * (5 - e k))) *
        ((∏ t ∈ Finset.univ.erase k, v t ^ (e t + 6 * c.val t)) *
          s ^ (∑ t ∈ Finset.univ.erase k, (e t + 6 * c.val t))) *
        (v r * s) * s ^ 4 =
      (algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e k c.val r) *
        (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
        (∏ t ∈ Finset.univ.erase k, v t ^ (e t + 6 * c.val t)) * v r) *
      (s ^ (∑ t ∈ Finset.univ.erase k, (e t + 6 * c.val t)) * s * s ^ 4 *
        (@Units.val A (ringMonoid A) hs.unit⁻¹) ^ (p * (5 - e k))) := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- Naturality of `fermatOrderedXiExpr` under a rescaled coordinate map `f (v r) = w r * s`. -/
theorem fermatOrderedXiExpr_map_rescaled {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (k : Fin 6) (ord : Fin 5 ≃ {r : Fin 6 // r ≠ k})
    {A B : Type} [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (f : A →ₐ[ZMod p] B) (v : Fin 6 → A) (w : Fin 6 → B) (s : B) (hs : IsRingUnit s)
    (hf : ∀ r, f (v r) = w r * s) (uk : IsRingUnit (v k)) (uwk : IsRingUnit (w k)) :
    deRhamMap f 3 (fermatOrderedXiExpr hq e hsum he k ord v uk) =
      fermatOrderedXiExpr hq e hsum he k ord w uwk :=
  (fermatOrderedXiExpr_map hq e hsum he k ord f v (fun r ↦ w r * s) hf uk
    (isRingUnit_mul uwk hs)).trans
    (fermatOrderedXiExpr_rescaled hq e hsum he k ord w uwk s hs (isRingUnit_mul uwk hs))

/-- Exterior derivative of a single monomial term `((∏_{s ≠ k} v_s^{a_s}) * v_r) • Ω3_{k, r}`
when `∑_{s ≠ k} a_s + 5 = 0` in `A`. -/
theorem fermatOrderedXi_term_diff {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) {k r : Fin 6} (hkr : k ≠ r)
    (a : Fin 6 → ℕ) (hdeg : ((∑ s ∈ Finset.univ.erase k, a s + 5 : ℕ) : A) = 0) :
    deRhamDiff (ZMod p) A 3
      (((∏ s ∈ Finset.univ.erase k, v s ^ a s) * v r) • fermatOmega3 p v k r) =
      (((a r + 1 : ℕ) : A) * (∏ s ∈ Finset.univ.erase k, v s ^ a s)) • fermatOmega4 p v k := by
  let P : A := ∏ s ∈ Finset.univ.erase k, v s ^ a s
  let b : Fin 6 → ℕ := fun s ↦ a s + if s = r then 1 else 0
  have hrmem : r ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkr.symm, Finset.mem_univ r⟩
  have hM_eq : P * v r = ∏ s ∈ Finset.univ.erase k, v s ^ b s := by
    have h1 := Finset.mul_prod_erase (Finset.univ.erase k) (fun s ↦ v s ^ a s) hrmem
    have h2 := Finset.mul_prod_erase (Finset.univ.erase k) (fun s ↦ v s ^ b s) hrmem
    have hrest : ∏ s ∈ (Finset.univ.erase k).erase r, v s ^ b s =
        ∏ s ∈ (Finset.univ.erase k).erase r, v s ^ a s := by
      apply Finset.prod_congr rfl
      intro s hs
      have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
      simp only [b, ite_eq_right hsr, add_zero]
    rw [← h2, hrest]
    simp only [b, ↓reduceIte, pow_succ]
    calc
      P * v r = (v r ^ a r * ∏ s ∈ (Finset.univ.erase k).erase r, v s ^ a s) * v r := by
        rw [h1]
      _ = v r ^ a r * v r * ∏ s ∈ (Finset.univ.erase k).erase r, v s ^ a s := by ring
  have hD_M : KaehlerDifferential.D (ZMod p) A (∏ s ∈ Finset.univ.erase k, v s ^ b s) =
      ∑ t ∈ Finset.univ.erase k,
        ((b t : A) * v t ^ (b t - 1) * ∏ s ∈ (Finset.univ.erase k).erase t, v s ^ b s) •
          KaehlerDifferential.D (ZMod p) A (v t) := by
    have hgen : ∀ S : Finset (Fin 6),
        KaehlerDifferential.D (ZMod p) A (∏ s ∈ S, v s ^ b s) =
          ∑ t ∈ S, ((b t : A) * v t ^ (b t - 1) * ∏ s ∈ S.erase t, v s ^ b s) •
            KaehlerDifferential.D (ZMod p) A (v t) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x T hx ih =>
        rw [Finset.prod_insert hx, Derivation.leibniz, ih, Finset.sum_insert hx,
          Finset.erase_insert hx, Finset.smul_sum]
        have hDx : KaehlerDifferential.D (ZMod p) A (v x ^ b x) =
            ((b x : A) * v x ^ (b x - 1)) • KaehlerDifferential.D (ZMod p) A (v x) := by
          cases h : b x with
          | zero => simp
          | succ n => rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, smul_smul]
        rw [hDx, smul_smul, add_comm]
        congr 1
        · congr 1; ring
        · apply Finset.sum_congr rfl
          intro t ht
          have htx : t ≠ x := fun h ↦ hx (h ▸ ht)
          rw [smul_smul, Finset.erase_insert_of_ne htx.symm, Finset.prod_insert (by simp [hx])]
          congr 1; ring
    exact hgen (Finset.univ.erase k)
  apply Subtype.ext
  change deRhamTotalDiff (ZMod p) A ((P * v r) • (fermatOmega3 p v k r).val) =
    (((a r + 1 : ℕ) : A) * P) • (fermatOmega4 p v k).val
  rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes,
    ← Algebra.smul_def, hM_eq, hD_M, map_sum, Finset.sum_mul]
  have hdiff3 := fermatOmega3_diff_coe p v hkr
  change deRhamTotalDiff (ZMod p) A (fermatOmega3 p v k r).val = _ at hdiff3
  rw [hdiff3]
  -- Split `∑ t ∈ univ.erase k` into `t = r` and `t ∈ fermatCoordinateSet k r`
  have hset_eq : (Finset.univ.erase k).erase r = fermatCoordinateSet k r := by
    ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  rw [← Finset.add_sum_erase _ _ hrmem, hset_eq]
  have hterm_r :
      ExteriorAlgebra.ι A (((b r : A) * v r ^ (b r - 1) *
          ∏ s ∈ (Finset.univ.erase k).erase r, v s ^ b s) • KaehlerDifferential.D (ZMod p) A (v r)) *
        (fermatOmega3 p v k r).val =
      (((a r + 1 : ℕ) : A) * P) • (fermatOmega4 p v k).val +
        (((a r + 1 : ℕ) : A) * (P * v r) * (fermatOrientInt r k : A)) •
          (fermatWedge p v 4 (fermatCoordinateSet k r) (fermatCoordinateSet_card hkr)).val := by
    rw [map_smul, smul_mul_assoc, dv_mul_fermatOmega3_second p v hkr, smul_add, smul_smul]
    have hcoeff_r : (b r : A) * v r ^ (b r - 1) *
        ∏ s ∈ (Finset.univ.erase k).erase r, v s ^ b s = ((a r + 1 : ℕ) : A) * P := by
      have hrest : ∏ s ∈ (Finset.univ.erase k).erase r, v s ^ b s =
          ∏ s ∈ (Finset.univ.erase k).erase r, v s ^ a s := by
        apply Finset.prod_congr rfl
        intro s hs
        simp only [b, ite_eq_right (Finset.mem_erase.mp hs).1, add_zero]
      have h1 := Finset.mul_prod_erase (Finset.univ.erase k) (fun s ↦ v s ^ a s) hrmem
      simp only [b, ↓reduceIte, Nat.add_sub_cancel]
      rw [hrest, mul_assoc, h1]
    rw [hcoeff_r]
    congr 1
    congr 1
    rw [zsmul_eq_mul]
    ring
  have hterm_t : ∀ t ∈ fermatCoordinateSet k r,
      ExteriorAlgebra.ι A (((b t : A) * v t ^ (b t - 1) *
          ∏ s ∈ (Finset.univ.erase k).erase t, v s ^ b s) • KaehlerDifferential.D (ZMod p) A (v t)) *
        (fermatOmega3 p v k r).val =
      ((a t : A) * (P * v r) * (fermatOrientInt r k : A)) •
        (fermatWedge p v 4 (fermatCoordinateSet k r) (fermatCoordinateSet_card hkr)).val := by
    intro t ht
    rw [map_smul, smul_mul_assoc, dv_mul_fermatOmega3_of_mem p v hkr ht, smul_smul]
    congr 1
    have htr : t ≠ r := by simp only [fermatCoordinateSet, Finset.mem_erase] at ht; exact ht.2.1
    have htm : t ∈ Finset.univ.erase k := by
      simp only [fermatCoordinateSet, Finset.mem_erase] at ht
      exact Finset.mem_erase.mpr ⟨ht.1, Finset.mem_univ t⟩
    have hbt : b t = a t := by simp only [b, ite_eq_right htr, add_zero]
    rw [zsmul_eq_mul, hbt]
    cases hat : a t with
    | zero => simp
    | succ n =>
      have hMsplit := Finset.mul_prod_erase (Finset.univ.erase k) (fun s ↦ v s ^ b s) htm
      rw [hbt, hat, pow_succ] at hMsplit
      rw [hM_eq, ← hMsplit, Nat.add_sub_cancel]
      ring
  rw [hset_eq] at hterm_r
  rw [hterm_r, Finset.sum_congr rfl hterm_t, ← Finset.sum_smul,
    ← Int.cast_smul_eq_zsmul A (4 * fermatOrientInt r k), smul_smul, ← hM_eq,
    add_assoc, add_assoc, ← add_smul, ← add_smul]
  have hzero_coeff :
      ((a r + 1 : ℕ) : A) * (P * v r) * (fermatOrientInt r k : A) +
        ∑ t ∈ fermatCoordinateSet k r, (a t : A) * (P * v r) * (fermatOrientInt r k : A) +
        P * v r * ((4 * fermatOrientInt r k : ℤ) : A) = 0 := by
    have hsum_a : ∑ t ∈ fermatCoordinateSet k r, (a t : A) + (a r : A) =
        ∑ s ∈ Finset.univ.erase k, (a s : A) := by
      rw [← hset_eq, Finset.sum_erase_add _ _ hrmem]
    have hsum_cast : (∑ s ∈ Finset.univ.erase k, (a s : A)) + 5 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_ofNat] using hdeg
    push_cast
    calc
      ((a r : A) + 1) * (P * v r) * (fermatOrientInt r k : A) +
          ∑ t ∈ fermatCoordinateSet k r, (a t : A) * (P * v r) * (fermatOrientInt r k : A) +
          P * v r * (4 * (fermatOrientInt r k : A)) =
        ((∑ t ∈ fermatCoordinateSet k r, (a t : A) + (a r : A)) + 5) *
          (P * v r * (fermatOrientInt r k : A)) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ = ((∑ s ∈ Finset.univ.erase k, (a s : A)) + 5) *
            (P * v r * (fermatOrientInt r k : A)) := by rw [hsum_a]
      _ = 0 := by rw [hsum_cast, zero_mul]
  rw [← add_assoc, hzero_coeff, zero_smul, add_zero]

/-- Exterior derivative of `fermatOrderedXiExpr` equals `fermatPhiExpr` on any Fermat algebra! -/
theorem fermatOrderedXiExpr_diff {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (k : Fin 6) (ord : Fin 5 ≃ {r : Fin 6 // r ≠ k})
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (hsum_v : ∑ r : Fin 6, v r ^ 6 = 0) (uk : IsRingUnit (v k)) :
    deRhamDiff (ZMod p) A 3 (fermatOrderedXiExpr hq e hsum he k ord v uk) =
      fermatPhiExpr p e v k uk := by
  unfold fermatOrderedXiExpr
  rw [map_sum]
  have hD_uk : KaehlerDifferential.D (ZMod p) A
      (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) = 0 := by
    change KaehlerDifferential.D (ZMod p) A ((@Units.val A (ringMonoid A) uk.unit⁻¹) ^ (p * (5 - e k))) = 0
    rw [mul_comm, pow_mul, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A,
      algebra_prime_eq_zero (ZMod p) p A, zero_smul]
  have hterm : ∀ c ∈ (finsetCompositions (Finset.univ.erase k) (fermatN q e k)).attach,
      deRhamDiff (ZMod p) A 3
        ((algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e k c.val
              (ord (fermatPickIndex hq e hsum he k ord c.val c.property)).val) *
            (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
            (∏ s ∈ Finset.univ.erase k, v s ^ (e s + 6 * c.val s)) *
            v (ord (fermatPickIndex hq e hsum he k ord c.val c.property)).val) •
          fermatOmega3 p v k (ord (fermatPickIndex hq e hsum he k ord c.val c.property)).val) =
      (algebraMap (ZMod p) A ((36 : ZMod p)⁻¹ * ((e k : ZMod p) - 5) *
          (-1 : ZMod p) ^ fermatN q e k * (Nat.multinomial (Finset.univ.erase k) c.val : ZMod p)) *
        (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
        (∏ s ∈ Finset.univ.erase k, v s ^ (e s + 6 * c.val s))) • fermatOmega4 p v k := by
    intro c _
    set r := (ord (fermatPickIndex hq e hsum he k ord c.val c.property)).val
    have hkr : k ≠ r := (ord (fermatPickIndex hq e hsum he k ord c.val c.property)).property.symm
    let sc : A := algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e k c.val r) *
      (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k))))
    have hD_sc : KaehlerDifferential.D (ZMod p) A sc = 0 := by
      simp only [sc, Derivation.leibniz, Derivation.map_algebraMap, hD_uk, smul_zero, add_zero]
    have hmul_assoc :
        (sc * (∏ s ∈ Finset.univ.erase k, v s ^ (e s + 6 * c.val s)) * v r) •
          fermatOmega3 p v k r =
        sc • (((∏ s ∈ Finset.univ.erase k, v s ^ (e s + 6 * c.val s)) * v r) •
          fermatOmega3 p v k r) := by
      rw [smul_smul]; congr 1; ring
    have hdeg_c : ((∑ s ∈ Finset.univ.erase k, (e s + 6 * c.val s) + 5 : ℕ) : A) = 0 := by
      rw [fermatOrdered_degree_sum hq e hsum he k c.val (mem_finsetCompositions.mp c.property).2,
        Nat.cast_mul, algebra_prime_eq_zero (ZMod p) p A, zero_mul]
    rw [hmul_assoc, deRhamDiff_smul_of_kaehlerD_eq_zero (ZMod p) A sc hD_sc 3,
      fermatOrderedXi_term_diff v hkr (fun s ↦ e s + 6 * c.val s) hdeg_c, smul_smul]
    congr 1
    have hne := fermatPickCoord_weight_ne_zero hq e hsum he k ord c.val c.property
    have hcancel : (fermatOrderedXiCoeff p q e k c.val r) * ((e r + 6 * c.val r + 1 : ℕ) : ZMod p) =
        (36 : ZMod p)⁻¹ * ((e k : ZMod p) - 5) * (-1 : ZMod p) ^ fermatN q e k *
          (Nat.multinomial (Finset.univ.erase k) c.val : ZMod p) := by
      unfold fermatOrderedXiCoeff
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    have hcast_w : (((e r + 6 * c.val r + 1 : ℕ) : A)) =
        algebraMap (ZMod p) A ((e r + 6 * c.val r + 1 : ℕ) : ZMod p) := by
      rw [map_natCast]
    calc
      sc * (((e r + 6 * c.val r + 1 : ℕ) : A) *
          ∏ s ∈ Finset.univ.erase k, v s ^ (e s + 6 * c.val s)) =
        (algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e k c.val r) *
          algebraMap (ZMod p) A ((e r + 6 * c.val r + 1 : ℕ) : ZMod p)) *
          (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
          (∏ s ∈ Finset.univ.erase k, v s ^ (e s + 6 * c.val s)) := by
          simp only [sc, hcast_w]; ring
      _ = _ := by rw [← map_mul, hcancel]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  unfold fermatPhiExpr
  congr 1
  -- Apply multinomial theorem: `∑ c, multinom c * ∏ v_s^{6 c s} = (∑_{s ≠ k} v_s^6)^{N_k} = (-v_k^6)^{N_k}`
  have hmult : (∑ c ∈ finsetCompositions (Finset.univ.erase k) (fermatN q e k),
      (Nat.multinomial (Finset.univ.erase k) c : A) *
        ∏ s ∈ Finset.univ.erase k, (v s ^ 6) ^ c s) =
      (∑ s ∈ Finset.univ.erase k, v s ^ 6) ^ fermatN q e k := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine (Finset.sum_bij (fun c _ ↦ c) ?_ ?_ ?_ ?_).symm
    · intro c hc
      rw [Finset.mem_piAntidiag] at hc
      exact mem_finsetCompositions.mpr
        ⟨fun s hs ↦ by_contra fun hne ↦ hs (hc.2 s hne), hc.1⟩
    · intro _ _ _ _ h; exact h
    · intro c hc
      obtain ⟨h1, h2⟩ := mem_finsetCompositions.mp hc
      exact ⟨c, Finset.mem_piAntidiag.mpr
        ⟨h2, fun s hs ↦ by_contra fun hnot ↦ hs (h1 s hnot)⟩, rfl⟩
    · intro c _
      rfl
  have hsum_neg : ∑ s ∈ Finset.univ.erase k, v s ^ 6 = -(v k ^ 6) := by
    have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin 6)) (fun s ↦ v s ^ 6) (Finset.mem_univ k)
    rw [hsum_v] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hsum_attach :
      ∑ c ∈ (finsetCompositions (Finset.univ.erase k) (fermatN q e k)).attach,
        algebraMap (ZMod p) A ((36 : ZMod p)⁻¹ * ((e k : ZMod p) - 5) *
            (-1 : ZMod p) ^ fermatN q e k * (Nat.multinomial (Finset.univ.erase k) c.val : ZMod p)) *
          (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
          (∏ s ∈ Finset.univ.erase k, v s ^ (e s + 6 * c.val s)) =
      algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * algebraMap (ZMod p) A ((e k : ZMod p) - 5) *
        ((-1 : A) ^ fermatN q e k) *
        (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
        (∏ s ∈ Finset.univ.erase k, v s ^ e s) *
        (∑ c ∈ finsetCompositions (Finset.univ.erase k) (fermatN q e k),
          (Nat.multinomial (Finset.univ.erase k) c : A) *
            ∏ s ∈ Finset.univ.erase k, (v s ^ 6) ^ c s) := by
    rw [Finset.mul_sum]
    have hattach := Finset.sum_attach (finsetCompositions (Finset.univ.erase k) (fermatN q e k))
      (fun c ↦ algebraMap (ZMod p) A ((36 : ZMod p)⁻¹ * ((e k : ZMod p) - 5) *
            (-1 : ZMod p) ^ fermatN q e k * (Nat.multinomial (Finset.univ.erase k) c : ZMod p)) *
          (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
          (∏ s ∈ Finset.univ.erase k, v s ^ (e s + 6 * c s)))
    rw [hattach]
    apply Finset.sum_congr rfl
    intro c _
    have hprod_split : ∏ s ∈ Finset.univ.erase k, v s ^ (e s + 6 * c s) =
        (∏ s ∈ Finset.univ.erase k, v s ^ e s) *
          ∏ s ∈ Finset.univ.erase k, (v s ^ 6) ^ c s := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro s _
      rw [pow_add, pow_mul]
    rw [hprod_split, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hsum_attach, hmult, hsum_neg, neg_pow (v k ^ 6)]
  have hsq1 : ((-1 : A) ^ fermatN q e k) * ((-1 : A) ^ fermatN q e k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hvk_pow : (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
      (v k ^ 6) ^ fermatN q e k = v k ^ e k * (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ 11)) := by
    have hexp' : p * (5 - e k) + e k = 6 * fermatN q e k + 11 := by
      have hk := he k
      have hqpos := quotient_pos hq
      have h1 := fermatN_add_one hq e he k
      have hsub : 5 - e k + e k = 5 := Nat.sub_add_cancel (by omega)
      nlinarith
    let ik := @Units.val A (ringMonoid A) uk.unit⁻¹
    have hmul : v k * ik = 1 := isRingUnit_mul_inv uk
    change ik ^ (p * (5 - e k)) * (v k ^ 6) ^ fermatN q e k = v k ^ e k * ik ^ 11
    rw [← pow_mul]
    calc
      ik ^ (p * (5 - e k)) * v k ^ (6 * fermatN q e k)
          = (v k * ik) ^ e k * (ik ^ (p * (5 - e k)) * v k ^ (6 * fermatN q e k)) := by
              rw [hmul, one_pow, one_mul]
      _ = v k ^ e k * (v k ^ (6 * fermatN q e k) * ik ^ (p * (5 - e k) + e k)) := by
              rw [mul_pow, pow_add]; ring
      _ = v k ^ e k * (v k ^ (6 * fermatN q e k) * ik ^ (6 * fermatN q e k + 11)) := by
              rw [hexp']
      _ = v k ^ e k * ((v k * ik) ^ (6 * fermatN q e k) * ik ^ 11) := by
              rw [pow_add, mul_pow]; ring
      _ = v k ^ e k * ik ^ 11 := by rw [hmul, one_pow, one_mul]
  have hprod6 : ∏ r : Fin 6, v r ^ e r =
      v k ^ e k * ∏ s ∈ Finset.univ.erase k, v s ^ e s :=
    (Finset.mul_prod_erase Finset.univ (fun r ↦ v r ^ e r) (Finset.mem_univ k)).symm
  rw [hprod6]
  calc
    algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * algebraMap (ZMod p) A ((e k : ZMod p) - 5) *
        (-1 : A) ^ fermatN q e k *
        (@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
        (∏ s ∈ Finset.univ.erase k, v s ^ e s) *
        ((-1 : A) ^ fermatN q e k * (v k ^ 6) ^ fermatN q e k) =
      algebraMap (ZMod p) A (36 : ZMod p)⁻¹ * algebraMap (ZMod p) A ((e k : ZMod p) - 5) *
        (((-1 : A) ^ fermatN q e k) * ((-1 : A) ^ fermatN q e k)) *
        ((@Units.val A (ringMonoid A) (uk.unit⁻¹ ^ (p * (5 - e k)))) *
          (v k ^ 6) ^ fermatN q e k) *
        (∏ s ∈ Finset.univ.erase k, v s ^ e s) := by ring
    _ = _ := by rw [hsq1, mul_one, hvk_pow]; ring

/-! ### Section 4C: Vanishing of Coordinate Cartier on `fermatOrderedXi` on `V_{k,a}` & the `i = j` Case -/

/-- The 3-form polynomial basis element `Finset.univ.erase m` maps to `fermatWedge 3` on a Fermat chart. -/
theorem fermatChart_basis3_eq_wedge3 {p : ℕ} [Fact p.Prime] (ia : FermatChartIndex)
    {t : Fin 6} (ht : t ∈ fermatCoordinateSet ia.val.1 ia.val.2) :
    let m : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨t, ht⟩
    let S : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m, by
      change (Finset.univ.erase m).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]⟩
    deRhamMap (fermatChartCoordinates p ia) 3 (polyFormBasis (ZMod p) 4 3 S) =
      fermatWedge p (fermatChartVariable p ia) 3
        ((fermatCoordinateSet ia.val.1 ia.val.2).erase t)
        (by rw [Finset.card_erase_of_mem ht, fermatCoordinateSet_card ia.property]) := by
  intro m S
  apply Subtype.ext
  rw [deRhamMap_coe]
  simp only [polyFormBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe,
    ExteriorAlgebra.ιMulti_family, deRhamAlgMap_ιMulti]
  unfold fermatWedge
  rw [exteriorPower.ιMulti_apply_coe]
  congr 1
  have hord : ∀ r : Fin 3,
      (fermatCoordinateEquiv ia (Set.powersetCard.ofFinEmbEquiv.symm S r)).val =
        ((fermatCoordinateSet ia.val.1 ia.val.2).erase t).orderEmbOfFin
          (by rw [Finset.card_erase_of_mem ht, fermatCoordinateSet_card ia.property]) r := by
    let g : Fin 3 → Fin 6 := fun r ↦
      (fermatCoordinateEquiv ia (Set.powersetCard.ofFinEmbEquiv.symm S r)).val
    have hg_mem : ∀ r : Fin 3, g r ∈ (fermatCoordinateSet ia.val.1 ia.val.2).erase t := by
      intro r
      have hrS : Set.powersetCard.ofFinEmbEquiv.symm S r ∈ S.val := by
        have hmem : Set.powersetCard.ofFinEmbEquiv.symm S r ∈
            (Set.powersetCard.ofFinEmbEquiv (Set.powersetCard.ofFinEmbEquiv.symm S)).val := by
          simp [Set.powersetCard.ofFinEmbEquiv]
        simpa only [Equiv.apply_symm_apply] using hmem
      have hne_m : Set.powersetCard.ofFinEmbEquiv.symm S r ≠ m := (Finset.mem_erase.mp hrS).1
      have hne_t : g r ≠ t := by
        intro heq
        apply hne_m
        have hsub : fermatCoordinateEquiv ia (Set.powersetCard.ofFinEmbEquiv.symm S r) = ⟨t, ht⟩ :=
          Subtype.ext heq
        simpa only [Equiv.symm_apply_apply] using congrArg (fermatCoordinateEquiv ia).symm hsub
      exact Finset.mem_erase.mpr ⟨hne_t, (fermatCoordinateEquiv ia _).property⟩
    have hg_mono : StrictMono g := by
      intro a b hab
      have h1 : Set.powersetCard.ofFinEmbEquiv.symm S a < Set.powersetCard.ofFinEmbEquiv.symm S b :=
        (Set.powersetCard.ofFinEmbEquiv.symm S).strictMono hab
      exact ((fermatCoordinateSet ia.val.1 ia.val.2).orderIsoOfFin
        (fermatCoordinateSet_card ia.property)).strictMono h1
    exact congrFun (Finset.orderEmbOfFin_unique
      (by rw [Finset.card_erase_of_mem ht, fermatCoordinateSet_card ia.property])
      hg_mem hg_mono)
  funext r
  change kaehlerMap (fermatChartCoordinates p ia)
      (KaehlerDifferential.mvPolynomialBasis (ZMod p) (Fin 4)
        (Set.powersetCard.ofFinEmbEquiv.symm S r)) = _
  rw [KaehlerDifferential.mvPolynomialBasis_apply, kaehlerMap_D,
    ← fermatChartVariable_independent, hord r]

/-- On `V_{k,a}`, any monomial `∏_{s ∈ S_{k,a}} v_s^{e_s + 6 c_s} * v_t • wedge(S_{k,a} \ {t})`
with `∑_{S_{k,a}} c_s ≤ N_k` is killed by `etaleCartierCoordinateMap`. -/
theorem fermatChart_monomial_wedge3_cartier_zero {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (ia : FermatChartIndex) (c : Fin 6 → ℕ)
    (hc : ∑ s ∈ fermatCoordinateSet ia.val.1 ia.val.2, c s ≤ fermatN q e ia.val.1)
    {t : Fin 6} (ht : t ∈ fermatCoordinateSet ia.val.1 ia.val.2) :
    letI := fermatChart_hasEtaleFrobSquare hq ia
    etaleCartierCoordinateMap (ZMod p) p 4 (fermatChartCoordinates p ia) 3
      (((∏ s ∈ fermatCoordinateSet ia.val.1 ia.val.2,
            fermatChartVariable p ia s ^ (e s + 6 * c s)) *
          fermatChartVariable p ia t) •
        fermatWedge p (fermatChartVariable p ia) 3
          ((fermatCoordinateSet ia.val.1 ia.val.2).erase t)
          (by rw [Finset.card_erase_of_mem ht, fermatCoordinateSet_card ia.property])) = 0 := by
  have := fermatChart_hasEtaleFrobSquare hq ia
  let m : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨t, ht⟩
  let S : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m, by
    change (Finset.univ.erase m).card = 3
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]⟩
  let d : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun r : Fin 4 ↦
    e (fermatCoordinateEquiv ia r).val + 6 * c (fermatCoordinateEquiv ia r).val +
      if r = m then 1 else 0
  have hmon : fermatChartCoordinates p ia (MvPolynomial.monomial d (1 : ZMod p)) =
      (∏ s ∈ fermatCoordinateSet ia.val.1 ia.val.2,
          fermatChartVariable p ia s ^ (e s + 6 * c s)) *
        fermatChartVariable p ia t := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
      Finsupp.prod_fintype _ _ (by simp), map_prod]
    have hprod_fin4 : ∏ r : Fin 4, fermatChartCoordinates p ia (MvPolynomial.X r ^ d r) =
        (∏ r : Fin 4, fermatChartVariable p ia (fermatCoordinateEquiv ia r).val ^
          (e (fermatCoordinateEquiv ia r).val + 6 * c (fermatCoordinateEquiv ia r).val)) *
        fermatChartVariable p ia t := by
      have hsplit : ∀ r : Fin 4, fermatChartCoordinates p ia (MvPolynomial.X r ^ d r) =
          fermatChartVariable p ia (fermatCoordinateEquiv ia r).val ^
            (e (fermatCoordinateEquiv ia r).val + 6 * c (fermatCoordinateEquiv ia r).val) *
          (if r = m then fermatChartVariable p ia t else 1) := by
        intro r
        rw [map_pow, ← fermatChartVariable_independent]
        change fermatChartVariable p ia (fermatCoordinateEquiv ia r).val ^
            (e (fermatCoordinateEquiv ia r).val + 6 * c (fermatCoordinateEquiv ia r).val +
              if r = m then 1 else 0) = _
        split_ifs with hr
        · subst hr
          have hmt : (fermatCoordinateEquiv ia m).val = t :=
            congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨t, ht⟩)
          rw [pow_add, pow_one, hmt]
        · rw [add_zero, mul_one]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      rw [Finset.prod_ite_eq' Finset.univ m (fun _ ↦ fermatChartVariable p ia t)]
      simp
    rw [hprod_fin4]
    congr 1
    exact (Equiv.prod_comp (fermatCoordinateEquiv ia)
      (fun s : ↥(fermatCoordinateSet ia.val.1 ia.val.2) ↦
        fermatChartVariable p ia s.val ^ (e s.val + 6 * c s.val))).trans
      (Finset.prod_coe_sort (fermatCoordinateSet ia.val.1 ia.val.2)
        (fun s ↦ fermatChartVariable p ia s ^ (e s + 6 * c s)))
  have hform :
      ((∏ s ∈ fermatCoordinateSet ia.val.1 ia.val.2,
            fermatChartVariable p ia s ^ (e s + 6 * c s)) *
          fermatChartVariable p ia t) •
        fermatWedge p (fermatChartVariable p ia) 3
          ((fermatCoordinateSet ia.val.1 ia.val.2).erase t)
          (by rw [Finset.card_erase_of_mem ht, fermatCoordinateSet_card ia.property]) =
      (1 : FrobTwist (ZMod p) p (fermatChartRing p ia)) •
        deRhamMap (fermatChartCoordinates p ia) 3
          (MvPolynomial.monomial d (1 : ZMod p) • polyFormBasis (ZMod p) 4 3 S) := by
    rw [one_smul, deRhamMap_smul, hmon, fermatChart_basis3_eq_wedge3 ia ht]
  rw [hform]
  refine (etaleCartierCoordinateMap_pullback (ZMod p) p 4 (fermatChartCoordinates p ia) 3
    (1 : FrobTwist (ZMod p) p (fermatChartRing p ia))
    (MvPolynomial.monomial d (1 : ZMod p) • polyFormBasis (ZMod p) 4 3 S)).trans ?_
  rw [one_smul]
  have hpoly : polyCartier (ZMod p) p 4 3
      (MvPolynomial.monomial d (1 : ZMod p) • polyFormBasis (ZMod p) 4 3 S) = 0 := by
    change polyFormMap (ZMod p) 4 3 (fun T ↦ polyCoefficientCartier (ZMod p) p T.val)
      (MvPolynomial.monomial d (1 : ZMod p) • polyFormBasis (ZMod p) 4 3 S) = 0
    rw [polyFormMap_smul_basis, polyCoefficientCartier_monomial]
    have hnot : ¬ polyCartierDigits p S.val d := by
      intro hdig
      have hres : ∀ s ∈ fermatCoordinateSet ia.val.1 ia.val.2, (e s + 6 * c s) % p = p - 1 := by
        intro s hs
        let r : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨s, hs⟩
        have hrs : (fermatCoordinateEquiv ia r).val = s :=
          congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hs⟩)
        have hdr := hdig r
        change (e (fermatCoordinateEquiv ia r).val + 6 * c (fermatCoordinateEquiv ia r).val +
            if r = m then 1 else 0) % p = if r ∈ Finset.univ.erase m then p - 1 else 0 at hdr
        rw [hrs] at hdr
        by_cases hrm : r = m
        · simp only [hrm, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false, false_and] at hdr
          have hp := (Fact.out : p.Prime).two_le
          have hlt := Nat.mod_lt (e s + 6 * c s) (Fact.out : p.Prime).pos
          by_cases hlast : (e s + 6 * c s) % p = p - 1
          · exact hlast
          · exfalso
            have hlt2 : (e s + 6 * c s) % p + 1 < p := by omega
            have hmod := Nat.add_mod (e s + 6 * c s) 1 p
            rw [hdr, Nat.mod_eq_of_lt (show 1 < p by omega), Nat.mod_eq_of_lt hlt2] at hmod
            omega
        · simp only [hrm, ↓reduceIte, add_zero, Finset.mem_erase, ne_eq, not_false_eq_true,
            Finset.mem_univ, and_true] at hdr
          exact hdr
      exact fermat_top_no_cartier_monomial hq e hsum he ia.property c
        (hc.trans (Nat.sub_le _ _)) hres
    rw [ite_eq_right hnot, zero_smul]
  change deRhamMap (FrobTwist.map (fermatChartCoordinates p ia)) 3
    (polynomialTwistFormEquiv (ZMod p) p 4 3
      (polyCartier (ZMod p) p 4 3
        (MvPolynomial.monomial d (1 : ZMod p) • polyFormBasis (ZMod p) 4 3 S))) = 0
  rw [hpoly, map_zero, map_zero]

/-- On every Fermat chart `V_{k,a}`, the coordinate Cartier operator kills `fermatOrderedXiExpr`. -/
theorem fermatOrderedXi_coordinateCartier_zero {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (ia : FermatChartIndex) (ord : Fin 5 ≃ {r : Fin 6 // r ≠ ia.val.1}) :
    letI := fermatChart_hasEtaleFrobSquare hq ia
    etaleCartierCoordinateMap (ZMod p) p 4 (fermatChartCoordinates p ia) 3
      (fermatOrderedXiExpr hq e hsum he ia.val.1 ord (fermatChartVariable p ia)
        (fermatChartVariable_isUnit_i p ia)) = 0 := by
  have := fermatChart_hasEtaleFrobSquare hq ia
  unfold fermatOrderedXiExpr
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro c _
  dsimp only
  let r := (ord (fermatPickIndex hq e hsum he ia.val.1 ord c.val c.property)).val
  let uk := fermatChartVariable_isUnit_i p ia
  -- Pull the `FrobTwist` scalar `coeff * u_k^{-p(5 - e k)}` outside `etaleCartierCoordinateMap`
  let fsc : FrobTwist (ZMod p) p (fermatChartRing p ia) :=
    FrobTwist.tmul (ZMod p) p (fermatChartRing p ia)
      (@Units.val _ (ringMonoid _) (uk.unit⁻¹ ^ (5 - e ia.val.1)))
      (fermatOrderedXiCoeff p q e ia.val.1 c.val r)
  have hfsc : FrobTwist.relFrob (ZMod p) p (fermatChartRing p ia) fsc =
      algebraMap (ZMod p) (fermatChartRing p ia) (fermatOrderedXiCoeff p q e ia.val.1 c.val r) *
        (@Units.val _ (ringMonoid _) (uk.unit⁻¹ ^ (p * (5 - e ia.val.1)))) := by
    rw [FrobTwist.relFrob_tmul, Algebra.smul_def]
    congr 1
    change ((@Units.val _ (ringMonoid _) uk.unit⁻¹) ^ (5 - e ia.val.1)) ^ p =
      (@Units.val _ (ringMonoid _) uk.unit⁻¹) ^ (p * (5 - e ia.val.1))
    rw [← pow_mul, mul_comm]
  have hprod_erase : ∏ s ∈ Finset.univ.erase ia.val.1, fermatChartVariable p ia s ^ (e s + 6 * c.val s) =
      ∏ s ∈ fermatCoordinateSet ia.val.1 ia.val.2, fermatChartVariable p ia s ^ (e s + 6 * c.val s) := by
    have hamem : ia.val.2 ∈ Finset.univ.erase ia.val.1 :=
      Finset.mem_erase.mpr ⟨ia.property.symm, Finset.mem_univ ia.val.2⟩
    have h1 := Finset.mul_prod_erase (Finset.univ.erase ia.val.1)
      (fun s ↦ fermatChartVariable p ia s ^ (e s + 6 * c.val s)) hamem
    have hset : (Finset.univ.erase ia.val.1).erase ia.val.2 = fermatCoordinateSet ia.val.1 ia.val.2 := by
      ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    rw [fermatChartVariable_projective, one_pow, one_mul, hset] at h1
    exact h1.symm
  have hbudget : ∑ s ∈ fermatCoordinateSet ia.val.1 ia.val.2, c.val s ≤ fermatN q e ia.val.1 := by
    have hsub : fermatCoordinateSet ia.val.1 ia.val.2 ⊆ Finset.univ.erase ia.val.1 := by
      intro s hs; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hs ⊢
      exact hs.1
    calc
      ∑ s ∈ fermatCoordinateSet ia.val.1 ia.val.2, c.val s ≤
          ∑ s ∈ Finset.univ.erase ia.val.1, c.val s := Finset.sum_le_sum_of_subset hsub
      _ = fermatN q e ia.val.1 := (mem_finsetCompositions.mp c.property).2
  have hpull :
      (algebraMap (ZMod p) (fermatChartRing p ia) (fermatOrderedXiCoeff p q e ia.val.1 c.val r) *
          (@Units.val _ (ringMonoid _) (uk.unit⁻¹ ^ (p * (5 - e ia.val.1)))) *
          (∏ s ∈ Finset.univ.erase ia.val.1, fermatChartVariable p ia s ^ (e s + 6 * c.val s)) *
          fermatChartVariable p ia r) • fermatOmega3 p (fermatChartVariable p ia) ia.val.1 r =
      fsc • (((∏ s ∈ fermatCoordinateSet ia.val.1 ia.val.2, fermatChartVariable p ia s ^ (e s + 6 * c.val s)) *
          fermatChartVariable p ia r) • fermatOmega3 p (fermatChartVariable p ia) ia.val.1 r) := by
    change _ = (FrobTwist.relFrob (ZMod p) p (fermatChartRing p ia) fsc) •
      (((∏ s ∈ fermatCoordinateSet ia.val.1 ia.val.2, fermatChartVariable p ia s ^ (e s + 6 * c.val s)) *
          fermatChartVariable p ia r) • fermatOmega3 p (fermatChartVariable p ia) ia.val.1 r)
    rw [hfsc, hprod_erase, smul_smul]
    congr 1; ring
  rw [hpull, map_smul]
  suffices h0 : etaleCartierCoordinateMap (ZMod p) p 4 (fermatChartCoordinates p ia) 3
      (((∏ s ∈ fermatCoordinateSet ia.val.1 ia.val.2, fermatChartVariable p ia s ^ (e s + 6 * c.val s)) *
          fermatChartVariable p ia r) • fermatOmega3 p (fermatChartVariable p ia) ia.val.1 r) = 0 by
    rw [h0, smul_zero]
  by_cases hra : r = ia.val.2
  · rw [hra, fermatChartVariable_projective, mul_one]
    unfold fermatOmega3
    rw [Finset.smul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro t _
    split_ifs with ht
    · have htmem : t ∈ fermatCoordinateSet ia.val.1 ia.val.2 := by
        simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨ht.2.1.symm, ht.2.2.symm⟩
      have hset : ((Finset.univ.erase ia.val.1).erase ia.val.2).erase t =
          (fermatCoordinateSet ia.val.1 ia.val.2).erase t := by
        ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      have hw : fermatWedge p (fermatChartVariable p ia) 3
          (((Finset.univ.erase ia.val.1).erase ia.val.2).erase t)
          (fermatTripleComplement_card ht) =
          fermatWedge p (fermatChartVariable p ia) 3
            ((fermatCoordinateSet ia.val.1 ia.val.2).erase t)
            (by rw [Finset.card_erase_of_mem htmem, fermatCoordinateSet_card ia.property]) := by
        congr 1
      rw [hw, smul_smul]
      have hre : (∏ s ∈ fermatCoordinateSet ia.val.1 ia.val.2,
              fermatChartVariable p ia s ^ (e s + 6 * c.val s)) *
            (fermatEpsInt ia.val.1 ia.val.2 t • fermatChartVariable p ia t) =
          fermatEpsInt ia.val.1 ia.val.2 t •
            ((∏ s ∈ fermatCoordinateSet ia.val.1 ia.val.2,
                fermatChartVariable p ia s ^ (e s + 6 * c.val s)) *
              fermatChartVariable p ia t) := by
        rw [zsmul_eq_mul, zsmul_eq_mul]; ring
      rw [hre, smul_assoc, map_zsmul,
        fermatChart_monomial_wedge3_cartier_zero hq e hsum he ia c.val hbudget htmem, smul_zero]
    · rw [smul_zero, map_zero]
  · have hkr : ia.val.1 ≠ r :=
      (ord (fermatPickIndex hq e hsum he ia.val.1 ord c.val c.property)).property.symm
    have hrmem : r ∈ fermatCoordinateSet ia.val.1 ia.val.2 := by
      simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨hkr.symm, hra⟩
    have htriple : ia.val.1 ≠ r ∧ ia.val.1 ≠ ia.val.2 ∧ r ≠ ia.val.2 := ⟨hkr, ia.property, hra⟩
    rw [fermatOmega3_eq_of_one p (fermatChartVariable p ia) htriple (fermatChartVariable_projective p ia)]
    have hset : ((Finset.univ.erase ia.val.1).erase r).erase ia.val.2 =
        (fermatCoordinateSet ia.val.1 ia.val.2).erase r := by
      ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have hw : fermatWedge p (fermatChartVariable p ia) 3
        (((Finset.univ.erase ia.val.1).erase r).erase ia.val.2)
        (fermatTripleComplement_card htriple) =
        fermatWedge p (fermatChartVariable p ia) 3
          ((fermatCoordinateSet ia.val.1 ia.val.2).erase r)
          (by rw [Finset.card_erase_of_mem hrmem, fermatCoordinateSet_card ia.property]) := by
      congr 1
    have hsm : ((∏ s ∈ fermatCoordinateSet ia.val.1 ia.val.2,
          fermatChartVariable p ia s ^ (e s + 6 * c.val s)) * fermatChartVariable p ia r) •
        (fermatEpsInt ia.val.1 r ia.val.2 •
          fermatWedge p (fermatChartVariable p ia) 3 ((fermatCoordinateSet ia.val.1 ia.val.2).erase r)
            (by rw [Finset.card_erase_of_mem hrmem, fermatCoordinateSet_card ia.property])) =
        fermatEpsInt ia.val.1 r ia.val.2 •
          (((∏ s ∈ fermatCoordinateSet ia.val.1 ia.val.2,
              fermatChartVariable p ia s ^ (e s + 6 * c.val s)) * fermatChartVariable p ia r) •
            fermatWedge p (fermatChartVariable p ia) 3 ((fermatCoordinateSet ia.val.1 ia.val.2).erase r)
              (by rw [Finset.card_erase_of_mem hrmem, fermatCoordinateSet_card ia.property])) :=
      smul_comm _ _ _
    rw [hw, hsm, map_zsmul]
    exact (congrArg (fermatEpsInt ia.val.1 r ia.val.2 • ·)
      (fermatChart_monomial_wedge3_cartier_zero hq e hsum he ia c.val hbudget hrmem)).trans (smul_zero _)

/-- On every Fermat chart `V_{k,a}`, `fermatXi - fermatOrderedXi` is a closed 3-form killed by `etaleCartier`. -/
theorem fermatXi_sub_orderedXi_cartier_zero {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (ia : FermatChartIndex) (ord : Fin 5 ≃ {r : Fin 6 // r ≠ ia.val.1})
    (hcl : deRhamDiff (ZMod p) (fermatChartRing p ia) 3
      (fermatXi hq e ia -
        fermatOrderedXiExpr hq e hsum he ia.val.1 ord (fermatChartVariable p ia)
          (fermatChartVariable_isUnit_i p ia)) = 0) :
    letI := fermatChart_hasEtaleFrobSquare hq ia
    etaleCartier (ZMod p) p 4 (fermatChartCoordinates p ia) 3
      ⟨fermatXi hq e ia -
        fermatOrderedXiExpr hq e hsum he ia.val.1 ord (fermatChartVariable p ia)
          (fermatChartVariable_isUnit_i p ia), hcl⟩ = 0 := by
  have := fermatChart_hasEtaleFrobSquare hq ia
  refine (etaleCartier_eq_coefficients (ZMod p) p 4 (fermatChartCoordinates p ia) 3 _).trans ?_
  change etaleCartierCoordinateMap (ZMod p) p 4 (fermatChartCoordinates p ia) 3 _ = 0
  exact (map_sub (etaleCartierCoordinateMap (ZMod p) p 4 (fermatChartCoordinates p ia) 3) _ _).trans
    ((congrArg₂ (· - ·) (fermatXi_coordinateCartier_zero hq e ia)
      (fermatOrderedXi_coordinateCartier_zero hq e hsum he ia ord)).trans (sub_self _))

/-- Helper: a default ordering of `{r : Fin 6 // r ≠ k}`. -/
def fermatDefaultOrd (k : Fin 6) : Fin 5 ≃ {r : Fin 6 // r ≠ k} :=
  ((Finset.univ.erase k).orderIsoOfFin (by simp)).toEquiv.trans
    (Equiv.subtypeEquivRight fun r ↦ by simp)

/-- On any same-implicit overlap `V_{i,a} ∩ V_{i,b}`, `etaleCartier (fermatBetaClosed) = 0`. -/
theorem fermatBeta_cartier_same_i {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    {ia jb : FermatChartIndex} (hij : ia.val.1 = jb.val.1) :
    letI := fermatOverlap_hasEtaleFrobSquare hq ia jb
    etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
      (fermatBetaClosed hq e hsum he ia jb) = 0 := by
  have := fermatOverlap_hasEtaleFrobSquare hq ia jb
  have := fermatChart_hasEtaleFrobSquare hq ia
  have := fermatChart_hasEtaleFrobSquare hq jb
  let ord_ia : Fin 5 ≃ {r : Fin 6 // r ≠ ia.val.1} := fermatDefaultOrd ia.val.1
  let ord_jb : Fin 5 ≃ {r : Fin 6 // r ≠ jb.val.1} :=
    ord_ia.trans (Equiv.subtypeEquivRight fun r ↦ by rw [hij])
  let ζ_ia := fermatXi hq e ia -
    fermatOrderedXiExpr hq e hsum he ia.val.1 ord_ia (fermatChartVariable p ia)
      (fermatChartVariable_isUnit_i p ia)
  let ζ_jb := fermatXi hq e jb -
    fermatOrderedXiExpr hq e hsum he jb.val.1 ord_jb (fermatChartVariable p jb)
      (fermatChartVariable_isUnit_i p jb)
  have hcl_ia : deRhamDiff (ZMod p) (fermatChartRing p ia) 3 ζ_ia = 0 := by
    rw [map_sub, fermatXi_diff hq e hsum he ia,
      fermatOrderedXiExpr_diff hq e hsum he ia.val.1 ord_ia (fermatChartVariable p ia)
        (fermatChart_sum_sixth_powers p ia) (fermatChartVariable_isUnit_i p ia),
      fermatPhi_eq_phiExpr e ia, sub_self]
  have hcl_jb : deRhamDiff (ZMod p) (fermatChartRing p jb) 3 ζ_jb = 0 := by
    rw [map_sub, fermatXi_diff hq e hsum he jb,
      fermatOrderedXiExpr_diff hq e hsum he jb.val.1 ord_jb (fermatChartVariable p jb)
        (fermatChart_sum_sixth_powers p jb) (fermatChartVariable_isUnit_i p jb),
      fermatPhi_eq_phiExpr e jb, sub_self]
  have hC_ia : etaleCartier (ZMod p) p 4 (fermatChartCoordinates p ia) 3 ⟨ζ_ia, hcl_ia⟩ = 0 :=
    fermatXi_sub_orderedXi_cartier_zero hq e hsum he ia ord_ia hcl_ia
  have hC_jb : etaleCartier (ZMod p) p 4 (fermatChartCoordinates p jb) 3 ⟨ζ_jb, hcl_jb⟩ = 0 :=
    fermatXi_sub_orderedXi_cartier_zero hq e hsum he jb ord_jb hcl_jb
  -- On the overlap, the pullbacks of `fermatOrderedXiExpr` from `ia` and `jb` agree!
  have hord_eq :
      deRhamMap (fermatOverlapResRight p ia jb) 3
        (fermatOrderedXiExpr hq e hsum he jb.val.1 ord_jb (fermatChartVariable p jb)
          (fermatChartVariable_isUnit_i p jb)) =
      deRhamMap (fermatOverlapResLeft p ia jb) 3
        (fermatOrderedXiExpr hq e hsum he ia.val.1 ord_ia (fermatChartVariable p ia)
          (fermatChartVariable_isUnit_i p ia)) := by
    let v := fermatOverlapVar p ia jb
    let s := @Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p ia jb).unit⁻¹
    have hs : IsRingUnit s := isRingUnit_inv_val (fermatOverlapVar_isUnit_b p ia jb)
    have hL := fermatOrderedXiExpr_map hq e hsum he ia.val.1 ord_ia
      (fermatOverlapResLeft p ia jb) (fermatChartVariable p ia) v (fun _ ↦ rfl)
      (fermatChartVariable_isUnit_i p ia) (fermatOverlapVar_isUnit_i p ia jb)
    have hR := fermatOrderedXiExpr_map_rescaled hq e hsum he jb.val.1 ord_jb
      (fermatOverlapResRight p ia jb) (fermatChartVariable p jb) v s hs
      (fermatOverlapResRight_variable p ia jb)
      (fermatChartVariable_isUnit_i p jb) (fermatOverlapVar_isUnit_j p ia jb)
    have hsame :
        fermatOrderedXiExpr hq e hsum he jb.val.1 ord_jb v (fermatOverlapVar_isUnit_j p ia jb) =
        fermatOrderedXiExpr hq e hsum he ia.val.1 ord_ia v (fermatOverlapVar_isUnit_i p ia jb) := by
      have hgen : ∀ (k₁ k₂ : Fin 6) (hk : k₁ = k₂)
          (o₁ : Fin 5 ≃ {r : Fin 6 // r ≠ k₁})
          (o₂ : Fin 5 ≃ {r : Fin 6 // r ≠ k₂})
          (ho : ∀ m, (o₂ m).val = (o₁ m).val)
          (u₁ : IsRingUnit (v k₁)) (u₂ : IsRingUnit (v k₂)),
          fermatOrderedXiExpr hq e hsum he k₂ o₂ v u₂ =
            fermatOrderedXiExpr hq e hsum he k₁ o₁ v u₁ := by
        intro k₁ k₂ hk o₁ o₂ ho u₁ u₂
        subst hk
        have hoeq : o₂ = o₁ := Equiv.ext fun m ↦ Subtype.ext (ho m)
        subst hoeq
        rfl
      exact hgen ia.val.1 jb.val.1 hij ord_ia ord_jb (fun _ ↦ rfl)
        (fermatOverlapVar_isUnit_i p ia jb) (fermatOverlapVar_isUnit_j p ia jb)
    exact hR.trans (hsame.trans hL.symm)
  -- Express `fermatBeta` in terms of `resLeft ζ_ia - resRight ζ_jb`
  have hlin_sub : ∀ {R M N : Type} [Semiring R] [AddCommGroup M] [AddCommGroup N]
      [Module R M] [Module R N] (f : M →ₗ[R] N) (x y : M), f (x - y) = f x - f y :=
    fun f x y ↦ map_sub f x y
  have hbeta_eq : fermatBeta hq e ia jb =
      deRhamMap (fermatOverlapResLeft p ia jb) 3 ζ_ia -
        deRhamMap (fermatOverlapResRight p ia jb) 3 ζ_jb := by
    have hgam0 : fermatGamma p e ia jb = 0 := fermatGamma_same_i p e hij
    have hLsub := hlin_sub (deRhamMap (fermatOverlapResLeft p ia jb) 3) (fermatXi hq e ia)
      (fermatOrderedXiExpr hq e hsum he ia.val.1 ord_ia (fermatChartVariable p ia)
        (fermatChartVariable_isUnit_i p ia))
    have hRsub := hlin_sub (deRhamMap (fermatOverlapResRight p ia jb) 3) (fermatXi hq e jb)
      (fermatOrderedXiExpr hq e hsum he jb.val.1 ord_jb (fermatChartVariable p jb)
        (fermatChartVariable_isUnit_i p jb))
    have halg : ∀ {M : Type} [AddCommGroup M] (xL xR o : M),
        (0 : M) - (xR - xL) = (xL - o) - (xR - o) := fun _ _ _ ↦ by abel
    exact (congrArg₂ (· - ·) hgam0 rfl).trans
      ((halg _ _ _).trans (congrArg₂ (· - ·) hLsub.symm
        ((congrArg (fun t ↦ _ - t) hord_eq.symm).trans hRsub.symm)))
  let cycL : (deRhamFrobComplex (ZMod p) p (fermatOverlapRing p ia jb)).cycles (Int.ofNat 3) :=
    ⟨deRhamMap (fermatOverlapResLeft p ia jb) 3 ζ_ia,
      (deRhamMap_diff (fermatOverlapResLeft p ia jb) 3 ζ_ia).symm.trans
        ((congrArg (deRhamMap (fermatOverlapResLeft p ia jb) 4) hcl_ia).trans (map_zero _))⟩
  let cycR : (deRhamFrobComplex (ZMod p) p (fermatOverlapRing p ia jb)).cycles (Int.ofNat 3) :=
    ⟨deRhamMap (fermatOverlapResRight p ia jb) 3 ζ_jb,
      (deRhamMap_diff (fermatOverlapResRight p ia jb) 3 ζ_jb).symm.trans
        ((congrArg (deRhamMap (fermatOverlapResRight p ia jb) 4) hcl_jb).trans (map_zero _))⟩
  have hcyc_eq : fermatBetaClosed hq e hsum he ia jb = cycL - cycR := Subtype.ext hbeta_eq
  have hnatL : etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3 cycL = 0 :=
    (etaleCartier_natural (ZMod p) p 4 (fermatChartCoordinates p ia) 4
      (fermatOverlapCoordinates p ia jb) (fermatOverlapResLeft p ia jb) 3 ⟨ζ_ia, hcl_ia⟩).trans
      ((congrArg (deRhamMap (FrobTwist.map (fermatOverlapResLeft p ia jb)) 3) hC_ia).trans
        (map_zero _))
  have hnatR : etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3 cycR = 0 :=
    (etaleCartier_natural (ZMod p) p 4 (fermatChartCoordinates p jb) 4
      (fermatOverlapCoordinates p ia jb) (fermatOverlapResRight p ia jb) 3 ⟨ζ_jb, hcl_jb⟩).trans
      ((congrArg (deRhamMap (FrobTwist.map (fermatOverlapResRight p ia jb)) 3) hC_jb).trans
        (map_zero _))
  exact (congrArg (etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3) hcyc_eq).trans
    ((hlin_sub (etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3) cycL cycR).trans
      ((congrArg₂ (· - ·) hnatL hnatR).trans (sub_self _)))

/-! ### Section 4D: Exact Overlap Cartier Computation on `V_{i,a} ∩ V_{j,a}` (`i ≠ j`) -/

private theorem finsupp_symm_apply {α β : Type*} [Finite α] [Zero β] (f : α → β) (a : α) :
    (Finsupp.equivFunOnFinite.symm f) a = f a := rfl

/-- Multinomial expansion of `(1 + ∑_{u : Fin 4} X_u^6)^K` in `FermatBase p = MvPolynomial (Fin 4) (ZMod p)`. -/
theorem fermat_one_add_sum_sixth_pow (p K : ℕ) :
    (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) ^ K =
      ∑ d ∈ finsetCompositions (Finset.univ : Finset (Fin 5)) K,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun u : Fin 4 ↦ 6 * d u.castSucc)
          (Nat.multinomial (Finset.univ : Finset (Fin 5)) d : ZMod p) := by
  let g : Fin 5 → FermatBase p := Fin.lastCases (1 : FermatBase p) (fun u ↦ MvPolynomial.X u ^ 6)
  have hsum : 1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6 = ∑ t : Fin 5, g t := by
    symm
    rw [Fin.sum_univ_castSucc]
    simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, add_comm]
  rw [hsum, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_bij (fun d _ ↦ d) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_piAntidiag] at hd
    exact mem_finsetCompositions.mpr ⟨fun s hs ↦ (hs (Finset.mem_univ s)).elim, hd.1⟩
  · intro _ _ _ _ h; exact h
  · intro d hd
    exact ⟨d, Finset.mem_piAntidiag.mpr ⟨(mem_finsetCompositions.mp hd).2,
      fun s _ ↦ Finset.mem_univ s⟩, rfl⟩
  · intro d _
    rw [Fin.prod_univ_castSucc]
    simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, one_pow, mul_one]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), MvPolynomial.C_eq_natCast]
    congr 1
    apply Finset.prod_congr rfl
    intro u _
    rw [finsupp_symm_apply, pow_mul]

/-- Polynomial Cartier applied to `monomial a 1 * (1 + ∑ X_u^6)^K • polyFormBasis S`. -/
theorem polyCartier_monomial_mul_sextic_pow {p : ℕ} [Fact p.Prime]
    (S : Set.powersetCard (Fin 4) 3) (a : Fin 4 → ℕ) (K : ℕ) :
    polyCartier (ZMod p) p 4 3
      ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) (1 : ZMod p) *
          (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) ^ K) •
        polyFormBasis (ZMod p) 4 3 S) =
      ∑ d ∈ finsetCompositions (Finset.univ : Finset (Fin 5)) K,
        let exp : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u : Fin 4 ↦ a u + 6 * d u.castSucc
        if polyCartierDigits p S.val exp then
          MvPolynomial.monomial (polyCartierQuotient p exp)
            (Nat.multinomial (Finset.univ : Finset (Fin 5)) d : ZMod p) •
            polyFormBasis (ZMod p) 4 3 S
        else 0 := by
  rw [fermat_one_add_sum_sixth_pow, Finset.mul_sum, Finset.sum_smul, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  dsimp only
  rw [MvPolynomial.monomial_mul_monomial, one_mul]
  have hexp : Finsupp.equivFunOnFinite.symm a +
      Finsupp.equivFunOnFinite.symm (fun u : Fin 4 ↦ 6 * d u.castSucc) =
      Finsupp.equivFunOnFinite.symm (fun u : Fin 4 ↦ a u + 6 * d u.castSucc) := by
    ext u; simp
  rw [hexp]
  change polyFormMap (ZMod p) 4 3 (fun T ↦ polyCoefficientCartier (ZMod p) p T.val)
    (MvPolynomial.monomial _ _ • polyFormBasis (ZMod p) 4 3 S) = _
  rw [polyFormMap_smul_basis, polyCoefficientCartier_monomial]
  split_ifs
  · rfl
  · exact zero_smul _ _

/-- Coordinate Cartier is natural along any algebra homomorphism whose Frobenius chart is the composition. -/
theorem etaleCartierCoordinateMap_natural_comp
    {R : Type} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
    {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] A) [HasEtaleFrobSquare R p φ]
    (f : A →ₐ[R] B) [HasEtaleFrobSquare R p (f.comp φ)]
    (r : ℕ) (ω : deRhamModule R A r) :
    etaleCartierCoordinateMap R p n (f.comp φ) r (deRhamMap f r ω) =
      deRhamMap (FrobTwist.map f) r (etaleCartierCoordinateMap R p n φ r ω) := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p A) :=
    (FrobTwist.map φ).toAlgebra
  obtain ⟨x, rfl⟩ := (etaleFormFrobBaseChange R p n φ r).surjective ω
  induction x using TensorProduct.inductionOn with
  | tmul c η =>
    rw [etaleFormFrobBaseChange_tmul]
    have hsm : deRhamMap f r ((FrobTwist.relFrob R p A c) • deRhamMap φ r η) =
        (FrobTwist.relFrob R p B (FrobTwist.map f c)) • deRhamMap (f.comp φ) r η := by
      rw [deRhamMap_smul, ← AlgHom.comp_apply, ← FrobTwist.relFrob_natural, AlgHom.comp_apply,
        ← LinearMap.comp_apply, ← deRhamMap_comp]
    change etaleCartierCoordinateMap R p n (f.comp φ) r
        (deRhamMap f r ((FrobTwist.relFrob R p A c) • deRhamMap φ r η)) =
      deRhamMap (FrobTwist.map f) r
        (etaleCartierCoordinateMap R p n φ r ((FrobTwist.relFrob R p A c) • deRhamMap φ r η))
    rw [hsm]
    change etaleCartierCoordinateMap R p n (f.comp φ) r
        ((FrobTwist.map f c) • deRhamMap (f.comp φ) r η) =
      deRhamMap (FrobTwist.map f) r
        (etaleCartierCoordinateMap R p n φ r (c • deRhamMap φ r η))
    have hL := etaleCartierCoordinateMap_pullback R p n (f.comp φ) r (FrobTwist.map f c) η
    have hR := etaleCartierCoordinateMap_pullback R p n φ r c η
    have hmid : (FrobTwist.map f c) • deRhamMap (FrobTwist.map (f.comp φ)) r (polyCartierFrob R p n r η) =
        deRhamMap (FrobTwist.map f) r (c • deRhamMap (FrobTwist.map φ) r (polyCartierFrob R p n r η)) := by
      rw [deRhamMap_smul, ← LinearMap.comp_apply, ← deRhamMap_comp, ← FrobTwist.map_comp]
    exact hL.trans (hmid.trans (congrArg (deRhamMap (FrobTwist.map f) r) hR.symm))
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]

/-- Generic naturality of `polynomialTwistFormEquiv` with `fermatFrobTwistEquiv`. -/
theorem fermatFrobTwist_poly_natural {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (φ : FermatBase p →ₐ[ZMod p] A) (r : ℕ)
    (η : deRhamModule (ZMod p) (FermatBase p) r) :
    deRhamMap (FrobTwist.map φ) r (polynomialTwistFormEquiv (ZMod p) p 4 r η) =
      deRhamMap (fermatFrobTwistEquiv p A).toAlgHom r (deRhamMap φ r η) := by
  have htw : polynomialTwistFormEquiv (ZMod p) p 4 r η =
      deRhamMap (fermatFrobTwistEquiv p (FermatBase p)).toAlgHom r η := by
    change deRhamMap (polynomialTwistEquiv (ZMod p) p (Fin 4)).toAlgHom r η = _
    rw [fermatFrobTwistEquiv_poly]
  rw [htw, ← LinearMap.comp_apply, ← deRhamMap_comp,
    fermatFrobTwistEquiv_natural p φ, deRhamMap_comp, LinearMap.comp_apply]

/-- Generic pullback rewrite for a ring scalar times a pulled-back polynomial form. -/
theorem fermat_pullback_smul_eq {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (φ : FermatBase p →ₐ[ZMod p] A) (r : ℕ)
    (a_ring : A) (c_z : ZMod p) (P : FermatBase p)
    (η : deRhamModule (ZMod p) (FermatBase p) r)
    (ω_ring : deRhamModule (ZMod p) A r)
    (hη : deRhamMap φ r η = ω_ring)
    (sc : A) (hsc : sc = algebraMap (ZMod p) A c_z * a_ring ^ p * φ P) :
    sc • ω_ring =
      (FrobTwist.tmul (ZMod p) p A a_ring c_z) • deRhamMap φ r (P • η) := by
  change sc • ω_ring = (FrobTwist.relFrob (ZMod p) p A (FrobTwist.tmul (ZMod p) p A a_ring c_z)) • _
  rw [FrobTwist.relFrob_tmul, Algebra.smul_def, deRhamMap_smul, hη, smul_smul, hsc]

private theorem frobTwist_tmul_mul {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (a₁ a₂ : A) (r₁ r₂ : ZMod p) :
    FrobTwist.tmul (ZMod p) p A a₁ r₁ * FrobTwist.tmul (ZMod p) p A a₂ r₂ =
      FrobTwist.tmul (ZMod p) p A (a₁ * a₂) (r₁ * r₂) := by
  change (a₁ ⊗ₜ[ZMod p] FrobScalar.of (ZMod p) p r₁) *
      (a₂ ⊗ₜ[ZMod p] FrobScalar.of (ZMod p) p r₂) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul]
  rfl

/-- Generic pullback rewrite for `sc • (z • ω_ring)`. -/
theorem fermat_pullback_zsmul_eq {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (φ : FermatBase p →ₐ[ZMod p] A) (r : ℕ)
    (a_ring : A) (c_z : ZMod p) (P : FermatBase p)
    (η : deRhamModule (ZMod p) (FermatBase p) r)
    (ω_ring : deRhamModule (ZMod p) A r)
    (hη : deRhamMap φ r η = ω_ring)
    (sc : A) (z : ℤ) (hsc : sc * (z : A) = algebraMap (ZMod p) A c_z * a_ring ^ p * φ P) :
    sc • (z • ω_ring) =
      (FrobTwist.tmul (ZMod p) p A a_ring c_z) • deRhamMap φ r (P • η) := by
  rw [← Int.cast_smul_eq_zsmul A, smul_smul]
  exact fermat_pullback_smul_eq φ r a_ring c_z P η ω_ring hη (sc * (z : A)) hsc

/-- Generic pullback rewrite for `sc1 • (sc2 • ω_ring)`. -/
theorem fermat_pullback_smul_smul_eq {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (φ : FermatBase p →ₐ[ZMod p] A) (r : ℕ)
    (a_ring : A) (c_z : ZMod p) (P : FermatBase p)
    (η : deRhamModule (ZMod p) (FermatBase p) r)
    (ω_ring : deRhamModule (ZMod p) A r)
    (hη : deRhamMap φ r η = ω_ring)
    (sc1 sc2 : A) (hsc : sc1 * sc2 = algebraMap (ZMod p) A c_z * a_ring ^ p * φ P) :
    sc1 • (sc2 • ω_ring) =
      (FrobTwist.tmul (ZMod p) p A a_ring c_z) • deRhamMap φ r (P • η) := by
  rw [smul_smul]
  exact fermat_pullback_smul_eq φ r a_ring c_z P η ω_ring hη (sc1 * sc2) hsc

/-- Generic vanishing of `etaleCartierCoordinateMap` when `polyCartier = 0`. -/
theorem etaleCartierCoordinateMap_pullback_zero {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (φ : FermatBase p →ₐ[ZMod p] A) [HasEtaleFrobSquare (ZMod p) p φ]
    (r : ℕ) (fsc : FrobTwist (ZMod p) p A)
    (η : deRhamModule (ZMod p) (FermatBase p) r)
    (h0 : polyCartier (ZMod p) p 4 r η = 0) :
    etaleCartierCoordinateMap (ZMod p) p 4 φ r (fsc • deRhamMap φ r η) = 0 := by
  refine (etaleCartierCoordinateMap_pullback (ZMod p) p 4 φ r fsc η).trans ?_
  change fsc • deRhamMap (FrobTwist.map φ) r (polynomialTwistFormEquiv (ZMod p) p 4 r (polyCartier (ZMod p) p 4 r η)) = 0
  rw [h0, map_zero, map_zero, smul_zero]

/-- Generic evaluation of `etaleCartierCoordinateMap` when `polyCartier` is a single monomial basis form. -/
theorem etaleCartierCoordinateMap_pullback_monomial {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (φ : FermatBase p →ₐ[ZMod p] A) [HasEtaleFrobSquare (ZMod p) p φ]
    (r : ℕ) (a_ring : A) (c_z : ZMod p)
    (η : deRhamModule (ZMod p) (FermatBase p) r)
    (exp : Fin 4 →₀ ℕ) (val : ZMod p) (S : Set.powersetCard (Fin 4) r)
    (hpoly : polyCartier (ZMod p) p 4 r η =
      MvPolynomial.monomial exp val • polyFormBasis (ZMod p) 4 r S) :
    etaleCartierCoordinateMap (ZMod p) p 4 φ r
      ((FrobTwist.tmul (ZMod p) p A a_ring c_z) • deRhamMap φ r η) =
      (FrobTwist.tmul (ZMod p) p A
        (a_ring * φ (MvPolynomial.monomial exp (1 : ZMod p))) (c_z * val)) •
      deRhamMap (FrobTwist.map φ) r
        (polynomialTwistFormEquiv (ZMod p) p 4 r (polyFormBasis (ZMod p) 4 r S)) := by
  refine (etaleCartierCoordinateMap_pullback (ZMod p) p 4 φ r
    (FrobTwist.tmul (ZMod p) p A a_ring c_z) η).trans ?_
  change (FrobTwist.tmul (ZMod p) p A a_ring c_z) •
    deRhamMap (FrobTwist.map φ) r
      (polynomialTwistFormEquiv (ZMod p) p 4 r (polyCartier (ZMod p) p 4 r η)) = _
  rw [hpoly]
  have htw_mon : polynomialTwistFormEquiv (ZMod p) p 4 r
      (MvPolynomial.monomial exp val • polyFormBasis (ZMod p) 4 r S) =
      FrobTwist.tmul (ZMod p) p (FermatBase p) (MvPolynomial.monomial exp (1 : ZMod p)) val •
        polynomialTwistFormEquiv (ZMod p) p 4 r (polyFormBasis (ZMod p) 4 r S) := by
    change deRhamMap (polynomialTwistEquiv (ZMod p) p (Fin 4)).toAlgHom r _ =
      _ • deRhamMap (polynomialTwistEquiv (ZMod p) p (Fin 4)).toAlgHom r _
    rw [← fermatFrobTwistEquiv_poly, deRhamMap_smul]
    congr 1
    have hsc_mon : MvPolynomial.monomial exp val =
        val • MvPolynomial.monomial exp (1 : ZMod p) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsc_mon, map_smul, AlgEquiv.coe_toAlgHom, fermatFrobTwistEquiv_apply]
    change algebraMap (ZMod p) _ _ * FrobTwist.tmul (ZMod p) p _ _ 1 = _
    rw [FrobTwist.algebraMap_eq_tmul, frobTwist_tmul_mul, one_mul, mul_one]
  rw [htw_mon, deRhamMap_smul, FrobTwist.map_tmul, smul_smul]
  congr 1
  exact frobTwist_tmul_mul _ _ _ _

/-- Generic `ZMod p`-scalar matching on `FrobTwist.tmul` times a form. -/
theorem frobTwist_tmul_smul_eq_zmod_smul {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (r : ℕ) (a_ring : A) (c₁ c₂ lam : ZMod p)
    (ω : deRhamModule (ZMod p) (FrobTwist (ZMod p) p A) r)
    (h : c₁ = lam * c₂) :
    (FrobTwist.tmul (ZMod p) p A a_ring c₁) • ω =
      lam • ((FrobTwist.tmul (ZMod p) p A a_ring c₂) • ω) := by
  have h1 : lam • ((FrobTwist.tmul (ZMod p) p A a_ring c₂) • ω) =
      (algebraMap (ZMod p) (FrobTwist (ZMod p) p A) lam *
        FrobTwist.tmul (ZMod p) p A a_ring c₂) • ω := by
    rw [← Algebra.smul_def, smul_assoc]
  rw [h1]
  congr 1
  rw [FrobTwist.algebraMap_eq_tmul, frobTwist_tmul_mul, one_mul, h]

/-- Generic twisted `fermatGammaExpr` written as `FrobTwist.tmul • twisted wedge`. -/
theorem fermatGammaExpr_twist_eq_smul_basis {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (e : Fin 6 → ℕ) (he : ∀ r, e r ≤ 4)
    {i j a : Fin 6} (htriple : i ≠ j ∧ i ≠ a ∧ j ≠ a)
    (hva : v a = 1) (ui : IsRingUnit (v i)) (uj : IsRingUnit (v j)) :
    let S := ((Finset.univ.erase i).erase j).erase a
    let hjmem : j ∈ fermatCoordinateSet i a :=
      Finset.mem_erase.mpr ⟨htriple.1.symm, Finset.mem_erase.mpr ⟨htriple.2.2, Finset.mem_univ j⟩⟩
    deRhamMap (fermatFrobTwistEquiv p A).toAlgHom 3 (fermatGammaExpr p e v i j ui uj) =
      (FrobTwist.tmul (ZMod p) p A
        ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (5 - e i))) *
          (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (5 - e j))) *
          ∏ s ∈ S, v s ^ e s)
        ((36 : ZMod p)⁻¹ * (fermatEpsInt i j a : ZMod p))) •
      deRhamMap (fermatFrobTwistEquiv p A).toAlgHom 3
        (fermatWedge p v 3 ((fermatCoordinateSet i a).erase j)
          (by rw [Finset.card_erase_of_mem hjmem, fermatCoordinateSet_card htriple.2.1])) := by
  intro S hjmem
  unfold fermatGammaExpr
  have hS_eq : ((Finset.univ.erase i).erase j).erase a = (fermatCoordinateSet i a).erase j := by
    ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hOmega : fermatOmega3 p v i j =
      fermatEpsInt i j a • fermatWedge p v 3 ((fermatCoordinateSet i a).erase j)
        (by rw [Finset.card_erase_of_mem hjmem, fermatCoordinateSet_card htriple.2.1]) := by
    rw [fermatOmega3_eq_of_one p v htriple hva]; congr 2
  rw [hOmega, deRhamMap_smul, map_zsmul, ← Int.cast_smul_eq_zsmul (FrobTwist (ZMod p) p A),
    smul_comm, smul_smul]
  congr 1
  have hvi_simp : v i ^ e i * (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5)) =
      @Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (5 - e i)) := by
    let invi := @Units.val A (ringMonoid A) ui.unit⁻¹
    have hmul : v i * invi = 1 := isRingUnit_mul_inv ui
    have hsub : e i + (5 - e i) = 5 := Nat.add_sub_cancel' (by have := he i; omega)
    change v i ^ e i * invi ^ 5 = invi ^ (5 - e i)
    calc
      v i ^ e i * invi ^ 5 = v i ^ e i * invi ^ (e i + (5 - e i)) := by rw [hsub]
      _ = (v i * invi) ^ e i * invi ^ (5 - e i) := by rw [pow_add, ← mul_assoc, ← mul_pow]
      _ = invi ^ (5 - e i) := by rw [hmul, one_pow, one_mul]
  have hvj_simp : v j ^ e j * (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ 5)) =
      @Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (5 - e j)) := by
    let invj := @Units.val A (ringMonoid A) uj.unit⁻¹
    have hmul : v j * invj = 1 := isRingUnit_mul_inv uj
    have hsub : e j + (5 - e j) = 5 := Nat.add_sub_cancel' (by have := he j; omega)
    change v j ^ e j * invj ^ 5 = invj ^ (5 - e j)
    calc
      v j ^ e j * invj ^ 5 = v j ^ e j * invj ^ (e j + (5 - e j)) := by rw [hsub]
      _ = (v j * invj) ^ e j * invj ^ (5 - e j) := by rw [pow_add, ← mul_assoc, ← mul_pow]
      _ = invj ^ (5 - e j) := by rw [hmul, one_pow, one_mul]
  have hprod6 : ∏ r : Fin 6, v r ^ e r = v i ^ e i * v j ^ e j * ∏ s ∈ S, v s ^ e s := by
    have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin 6)) (fun r ↦ v r ^ e r) (Finset.mem_univ a)
    have h2 := Finset.mul_prod_erase (Finset.univ.erase a) (fun r ↦ v r ^ e r)
      (Finset.mem_erase.mpr ⟨htriple.2.1, Finset.mem_univ i⟩)
    have h3 := Finset.mul_prod_erase (fermatCoordinateSet i a) (fun r ↦ v r ^ e r) hjmem
    rw [hva, one_pow, one_mul] at h1
    rw [hS_eq.symm] at h3
    rw [← h1, ← h2, ← h3]; ring
  have hcoeff_ring : algebraMap (ZMod p) A 36⁻¹ * (∏ r : Fin 6, v r ^ e r) *
        (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5)) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ 5)) =
      algebraMap (ZMod p) A 36⁻¹ *
        ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (5 - e i))) *
          (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (5 - e j))) *
          ∏ s ∈ S, v s ^ e s) := by
    rw [hprod6]
    calc
      algebraMap (ZMod p) A 36⁻¹ * (v i ^ e i * v j ^ e j * ∏ s ∈ S, v s ^ e s) *
          (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5)) *
          (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ 5)) =
        algebraMap (ZMod p) A 36⁻¹ *
          ((v i ^ e i * (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5))) *
            (v j ^ e j * (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ 5))) *
            ∏ s ∈ S, v s ^ e s) := by ring
      _ = _ := by rw [hvi_simp, hvj_simp]
  rw [hcoeff_ring, map_mul, AlgHom.commutes]
  change (fermatEpsInt i j a : FrobTwist (ZMod p) p A) *
      (algebraMap (ZMod p) (FrobTwist (ZMod p) p A) (36 : ZMod p)⁻¹ *
        FrobTwist.tmul (ZMod p) p A
          ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (5 - e i))) *
            (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (5 - e j))) *
            ∏ s ∈ S, v s ^ e s) 1) = _
  rw [← map_intCast (algebraMap (ZMod p) (FrobTwist (ZMod p) p A)),
    FrobTwist.algebraMap_eq_tmul, FrobTwist.algebraMap_eq_tmul,
    frobTwist_tmul_mul, frobTwist_tmul_mul, one_mul, one_mul, mul_one,
    mul_comm (fermatEpsInt i j a : ZMod p)]

/-- Bijection between `Finset.univ.erase m_j` and `S = {0..5} \ {i, j, a}` via `fermatCoordinateEquiv ia`. -/
theorem fermatCoordinateEquiv_erase_j_sum (ia : FermatChartIndex) {j : Fin 6}
    (hjmem : j ∈ fermatCoordinateSet ia.val.1 ia.val.2) {M : Type*} [AddCommMonoid M]
    (f : Fin 6 → M) :
    ∑ u ∈ Finset.univ.erase ((fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩),
        f (fermatCoordinateEquiv ia u).val =
      ∑ s ∈ ((Finset.univ.erase ia.val.1).erase j).erase ia.val.2, f s := by
  let m_j := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
  have hmj_val : (fermatCoordinateEquiv ia m_j).val = j :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨j, hjmem⟩)
  refine Finset.sum_bij (fun u _ ↦ (fermatCoordinateEquiv ia u).val) ?_ ?_ ?_ ?_
  · intro u hu
    have hne : u ≠ m_j := (Finset.mem_erase.mp hu).1
    have hmem := (fermatCoordinateEquiv ia u).property
    have hnej : (fermatCoordinateEquiv ia u).val ≠ j := fun heq ↦ hne (by
      have := congrArg (fermatCoordinateEquiv ia).symm
        (Subtype.ext heq : fermatCoordinateEquiv ia u = ⟨j, hjmem⟩)
      simpa only [Equiv.symm_apply_apply] using this)
    simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hmem ⊢
    exact ⟨hmem.2, hnej, hmem.1⟩
  · intro u₁ _ u₂ _ h; exact (fermatCoordinateEquiv ia).injective (Subtype.ext h)
  · intro s hs
    have hsmem : s ∈ fermatCoordinateSet ia.val.1 ia.val.2 := by
      simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hs ⊢
      exact ⟨hs.2.2, hs.1⟩
    have hsj : s ≠ j := by simp only [Finset.mem_erase] at hs; exact hs.2.1
    refine ⟨(fermatCoordinateEquiv ia).symm ⟨s, hsmem⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
      congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hsmem⟩)⟩
    intro heq
    apply hsj
    have := congrArg (fun x ↦ (fermatCoordinateEquiv ia x).val) heq
    exact (congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hsmem⟩)).symm.trans
      (this.trans hmj_val)
  · intro _ _; rfl

/-- Product version of `fermatCoordinateEquiv_erase_j_sum`. -/
theorem fermatCoordinateEquiv_erase_j_prod (ia : FermatChartIndex) {j : Fin 6}
    (hjmem : j ∈ fermatCoordinateSet ia.val.1 ia.val.2) {M : Type*} [CommMonoid M]
    (f : Fin 6 → M) :
    ∏ u ∈ Finset.univ.erase ((fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩),
        f (fermatCoordinateEquiv ia u).val =
      ∏ s ∈ ((Finset.univ.erase ia.val.1).erase j).erase ia.val.2, f s := by
  let m_j := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
  have hmj_val : (fermatCoordinateEquiv ia m_j).val = j :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨j, hjmem⟩)
  refine Finset.prod_bij (fun u _ ↦ (fermatCoordinateEquiv ia u).val) ?_ ?_ ?_ ?_
  · intro u hu
    have hne : u ≠ m_j := (Finset.mem_erase.mp hu).1
    have hmem := (fermatCoordinateEquiv ia u).property
    have hnej : (fermatCoordinateEquiv ia u).val ≠ j := fun heq ↦ hne (by
      have := congrArg (fermatCoordinateEquiv ia).symm
        (Subtype.ext heq : fermatCoordinateEquiv ia u = ⟨j, hjmem⟩)
      simpa only [Equiv.symm_apply_apply] using this)
    simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hmem ⊢
    exact ⟨hmem.2, hnej, hmem.1⟩
  · intro u₁ _ u₂ _ h; exact (fermatCoordinateEquiv ia).injective (Subtype.ext h)
  · intro s hs
    have hsmem : s ∈ fermatCoordinateSet ia.val.1 ia.val.2 := by
      simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hs ⊢
      exact ⟨hs.2.2, hs.1⟩
    have hsj : s ≠ j := by simp only [Finset.mem_erase] at hs; exact hs.2.1
    refine ⟨(fermatCoordinateEquiv ia).symm ⟨s, hsmem⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
      congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hsmem⟩)⟩
    intro heq
    apply hsj
    have := congrArg (fun x ↦ (fermatCoordinateEquiv ia x).val) heq
    exact (congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hsmem⟩)).symm.trans
      (this.trans hmj_val)
  · intro _ _; rfl

/-- Bijection between `(Finset.univ.erase m_j).erase m_r` and `S.erase r` via `fermatCoordinateEquiv ia`. -/
theorem fermatCoordinateEquiv_erase_jr_sum (ia : FermatChartIndex) {j r : Fin 6}
    (hjmem : j ∈ fermatCoordinateSet ia.val.1 ia.val.2)
    (hrmem : r ∈ fermatCoordinateSet ia.val.1 ia.val.2) {M : Type*} [AddCommMonoid M]
    (f : Fin 6 → M) :
    ∑ u ∈ (Finset.univ.erase ((fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩)).erase
        ((fermatCoordinateEquiv ia).symm ⟨r, hrmem⟩),
        f (fermatCoordinateEquiv ia u).val =
      ∑ s ∈ (((Finset.univ.erase ia.val.1).erase j).erase ia.val.2).erase r, f s := by
  let m_j := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
  let m_r := (fermatCoordinateEquiv ia).symm ⟨r, hrmem⟩
  have hmj_val : (fermatCoordinateEquiv ia m_j).val = j :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨j, hjmem⟩)
  have hmr_val : (fermatCoordinateEquiv ia m_r).val = r :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨r, hrmem⟩)
  refine Finset.sum_bij (fun u _ ↦ (fermatCoordinateEquiv ia u).val) ?_ ?_ ?_ ?_
  · intro u hu
    have h1 := (Finset.mem_erase.mp hu).1
    have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have hmem := (fermatCoordinateEquiv ia u).property
    have hnej : (fermatCoordinateEquiv ia u).val ≠ j := fun heq ↦ h2 (by
      have := congrArg (fermatCoordinateEquiv ia).symm
        (Subtype.ext heq : fermatCoordinateEquiv ia u = ⟨j, hjmem⟩)
      simpa only [Equiv.symm_apply_apply] using this)
    have hner : (fermatCoordinateEquiv ia u).val ≠ r := fun heq ↦ h1 (by
      have := congrArg (fermatCoordinateEquiv ia).symm
        (Subtype.ext heq : fermatCoordinateEquiv ia u = ⟨r, hrmem⟩)
      simpa only [Equiv.symm_apply_apply] using this)
    simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hmem ⊢
    exact ⟨hner, hmem.2, hnej, hmem.1⟩
  · intro u₁ _ u₂ _ h; exact (fermatCoordinateEquiv ia).injective (Subtype.ext h)
  · intro s hs
    have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
    have hsS := (Finset.mem_erase.mp hs).2
    have hsmem : s ∈ fermatCoordinateSet ia.val.1 ia.val.2 := by
      simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hsS ⊢
      exact ⟨hsS.2.2, hsS.1⟩
    have hsj : s ≠ j := by simp only [Finset.mem_erase] at hsS; exact hsS.2.1
    refine ⟨(fermatCoordinateEquiv ia).symm ⟨s, hsmem⟩,
      Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩,
      congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hsmem⟩)⟩
    · intro heq; apply hsr
      have := congrArg (fun x ↦ (fermatCoordinateEquiv ia x).val) heq
      exact (congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hsmem⟩)).symm.trans
        (this.trans hmr_val)
    · intro heq; apply hsj
      have := congrArg (fun x ↦ (fermatCoordinateEquiv ia x).val) heq
      exact (congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hsmem⟩)).symm.trans
        (this.trans hmj_val)
  · intro _ _; rfl

/-- Product version of `fermatCoordinateEquiv_erase_jr_sum`. -/
theorem fermatCoordinateEquiv_erase_jr_prod (ia : FermatChartIndex) {j r : Fin 6}
    (hjmem : j ∈ fermatCoordinateSet ia.val.1 ia.val.2)
    (hrmem : r ∈ fermatCoordinateSet ia.val.1 ia.val.2) {M : Type*} [CommMonoid M]
    (f : Fin 6 → M) :
    ∏ u ∈ (Finset.univ.erase ((fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩)).erase
        ((fermatCoordinateEquiv ia).symm ⟨r, hrmem⟩),
        f (fermatCoordinateEquiv ia u).val =
      ∏ s ∈ (((Finset.univ.erase ia.val.1).erase j).erase ia.val.2).erase r, f s := by
  let m_j := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
  let m_r := (fermatCoordinateEquiv ia).symm ⟨r, hrmem⟩
  have hmj_val : (fermatCoordinateEquiv ia m_j).val = j :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨j, hjmem⟩)
  have hmr_val : (fermatCoordinateEquiv ia m_r).val = r :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨r, hrmem⟩)
  refine Finset.prod_bij (fun u _ ↦ (fermatCoordinateEquiv ia u).val) ?_ ?_ ?_ ?_
  · intro u hu
    have h1 := (Finset.mem_erase.mp hu).1
    have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have hmem := (fermatCoordinateEquiv ia u).property
    have hnej : (fermatCoordinateEquiv ia u).val ≠ j := fun heq ↦ h2 (by
      have := congrArg (fermatCoordinateEquiv ia).symm
        (Subtype.ext heq : fermatCoordinateEquiv ia u = ⟨j, hjmem⟩)
      simpa only [Equiv.symm_apply_apply] using this)
    have hner : (fermatCoordinateEquiv ia u).val ≠ r := fun heq ↦ h1 (by
      have := congrArg (fermatCoordinateEquiv ia).symm
        (Subtype.ext heq : fermatCoordinateEquiv ia u = ⟨r, hrmem⟩)
      simpa only [Equiv.symm_apply_apply] using this)
    simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hmem ⊢
    exact ⟨hner, hmem.2, hnej, hmem.1⟩
  · intro u₁ _ u₂ _ h; exact (fermatCoordinateEquiv ia).injective (Subtype.ext h)
  · intro s hs
    have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
    have hsS := (Finset.mem_erase.mp hs).2
    have hsmem : s ∈ fermatCoordinateSet ia.val.1 ia.val.2 := by
      simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hsS ⊢
      exact ⟨hsS.2.2, hsS.1⟩
    have hsj : s ≠ j := by simp only [Finset.mem_erase] at hsS; exact hsS.2.1
    refine ⟨(fermatCoordinateEquiv ia).symm ⟨s, hsmem⟩,
      Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩,
      congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hsmem⟩)⟩
    · intro heq; apply hsr
      have := congrArg (fun x ↦ (fermatCoordinateEquiv ia x).val) heq
      exact (congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hsmem⟩)).symm.trans
        (this.trans hmr_val)
    · intro heq; apply hsj
      have := congrArg (fun x ↦ (fermatCoordinateEquiv ia x).val) heq
      exact (congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hsmem⟩)).symm.trans
        (this.trans hmj_val)
  · intro _ _; rfl

/-- Image of `polyFormBasis (ZMod p) 4 3` on `fermatOverlapRing p ia jb`. -/
theorem fermatOverlap_basis3_eq_wedge3 {p : ℕ} [Fact p.Prime] (ia jb : FermatChartIndex)
    {t : Fin 6} (ht : t ∈ fermatCoordinateSet ia.val.1 ia.val.2) :
    let m : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨t, ht⟩
    let S : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m, by
      change (Finset.univ.erase m).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]⟩
    deRhamMap (fermatOverlapCoordinates p ia jb) 3 (polyFormBasis (ZMod p) 4 3 S) =
      fermatWedge p (fermatOverlapVar p ia jb) 3
        ((fermatCoordinateSet ia.val.1 ia.val.2).erase t)
        (by rw [Finset.card_erase_of_mem ht, fermatCoordinateSet_card ia.property]) := by
  intro m S
  change deRhamMap ((fermatOverlapResLeft p ia jb).comp (fermatChartCoordinates p ia)) 3
      (polyFormBasis (ZMod p) 4 3 S) = _
  rw [deRhamMap_comp, LinearMap.comp_apply, fermatChart_basis3_eq_wedge3 ia ht, fermatWedge_natural]
  rfl

/-- Twisted polynomial 3-form basis image on `FrobTwist (ZMod p) p (fermatOverlapRing p ia jb)`. -/
theorem fermatOverlap_twist_basis3_eq {p : ℕ} [Fact p.Prime] (ia jb : FermatChartIndex)
    {t : Fin 6} (ht : t ∈ fermatCoordinateSet ia.val.1 ia.val.2) :
    let m : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨t, ht⟩
    let S : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m, by
      change (Finset.univ.erase m).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]⟩
    deRhamMap (FrobTwist.map (fermatOverlapCoordinates p ia jb)) 3
      (polynomialTwistFormEquiv (ZMod p) p 4 3 (polyFormBasis (ZMod p) 4 3 S)) =
      deRhamMap (fermatFrobTwistEquiv p (fermatOverlapRing p ia jb)).toAlgHom 3
        (fermatWedge p (fermatOverlapVar p ia jb) 3
          ((fermatCoordinateSet ia.val.1 ia.val.2).erase t)
          (by rw [Finset.card_erase_of_mem ht, fermatCoordinateSet_card ia.property])) :=
  (fermatFrobTwist_poly_natural (fermatOverlapCoordinates p ia jb) 3 _).trans
    (congrArg (deRhamMap (fermatFrobTwistEquiv p (fermatOverlapRing p ia jb)).toAlgHom 3)
      (fermatOverlap_basis3_eq_wedge3 ia jb ht))

/-- Generic ring-level factorization of `fermatGammaExpr` as a Frobenius-twisted polynomial pullback. -/
theorem fermatGammaExpr_pullback_factor {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (ia : FermatChartIndex) {j : Fin 6} (hij : ia.val.1 ≠ j) (hja : j ≠ ia.val.2)
    (e : Fin 6 → ℕ) (he : ∀ r, e r ≤ 4)
    (φ : FermatBase p →ₐ[ZMod p] A) (v : Fin 6 → A)
    (hva : v ia.val.2 = 1)
    (hcoord : ∀ u : Fin 4, φ (MvPolynomial.X u) = v (fermatCoordinateEquiv ia u).val)
    (hvi6 : v ia.val.1 ^ 6 = -(φ (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6)))
    (ui : IsRingUnit (v ia.val.1)) (uj : IsRingUnit (v j)) :
    let i := ia.val.1
    let a := ia.val.2
    let hjmem : j ∈ fermatCoordinateSet i a :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩
    let m_j : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
    let S_j : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m_j, by
      change (Finset.univ.erase m_j).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m_j), Finset.card_fin]⟩
    let a_exp : Fin 4 → ℕ := fun u ↦
      if u = m_j then p + e j - 5 else e (fermatCoordinateEquiv ia u).val
    deRhamMap φ 3 (polyFormBasis (ZMod p) 4 3 S_j) =
      fermatWedge p v 3 ((fermatCoordinateSet i a).erase j)
        (by rw [Finset.card_erase_of_mem hjmem, fermatCoordinateSet_card ia.property]) →
    fermatGammaExpr p e v i j ui uj =
      (FrobTwist.tmul (ZMod p) p A
        ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (5 - e i))) *
          (@Units.val A (ringMonoid A) uj.unit⁻¹))
        ((36 : ZMod p)⁻¹ * (fermatEpsInt i j a : ZMod p) *
          (-1 : ZMod p) ^ (q * (5 - e i)))) •
      deRhamMap φ 3
        ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp) (1 : ZMod p) *
            (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) ^ (q * (5 - e i))) •
          polyFormBasis (ZMod p) 4 3 S_j) := by
  intro i a hjmem m_j S_j a_exp hbasis
  have htriple : i ≠ j ∧ i ≠ a ∧ j ≠ a := ⟨hij, ia.property, hja⟩
  have hS_eq : ((Finset.univ.erase i).erase j).erase a = (fermatCoordinateSet i a).erase j := by
    ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hOmega : fermatOmega3 p v i j =
      fermatEpsInt i j a • fermatWedge p v 3 ((fermatCoordinateSet i a).erase j)
        (by rw [Finset.card_erase_of_mem hjmem, fermatCoordinateSet_card ia.property]) := by
    rw [fermatOmega3_eq_of_one p v htriple hva]; congr 2
  unfold fermatGammaExpr
  rw [hOmega]
  refine fermat_pullback_zsmul_eq φ 3 _ _ _ _ _ hbasis _ (fermatEpsInt i j a) ?_
  have hp5 : 5 < p := by have := quotient_pos hq; omega
  have hvi_fac : v i ^ e i * (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5)) =
      (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (p * (5 - e i)))) *
        (v i ^ 6) ^ (q * (5 - e i)) := by
    let invi := @Units.val A (ringMonoid A) ui.unit⁻¹
    have hmul : v i * invi = 1 := isRingUnit_mul_inv ui
    have hexp : p * (5 - e i) = 6 * (q * (5 - e i)) + (5 - e i) := by have hi := he i; nlinarith
    have hsub : 5 - e i + e i = 5 := Nat.sub_add_cancel (by have := he i; omega)
    change v i ^ e i * invi ^ 5 = invi ^ (p * (5 - e i)) * (v i ^ 6) ^ (q * (5 - e i))
    rw [← pow_mul, hexp, pow_add]
    calc
      v i ^ e i * invi ^ 5 = (v i * invi) ^ e i * invi ^ (5 - e i) := by
        rw [mul_pow, mul_assoc, ← pow_add, add_comm (e i), hsub]
      _ = invi ^ (5 - e i) := by rw [hmul, one_pow, one_mul]
      _ = (v i * invi) ^ (6 * (q * (5 - e i))) * invi ^ (5 - e i) := by rw [hmul, one_pow, one_mul]
      _ = invi ^ (6 * (q * (5 - e i))) * invi ^ (5 - e i) * v i ^ (6 * (q * (5 - e i))) := by
        rw [mul_pow]; ring
  have hvj_fac : v j ^ e j * (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ 5)) =
      (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ p)) * v j ^ (p + e j - 5) := by
    let invj := @Units.val A (ringMonoid A) uj.unit⁻¹
    have hmul : v j * invj = 1 := isRingUnit_mul_inv uj
    change v j ^ e j * invj ^ 5 = invj ^ p * v j ^ (p + e j - 5)
    have hadd : p + e j - 5 + 5 = p + e j := Nat.sub_add_cancel (by omega)
    calc
      v j ^ e j * invj ^ 5 = (v j * invj) ^ p * (v j ^ e j * invj ^ 5) := by
        rw [hmul, one_pow, one_mul]
      _ = invj ^ p * (v j ^ (p + e j - 5) * (v j * invj) ^ 5) := by
        rw [mul_pow, mul_pow]
        calc
          v j ^ p * invj ^ p * (v j ^ e j * invj ^ 5) =
            invj ^ p * (v j ^ (p + e j) * invj ^ 5) := by rw [pow_add]; ring
          _ = invj ^ p * (v j ^ (p + e j - 5 + 5) * invj ^ 5) := by rw [hadd]
          _ = invj ^ p * (v j ^ (p + e j - 5) * (v j ^ 5 * invj ^ 5)) := by rw [pow_add]; ring
      _ = invj ^ p * v j ^ (p + e j - 5) := by rw [hmul, one_pow, mul_one]
  have hmj_val : (fermatCoordinateEquiv ia m_j).val = j :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨j, hjmem⟩)
  have hmon_a : φ (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp) (1 : ZMod p)) =
      v j ^ (p + e j - 5) * ∏ s ∈ ((Finset.univ.erase i).erase j).erase a, v s ^ e s := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
      Finsupp.prod_fintype _ _ (by simp), map_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_j)]
    congr 1
    · rw [map_pow, hcoord, hmj_val, finsupp_symm_apply]
      simp only [a_exp, ↓reduceIte]
    · rw [← fermatCoordinateEquiv_erase_j_prod ia hjmem (fun s ↦ v s ^ e s)]
      apply Finset.prod_congr rfl
      intro u hu
      have hne : u ≠ m_j := (Finset.mem_erase.mp hu).1
      rw [map_pow, hcoord, finsupp_symm_apply]
      simp only [a_exp, ite_eq_right hne]
  have hprod6 : ∏ r : Fin 6, v r ^ e r =
      v i ^ e i * v j ^ e j * ∏ s ∈ ((Finset.univ.erase i).erase j).erase a, v s ^ e s := by
    have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin 6)) (fun r ↦ v r ^ e r) (Finset.mem_univ a)
    have h2 := Finset.mul_prod_erase (Finset.univ.erase a) (fun r ↦ v r ^ e r)
      (Finset.mem_erase.mpr ⟨ia.property, Finset.mem_univ i⟩)
    have h3 := Finset.mul_prod_erase (fermatCoordinateSet i a) (fun r ↦ v r ^ e r) hjmem
    rw [hva, one_pow, one_mul] at h1
    rw [← hS_eq] at h3
    rw [← h1, ← h2, ← h3]; ring
  have hpow_p : ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (5 - e i))) *
        (@Units.val A (ringMonoid A) uj.unit⁻¹)) ^ p =
      (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (p * (5 - e i)))) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ p)) := by
    rw [mul_pow]; congr 1
    change ((@Units.val A (ringMonoid A) ui.unit⁻¹) ^ (5 - e i)) ^ p =
      (@Units.val A (ringMonoid A) ui.unit⁻¹) ^ (p * (5 - e i))
    rw [← pow_mul, mul_comm]
  have hvi6_pow : (v i ^ 6) ^ (q * (5 - e i)) =
      (-1 : A) ^ (q * (5 - e i)) *
        (φ (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6)) ^ (q * (5 - e i)) := by
    rw [hvi6, neg_pow]
  rw [hprod6, hpow_p, map_mul φ, map_pow φ, hmon_a, map_mul, map_mul, map_intCast, map_pow,
    map_neg, map_one]
  calc
    algebraMap (ZMod p) A 36⁻¹ *
        (v i ^ e i * v j ^ e j * ∏ s ∈ ((Finset.univ.erase i).erase j).erase a, v s ^ e s) *
        (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5)) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ 5)) * (fermatEpsInt i j a : A) =
      algebraMap (ZMod p) A 36⁻¹ * (fermatEpsInt i j a : A) *
        (v i ^ e i * (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5))) *
        (v j ^ e j * (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ 5))) *
        (∏ s ∈ ((Finset.univ.erase i).erase j).erase a, v s ^ e s) := by ring
    _ = algebraMap (ZMod p) A 36⁻¹ * (fermatEpsInt i j a : A) *
        ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (p * (5 - e i)))) * (v i ^ 6) ^ (q * (5 - e i))) *
        ((@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ p)) * v j ^ (p + e j - 5)) *
        (∏ s ∈ ((Finset.univ.erase i).erase j).erase a, v s ^ e s) := by rw [hvi_fac, hvj_fac]
    _ = _ := by rw [hvi6_pow]; ring

/-- Pure polynomial vanishing of `polyCartier` on the `fermatGamma` pullback polynomial. -/
theorem fermatGamma_polyCartier_zero {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (ia : FermatChartIndex) {j : Fin 6} (hjmem : j ∈ fermatCoordinateSet ia.val.1 ia.val.2) :
    let m_j : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
    let S_j : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m_j, by
      change (Finset.univ.erase m_j).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m_j), Finset.card_fin]⟩
    let a_exp : Fin 4 → ℕ := fun u ↦
      if u = m_j then p + e j - 5 else e (fermatCoordinateEquiv ia u).val
    polyCartier (ZMod p) p 4 3
      ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp) (1 : ZMod p) *
          (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) ^ (q * (5 - e ia.val.1))) •
        polyFormBasis (ZMod p) 4 3 S_j) = 0 := by
  intro m_j S_j a_exp
  have hp5 : 5 < p := by have := quotient_pos hq; omega
  rw [polyCartier_monomial_mul_sextic_pow]
  apply Finset.sum_eq_zero
  intro d hd
  dsimp only
  have hnot : ¬ polyCartierDigits p S_j.val
      (Finsupp.equivFunOnFinite.symm fun u : Fin 4 ↦ a_exp u + 6 * d u.castSucc) := by
    intro hdig
    have hmj_dig := hdig m_j
    simp only [finsupp_symm_apply, a_exp, ↓reduceIte,
      S_j, Finset.mem_erase, ne_eq, not_true_eq_false, false_and] at hmj_dig
    have hdj_pos : 1 ≤ d m_j.castSucc := by
      by_contra h0
      have hd0 : d m_j.castSucc = 0 := by omega
      rw [hd0, mul_zero, add_zero] at hmj_dig
      have hlt : p + e j - 5 < p := by have := he j; omega
      have hpos : 0 < p + e j - 5 := by omega
      rw [Nat.mod_eq_of_lt hlt] at hmj_dig
      omega
    have hdj_res : (e j + 6 * (d m_j.castSucc - 1)) % p = p - 1 := by
      have heq_add : p + e j - 5 + 6 * d m_j.castSucc = p + (e j + 6 * (d m_j.castSucc - 1) + 1) := by
        omega
      rw [heq_add, Nat.add_mod_left] at hmj_dig
      have hlt := Nat.mod_lt (e j + 6 * (d m_j.castSucc - 1)) (Fact.out : p.Prime).pos
      by_cases hlast : (e j + 6 * (d m_j.castSucc - 1)) % p = p - 1
      · exact hlast
      · exfalso
        have hlt2 : (e j + 6 * (d m_j.castSucc - 1)) % p + 1 < p := by omega
        have hmod := Nat.add_mod (e j + 6 * (d m_j.castSucc - 1)) 1 p
        rw [hmj_dig, Nat.mod_eq_of_lt (show 1 < p by omega), Nat.mod_eq_of_lt hlt2] at hmod
        omega
    have hdj_lb : q * (e j + 1) + 1 ≤ d m_j.castSucc := by
      have h1 := cartier_residue_lower_bound hq (he j) hdj_res
      omega
    let c_fn : Fin 6 → ℕ := fun r ↦
      if hr : r ∈ fermatCoordinateSet ia.val.1 ia.val.2 then
        d ((fermatCoordinateEquiv ia).symm ⟨r, hr⟩).castSucc
      else 0
    have hres_all : ∀ r ∈ fermatCoordinateSet ia.val.1 ia.val.2, q * (e r + 1) ≤ c_fn r := by
      intro r hr
      simp only [c_fn, dite_eq_left hr]
      let u := (fermatCoordinateEquiv ia).symm ⟨r, hr⟩
      by_cases hum : u = m_j
      · have hrj : r = j := by
          have := congrArg (fun x ↦ (fermatCoordinateEquiv ia x).val) hum
          simpa only [u, m_j, Equiv.apply_symm_apply] using this
        subst hrj
        change q * (e r + 1) ≤ d u.castSucc
        rw [hum]; omega
      · have hu_dig := hdig u
        have hu_val : (fermatCoordinateEquiv ia u).val = r :=
          congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨r, hr⟩)
        simp only [finsupp_symm_apply, a_exp, hu_val,
          S_j, Finset.mem_erase, ne_eq, hum, not_false_eq_true, Finset.mem_univ, and_self,
          ↓reduceIte] at hu_dig
        exact cartier_residue_lower_bound hq (he r) hu_dig
    have hsum_lb := Finset.sum_le_sum hres_all
    rw [← Finset.mul_sum] at hsum_lb
    have hsum_c_le : ∑ r ∈ fermatCoordinateSet ia.val.1 ia.val.2, c_fn r ≤ q * (5 - e ia.val.1) := by
      have hbi : ∑ r ∈ fermatCoordinateSet ia.val.1 ia.val.2, c_fn r = ∑ u : Fin 4, d u.castSucc := by
        rw [← fermatCoordinateEquiv_sum ia c_fn]
        apply Finset.sum_congr rfl
        intro u _
        have hu := (fermatCoordinateEquiv ia u).property
        simp only [c_fn, dite_eq_left hu, Subtype.eta, Equiv.symm_apply_apply]
      rw [hbi]
      have htot := (mem_finsetCompositions.mp hd).2
      rw [Fin.sum_univ_castSucc] at htot
      omega
    have hcoords := fermatCoordinateSet_sum ia.property e hsum
    have hpos := quotient_pos hq
    have hi_le := he ia.val.1
    have ha_le := he ia.val.2
    have hsub : 5 - e ia.val.1 + e ia.val.1 = 5 := Nat.sub_add_cancel (by omega)
    nlinarith
  rw [ite_eq_right hnot]

/-- On `V_{i,a} ∩ V_{j,a}` (`i ≠ j`), `fermatGamma` is killed by `etaleCartierCoordinateMap`. -/
theorem fermatGamma_coordinateCartier_zero {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    {ia jb : FermatChartIndex} (hij : ia.val.1 ≠ jb.val.1) (hab : ia.val.2 = jb.val.2) :
    letI := fermatOverlap_hasEtaleFrobSquare hq ia jb
    etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
      (fermatGamma p e ia jb) = 0 := by
  have := fermatOverlap_hasEtaleFrobSquare hq ia jb
  have hja : jb.val.1 ≠ ia.val.2 := by rw [hab]; exact jb.property
  have hjmem : jb.val.1 ∈ fermatCoordinateSet ia.val.1 ia.val.2 :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ _⟩⟩
  have hcoord (u : Fin 4) : fermatOverlapCoordinates p ia jb (MvPolynomial.X u) =
      fermatOverlapVar p ia jb (fermatCoordinateEquiv ia u).val := by
    change fermatOverlapResLeft p ia jb (fermatChartCoordinates p ia (MvPolynomial.X u)) = _
    rw [← fermatChartVariable_independent]; rfl
  have hvi6 : fermatOverlapVar p ia jb ia.val.1 ^ 6 =
      -(fermatOverlapCoordinates p ia jb (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6)) := by
    have hrel := congrArg (fermatOverlapResLeft p ia jb) (fermatChart_relation p ia)
    rw [map_add, map_add, map_pow, map_one, map_sum, map_zero] at hrel
    have hvi_eq : fermatOverlapResLeft p ia jb (fermatChartImplicit p ia) =
        fermatOverlapVar p ia jb ia.val.1 := by rw [← fermatChartVariable_implicit]; rfl
    rw [hvi_eq] at hrel
    have hcomp : fermatOverlapCoordinates p ia jb
        (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) =
        1 + ∑ u : Fin 4, fermatOverlapResLeft p ia jb
          (fermatChartCoordinates p ia (MvPolynomial.X u) ^ 6) := by
      change fermatOverlapResLeft p ia jb (fermatChartCoordinates p ia _) = _
      simp only [map_add, map_one, map_sum, map_pow]
    rw [hcomp]
    exact eq_neg_of_add_eq_zero_left hrel
  have hgam_eq := fermatGammaExpr_pullback_factor hq ia hij hja e he
    (fermatOverlapCoordinates p ia jb) (fermatOverlapVar p ia jb)
    (fermatOverlapVar_proj p ia jb) hcoord hvi6
    (fermatOverlapVar_isUnit_i p ia jb) (fermatOverlapVar_isUnit_j p ia jb)
    (fermatOverlap_basis3_eq_wedge3 ia jb hjmem)
  exact (congrArg (etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3)
      hgam_eq).trans
    (etaleCartierCoordinateMap_pullback_zero (fermatOverlapCoordinates p ia jb) 3 _ _
      (fermatGamma_polyCartier_zero hq e hsum he ia hjmem))

private theorem fermat_filter_erase_lt (S : Finset (Fin 6)) (i : Fin 6) :
    (S.erase i).filter (· < i) = S.filter (· < i) := by
  rw [Finset.filter_erase]
  apply Finset.erase_eq_of_notMem
  simp

/-- Sign identity for replacing `D(v_i)` with `-(v_r^5 / v_i^5) D(v_r)` inside `Ω3_{j, r}`. -/
theorem fermatOverlap_replace_sign (i j a r : Fin 6)
    (h : i ≠ j ∧ i ≠ a ∧ j ≠ a) (hr : r ∈ ((Finset.univ.erase i).erase j).erase a) :
    fermatEpsInt j r a *
      (-1 : ℤ) ^ (((((Finset.univ.erase i).erase j).erase a).erase r).filter (· < i)).card *
      (-1 : ℤ) ^ (((((Finset.univ.erase i).erase j).erase a).erase r).filter (· < r)).card =
      fermatEpsInt i j a := by
  have hsign := fermatCocycle_sign_i i j a r h hr
  have hfi : (((((Finset.univ.erase i).erase j).erase a).erase r).filter (· < i)) =
      ((((Finset.univ.erase j).erase a).erase r).filter (· < i)) := by
    simpa only [Finset.erase_right_comm] using
      fermat_filter_erase_lt (((Finset.univ.erase j).erase a).erase r) i
  have hfr : (((((Finset.univ.erase i).erase j).erase a).erase r).filter (· < r)) =
      ((((Finset.univ.erase i).erase j).erase a).filter (· < r)) := by
    exact fermat_filter_erase_lt (((Finset.univ.erase i).erase j).erase a) r
  rw [fermatEpsInt_swap_23 j a r, neg_mul, hfi, hsign, hfr, fermatEpsInt_cycle i j a]
  simp only [neg_mul, neg_neg]
  rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- On a Fermat algebra with `v a = 1` and `v i` a unit, expanding `Ω3_{j, r}` (`r ∈ S`)
in terms of `wedge(S)` (`basis_j`) and `wedge(insert j (S \ {r}))` (`basis_r`). -/
theorem fermatOmega3_expand_for_overlap {p q : ℕ} (hq : p = 6 * q + 1)
    {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (v : Fin 6 → A) (hsum_v : ∑ s : Fin 6, v s ^ 6 = 0)
    {i j a r : Fin 6} (h : i ≠ j ∧ i ≠ a ∧ j ≠ a)
    (hr : r ∈ ((Finset.univ.erase i).erase j).erase a)
    (hva : v a = 1) (ui : IsRingUnit (v i)) :
    let S := ((Finset.univ.erase i).erase j).erase a
    let _hSc : S.card = 3 := fermatTripleComplement_card h
    let hjmem : j ∈ fermatCoordinateSet i a :=
      Finset.mem_erase.mpr ⟨h.1.symm, Finset.mem_erase.mpr ⟨h.2.2, Finset.mem_univ j⟩⟩
    let hrmem : r ∈ fermatCoordinateSet i a := by
      simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hr ⊢
      exact ⟨hr.2.2, hr.1⟩
    let invi5 := @Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5)
    fermatOmega3 p v j r =
      (-(fermatEpsInt i j a • (invi5 * v r ^ 5))) •
        fermatWedge p v 3 ((fermatCoordinateSet i a).erase j)
          (by rw [Finset.card_erase_of_mem hjmem, fermatCoordinateSet_card h.2.1]) +
      ((-(fermatEpsInt j r a *
          (-1 : ℤ) ^ ((S.erase r).filter (· < i)).card *
          (-1 : ℤ) ^ ((S.erase r).filter (· < j)).card)) • (invi5 * v j ^ 5)) •
        fermatWedge p v 3 ((fermatCoordinateSet i a).erase r)
          (by rw [Finset.card_erase_of_mem hrmem, fermatCoordinateSet_card h.2.1]) := by
  intro S _hSc hjmem hrmem invi5
  have hir : i ≠ r := by simp only [Finset.mem_erase] at hr; exact hr.2.2.1.symm
  have hjr : j ≠ r := by simp only [Finset.mem_erase] at hr; exact hr.2.1.symm
  have hra : r ≠ a := by simp only [Finset.mem_erase] at hr; exact hr.1
  have htriple_jra : j ≠ r ∧ j ≠ a ∧ r ≠ a := ⟨hjr, h.2.2, hra⟩
  have hset_jra : ((Finset.univ.erase j).erase r).erase a = insert i (S.erase r) := by
    ext s
    simp only [S, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    rcases eq_or_ne s i with rfl | hsi
    · simp [h.1, h.2.1, hir]
    · simp [hsi]; tauto
  have hS_eq_j : (fermatCoordinateSet i a).erase j = S := by
    ext s; simp only [S, fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hS_eq_r : (fermatCoordinateSet i a).erase r = insert j (S.erase r) := by
    ext s
    simp only [S, fermatCoordinateSet, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_univ, and_true]
    rcases eq_or_ne s j with rfl | hsj
    · simp [h.1.symm, h.2.2, hjr]
    · simp [hsj]; tauto
  have hSr_card : (S.erase r).card = 2 := by rw [Finset.card_erase_of_mem hr, _hSc]
  have hi_nmem : i ∉ S.erase r := by simp [S]
  have hj_nmem : j ∉ S.erase r := by simp [S]
  have hr_nmem : r ∉ S.erase r := Finset.notMem_erase r S
  have hrel := fermat_kaehler_relation hq v hsum_v
  have hDa : KaehlerDifferential.D (ZMod p) A (v a) = 0 := by rw [hva, Derivation.map_one_eq_zero]
  have hDi : KaehlerDifferential.D (ZMod p) A (v i) =
      (-invi5) • (v r ^ 5 • KaehlerDifferential.D (ZMod p) A (v r) +
        v j ^ 5 • KaehlerDifferential.D (ZMod p) A (v j) +
        ∑ s ∈ S.erase r, v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s)) := by
    have hsplit : ∑ s : Fin 6, v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s) =
        v i ^ 5 • KaehlerDifferential.D (ZMod p) A (v i) +
        v j ^ 5 • KaehlerDifferential.D (ZMod p) A (v j) +
        v r ^ 5 • KaehlerDifferential.D (ZMod p) A (v r) +
        ∑ s ∈ S.erase r, v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s) := by
      have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
        (fun s ↦ v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s)) (Finset.mem_univ a)
      rw [hDa, smul_zero, add_zero] at h1
      have h2 := Finset.sum_erase_add (Finset.univ.erase a)
        (fun s ↦ v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s))
        (Finset.mem_erase.mpr ⟨h.2.1, Finset.mem_univ i⟩)
      have h3 := Finset.sum_erase_add (fermatCoordinateSet i a)
        (fun s ↦ v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s)) hjmem
      have h4 := Finset.sum_erase_add S
        (fun s ↦ v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s)) hr
      rw [hS_eq_j] at h3
      rw [← h1, ← h2, ← h3, ← h4]; abel
    rw [hsplit] at hrel
    have hvi5 : v i ^ 5 • KaehlerDifferential.D (ZMod p) A (v i) =
        -(v r ^ 5 • KaehlerDifferential.D (ZMod p) A (v r) +
          v j ^ 5 • KaehlerDifferential.D (ZMod p) A (v j) +
          ∑ s ∈ S.erase r, v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s)) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← hrel]; abel
    have hmul5 : invi5 * v i ^ 5 = 1 := by
      change (@Units.val A (ringMonoid A) ui.unit⁻¹) ^ 5 * v i ^ 5 = 1
      rw [← mul_pow, isRingUnit_inv_mul ui, one_pow]
    have hact := congrArg (invi5 • ·) hvi5
    rw [smul_smul, hmul5, one_smul, smul_neg, ← neg_smul] at hact
    exact hact
  apply Subtype.ext
  rw [fermatOmega3_eq_of_one p v htriple_jra hva]
  have hw_init : (fermatWedge p v 3 (((Finset.univ.erase j).erase r).erase a)
      (fermatTripleComplement_card htriple_jra)).val =
      (fermatWedge p v 3 (insert i (S.erase r))
        (by rw [Finset.card_insert_of_notMem hi_nmem, hSr_card])).val := by
    congr 1; simp only [hset_jra]
  have hins_i := fermatWedge_insert_coe p v 2 (S.erase r) hSr_card hi_nmem
    (by rw [Finset.card_insert_of_notMem hi_nmem, hSr_card])
  have hw_i : (fermatWedge p v 3 (insert i (S.erase r))
      (by rw [Finset.card_insert_of_notMem hi_nmem, hSr_card])).val =
      (-1 : ℤ) ^ ((S.erase r).filter (· < i)).card •
        (ExteriorAlgebra.ι A (KaehlerDifferential.D (ZMod p) A (v i)) *
          (fermatWedge p v 2 (S.erase r) hSr_card).val) := by
    rw [hins_i, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  rw [AddSubgroupClass.coe_zsmul, hw_init, hw_i, hDi, map_smul, map_add, map_add, map_sum,
    smul_mul_assoc, add_mul, add_mul, Finset.sum_mul]
  have hsum_zero : ∑ s ∈ S.erase r,
      ExteriorAlgebra.ι A (v s ^ 5 • KaehlerDifferential.D (ZMod p) A (v s)) *
        (fermatWedge p v 2 (S.erase r) hSr_card).val = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [map_smul, smul_mul_assoc, fermatWedge_mul_mem_coe p v 2 (S.erase r) hSr_card hs, smul_zero]
  rw [hsum_zero, add_zero, map_smul, map_smul, smul_mul_assoc, smul_mul_assoc]
  have hins_r := fermatWedge_insert_coe p v 2 (S.erase r) hSr_card hr_nmem
    (by rw [Finset.insert_erase hr, _hSc])
  have hins_j := fermatWedge_insert_coe p v 2 (S.erase r) hSr_card hj_nmem
    (by rw [Finset.card_insert_of_notMem hj_nmem, hSr_card])
  have hset_r_eq : insert r (S.erase r) = (fermatCoordinateSet i a).erase j := by
    rw [Finset.insert_erase hr, hS_eq_j]
  have hcast_r : (fermatWedge p v 3 (insert r (S.erase r))
      (by rw [Finset.insert_erase hr, _hSc])).val =
      (fermatWedge p v 3 ((fermatCoordinateSet i a).erase j)
        (by rw [Finset.card_erase_of_mem hjmem, fermatCoordinateSet_card h.2.1])).val := by
    congr 1; simp only [hset_r_eq]
  have hcast_j : (fermatWedge p v 3 (insert j (S.erase r))
      (by rw [Finset.card_insert_of_notMem hj_nmem, hSr_card])).val =
      (fermatWedge p v 3 ((fermatCoordinateSet i a).erase r)
        (by rw [Finset.card_erase_of_mem hrmem, fermatCoordinateSet_card h.2.1])).val := by
    congr 1; simp only [hS_eq_r]
  rw [hcast_r] at hins_r
  rw [hcast_j] at hins_j
  rw [hins_r, hins_j, smul_add, smul_add, smul_add]
  change _ = _ + _
  congr 1
  · rw [← Int.cast_smul_eq_zsmul A, ← Int.cast_smul_eq_zsmul A, ← Int.cast_smul_eq_zsmul A,
      smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    have hsign := congrArg (fun z : ℤ ↦ (z : A)) (fermatOverlap_replace_sign i j a r h hr)
    push_cast at hsign ⊢
    rw [zsmul_eq_mul]
    calc
      (fermatEpsInt j r a : A) * (-1 : A) ^ ((S.erase r).filter (· < i)).card *
          (-invi5) * v r ^ 5 * (-1 : A) ^ ((S.erase r).filter (· < r)).card =
        -((fermatEpsInt j r a : A) * (-1 : A) ^ ((S.erase r).filter (· < i)).card *
          (-1 : A) ^ ((S.erase r).filter (· < r)).card) * (invi5 * v r ^ 5) := by ring
      _ = -((fermatEpsInt i j a : A) * (invi5 * v r ^ 5)) := by rw [hsign]; ring
  · rw [← Int.cast_smul_eq_zsmul A, ← Int.cast_smul_eq_zsmul A, ← Int.cast_smul_eq_zsmul A,
      smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [zsmul_eq_mul]
    push_cast
    ring

/-- The explicit ordering `ord` of `{r : Fin 6 // r ≠ j}` with `ord 0 = i`,
`ord 1, ord 2, ord 3` the 3 elements of `S = {0..5} \ {i, j, a}`, and `ord 4 = a`. -/
def fermatOverlapOrd {i j a : Fin 6} (h : i ≠ j ∧ i ≠ a ∧ j ≠ a) :
    Fin 5 ≃ {r : Fin 6 // r ≠ j} := by
  let S := ((Finset.univ.erase i).erase j).erase a
  let eS : Fin 3 ≃ ↥S := (S.orderIsoOfFin (fermatTripleComplement_card h)).toEquiv
  let f : Fin 5 → {r : Fin 6 // r ≠ j} := fun m ↦
    if hm0 : m = 0 then ⟨i, h.1⟩
    else if hm4 : m = 4 then ⟨a, h.2.2.symm⟩
    else ⟨(eS ⟨m.val - 1, by omega⟩).val, by
      have hp := (eS ⟨m.val - 1, by omega⟩).property
      simp only [S, Finset.mem_erase] at hp; exact hp.2.1⟩
  have hbij : Function.Bijective f := by
    have hinj : Function.Injective f := by
      intro m₁ m₂ heq
      have hval := congrArg Subtype.val heq
      dsimp only [f] at hval
      by_cases h1 : m₁ = 0
      · rw [dite_eq_left h1] at hval
        by_cases h2 : m₂ = 0
        · exact h1.trans h2.symm
        · rw [dite_eq_right h2] at hval
          by_cases h2' : m₂ = 4
          · rw [dite_eq_left h2'] at hval; exact (h.2.1 hval).elim
          · rw [dite_eq_right h2'] at hval
            have hp := (eS ⟨m₂.val - 1, by omega⟩).property
            simp only [S, Finset.mem_erase] at hp; exact (hp.2.2.1 hval.symm).elim
      · rw [dite_eq_right h1] at hval
        by_cases h1' : m₁ = 4
        · rw [dite_eq_left h1'] at hval
          by_cases h2 : m₂ = 0
          · rw [dite_eq_left h2] at hval; exact (h.2.1 hval.symm).elim
          · rw [dite_eq_right h2] at hval
            by_cases h2' : m₂ = 4
            · exact h1'.trans h2'.symm
            · rw [dite_eq_right h2'] at hval
              have hp := (eS ⟨m₂.val - 1, by omega⟩).property
              simp only [S, Finset.mem_erase] at hp; exact (hp.1 hval.symm).elim
        · rw [dite_eq_right h1'] at hval
          by_cases h2 : m₂ = 0
          · rw [dite_eq_left h2] at hval
            have hp := (eS ⟨m₁.val - 1, by omega⟩).property
            simp only [S, Finset.mem_erase] at hp; exact (hp.2.2.1 hval).elim
          · rw [dite_eq_right h2] at hval
            by_cases h2' : m₂ = 4
            · rw [dite_eq_left h2'] at hval
              have hp := (eS ⟨m₁.val - 1, by omega⟩).property
              simp only [S, Finset.mem_erase] at hp; exact (hp.1 hval).elim
            · rw [dite_eq_right h2'] at hval
              have hfin : (⟨m₁.val - 1, by omega⟩ : Fin 3) = ⟨m₂.val - 1, by omega⟩ :=
                eS.injective (Subtype.ext hval)
              have hnat := congrArg Fin.val hfin
              dsimp only at hnat
              exact Fin.ext (by omega)
    have hcard : Fintype.card (Fin 5) = Fintype.card {r : Fin 6 // r ≠ j} := by
      rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  exact Equiv.ofBijective f hbij

theorem fermatOverlapOrd_zero {i j a : Fin 6} (h : i ≠ j ∧ i ≠ a ∧ j ≠ a) :
    (fermatOverlapOrd h 0).val = i := by
  simp [fermatOverlapOrd]

theorem fermatOverlapOrd_four {i j a : Fin 6} (h : i ≠ j ∧ i ≠ a ∧ j ≠ a) :
    (fermatOverlapOrd h 4).val = a := by
  simp [fermatOverlapOrd]

theorem fermatOverlapOrd_mem_S {i j a : Fin 6} (h : i ≠ j ∧ i ≠ a ∧ j ≠ a)
    {m : Fin 5} (hm0 : m ≠ 0) (hm4 : m ≠ 4) :
    (fermatOverlapOrd h m).val ∈ ((Finset.univ.erase i).erase j).erase a := by
  dsimp only [fermatOverlapOrd, Equiv.ofBijective_apply]
  rw [dite_eq_right hm0, dite_eq_right hm4]
  exact (((((Finset.univ.erase i).erase j).erase a).orderIsoOfFin
    (fermatTripleComplement_card h)).toEquiv ⟨m.val - 1, by omega⟩).property

private theorem fermat_stage_order_partition (j : Fin 6)
    (ord : Fin 5 ≃ {r : Fin 6 // r ≠ j}) (m : Fin 5) :
    let r := (ord m).val
    let S_lt : Finset (Fin 6) := (Finset.univ.filter (· < m)).image (fun t ↦ (ord t).val)
    let S_gt : Finset (Fin 6) := (Finset.univ.filter (m < ·)).image (fun t ↦ (ord t).val)
    S_lt ∪ S_gt = (Finset.univ.erase j).erase r := by
  intro r S_lt S_gt
  have hord_inj : Function.Injective (fun t : Fin 5 ↦ (ord t).val) :=
    fun t₁ t₂ h ↦ ord.injective (Subtype.ext h)
  ext s
  simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨fun heq ↦ ne_of_lt ht (hord_inj heq), (ord t).property⟩
    · exact ⟨fun heq ↦ ne_of_gt ht (hord_inj heq), (ord t).property⟩
  · rintro ⟨hsr, hsj⟩
    let t := ord.symm ⟨s, hsj⟩
    have hts : (ord t).val = s := congrArg Subtype.val (ord.apply_symm_apply ⟨s, hsj⟩)
    have hne : t ≠ m := fun heq ↦ hsr (by rw [← hts, heq])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨t, hlt, hts⟩
    · exact Or.inr ⟨t, hgt, hts⟩

/-- Pure combinatorial evaluation of a single stage `m : Fin 5` (`m < 4`) of the overlap Cartier sum. -/
theorem fermat_stage_sum_eval {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (j : Fin 6) (ord : Fin 5 ≃ {r : Fin 6 // r ≠ j}) (m : Fin 5) :
    let b := fermatB q e
    let Nj := fermatN q e j
    let r := (ord m).val
    let S_lt : Finset (Fin 6) := (Finset.univ.filter (· < m)).image (fun t ↦ (ord t).val)
    let S_gt : Finset (Fin 6) := (Finset.univ.filter (m < ·)).image (fun t ↦ (ord t).val)
    let stageSet := (finsetCompositions (Finset.univ.erase j) Nj).filter
      (fun c ↦ (∀ t : Fin 5, t < m → c (ord t).val = b (ord t).val) ∧ c r < b r ∧
        ∀ s ∈ S_gt, c s ≤ b s)
    (∑ c ∈ stageSet,
      ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r + c r) *
        (Nat.multinomial (Finset.univ.erase j) c : ZMod p) *
        (Nat.multinomial S_gt (fun s ↦ b s - c s) : ZMod p) *
        ((6 : ZMod p) * ((c r : ZMod p) - (b r : ZMod p)))⁻¹) =
      if ∑ s ∈ S_lt, b s ≤ Nj ∧ Nj < ∑ s ∈ S_lt, b s + b r then
        -(fermatMultinomial p e : ZMod p)
      else 0 := by
  intro b Nj r S_lt S_gt stageSet
  have hjr : j ≠ r := (ord m).property.symm
  have hord_inj : Function.Injective (fun t : Fin 5 ↦ (ord t).val) :=
    fun t₁ t₂ h ↦ ord.injective (Subtype.ext h)
  have hsep : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hs2
    have := hord_inj heq
    subst this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    exact lt_asymm ht₁ ht₂
  have hdisj : S_lt ∪ S_gt = (Finset.univ.erase j).erase r :=
    fermat_stage_order_partition j ord m
  have hNj_eq : Nj = p - 2 - b j := by
    have h : Nj + b j = p - 2 := fermatN_add_fermatB hq e he j
    omega
  have hNj_lt : Nj < p := fermatN_lt_prime hq e he j
  have hbr_lt : b r < p := (scaled_exponent_bounds hq e he r).2
  have hsum_b_lt_r : ∑ s ∈ S_lt, b s + b r + ∑ s ∈ S_gt, b s = Nj + p := by
    have h1 : ∑ s ∈ Finset.univ.erase j, b s = Nj + p := fermatB_sum_erase hq e hsum he j
    have h2 := Finset.sum_erase_add (Finset.univ.erase j) b
      (Finset.mem_erase.mpr ⟨hjr.symm, Finset.mem_univ r⟩)
    rw [← hdisj, Finset.sum_union hsep] at h2
    omega
  by_cases hle : ∑ s ∈ S_lt, b s ≤ Nj
  · let M := Nj - ∑ s ∈ S_lt, b s
    let B := ∑ s ∈ S_gt, b s
    have hM_add : M + ∑ s ∈ S_lt, b s = Nj := Nat.sub_add_cancel hle
    have hB_eq : B + b r = M + p := by omega
    have hfiber : ∀ c ∈ stageSet, c r ∈ Finset.range (min (M + 1) (b r)) := by
      intro c hc
      obtain ⟨hcomp, hlt_eq, hcr_lt, _⟩ := Finset.mem_filter.mp hc
      have hsum_c := (mem_finsetCompositions.mp hcomp).2
      have hsub_lt : S_lt ⊆ Finset.univ.erase j := by
        intro s hs; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
        exact Finset.mem_erase.mpr ⟨(ord t).property, Finset.mem_univ _⟩
      have hr_nmem_lt : r ∉ S_lt := by
        intro hr'; obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hr'
        have := hord_inj heq; subst this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact lt_irrefl _ ht
      have hsub_lt_r : insert r S_lt ⊆ Finset.univ.erase j :=
        Finset.insert_subset (Finset.mem_erase.mpr ⟨hjr.symm, Finset.mem_univ r⟩) hsub_lt
      have hle_sum : c r + ∑ s ∈ S_lt, b s ≤ Nj := by
        have hlt_c : ∑ s ∈ S_lt, c s = ∑ s ∈ S_lt, b s := by
          apply Finset.sum_congr rfl
          intro s hs
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
          exact hlt_eq t (Finset.mem_filter.mp ht).2
        rw [← hlt_c, ← Finset.sum_insert hr_nmem_lt, ← hsum_c]
        exact Finset.sum_le_sum_of_subset hsub_lt_r
      exact Finset.mem_range.mpr (lt_min (by omega) hcr_lt)
    rw [← Finset.sum_fiberwise_of_maps_to hfiber]
    have hfiber_eval : ∀ k ∈ Finset.range (min (M + 1) (b r)),
        (∑ c ∈ stageSet.filter (fun c ↦ c r = k),
          ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r + c r) *
            (Nat.multinomial (Finset.univ.erase j) c : ZMod p) *
            (Nat.multinomial S_gt (fun s ↦ b s - c s) : ZMod p) *
            ((6 : ZMod p) * ((c r : ZMod p) - (b r : ZMod p)))⁻¹) =
        ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r) *
          (Nj.factorial : ZMod p) *
          ((6 : ZMod p) * (∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p)))⁻¹ *
          ((-1 : ZMod p) ^ k * ((k.factorial : ZMod p) * ((M - k).factorial : ZMod p))⁻¹ *
            ((B - (M - k)).factorial : ZMod p) * ((B.choose (M - k) : ℕ) : ZMod p) *
            ((M - k).factorial : ZMod p) * ((k : ZMod p) - (b r : ZMod p))⁻¹) := by
      intro k hk
      have hk_le_M : k ≤ M := by have := Finset.mem_range.mp hk; omega
      have hk_lt_br : k < b r := by have := Finset.mem_range.mp hk; omega
      have hsum_gt_len : ∑ s ∈ S_gt, b s ≥ M - k := by omega
      let gtSet := (finsetCompositions S_gt (M - k)).filter (fun f ↦ ∀ s ∈ S_gt, f s ≤ b s)
      have hbij_gt :
          (∑ c ∈ stageSet.filter (fun c ↦ c r = k),
            ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r + c r) *
              (Nat.multinomial (Finset.univ.erase j) c : ZMod p) *
              (Nat.multinomial S_gt (fun s ↦ b s - c s) : ZMod p) *
              ((6 : ZMod p) * ((c r : ZMod p) - (b r : ZMod p)))⁻¹) =
          (∑ f ∈ gtSet,
            ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r) *
              (Nj.factorial : ZMod p) *
              ((6 : ZMod p) * (∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p)))⁻¹ *
              ((-1 : ZMod p) ^ k * ((k.factorial : ZMod p))⁻¹ *
                ((B - (M - k)).factorial : ZMod p) *
                ((k : ZMod p) - (b r : ZMod p))⁻¹ *
                (∏ s ∈ S_gt, ((b s).choose (f s) : ZMod p)))) := by
        refine Finset.sum_bij (fun c _ s ↦ if s ∈ S_gt then c s else 0) ?_ ?_ ?_ ?_
        · intro c hc
          obtain ⟨hstage, hcrk⟩ := Finset.mem_filter.mp hc
          obtain ⟨hcomp, hlt_eq, _, hgt_le⟩ := Finset.mem_filter.mp hstage
          refine Finset.mem_filter.mpr ⟨mem_finsetCompositions.mpr ⟨fun s hs ↦ by simp [hs], ?_⟩, ?_⟩
          · have hsum_c := (mem_finsetCompositions.mp hcomp).2
            have h2 := Finset.sum_erase_add (Finset.univ.erase j) c
              (Finset.mem_erase.mpr ⟨hjr.symm, Finset.mem_univ r⟩)
            rw [← hdisj, Finset.sum_union hsep, hsum_c, hcrk] at h2
            have hlt_c : ∑ s ∈ S_lt, c s = ∑ s ∈ S_lt, b s := by
              apply Finset.sum_congr rfl
              intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
              exact hlt_eq t (Finset.mem_filter.mp ht).2
            rw [hlt_c] at h2
            have hsum_ite : ∑ s ∈ S_gt, (if s ∈ S_gt then c s else 0) = ∑ s ∈ S_gt, c s :=
              Finset.sum_congr rfl fun s hs ↦ ite_eq_left hs
            rw [hsum_ite]; omega
          · intro s hs; dsimp only; rw [ite_eq_left hs]; exact hgt_le s hs
        · intro c₁ hc₁ c₂ hc₂ heq
          obtain ⟨hstage₁, hcrk₁⟩ := Finset.mem_filter.mp hc₁
          obtain ⟨hcomp₁, hlt_eq₁, _, _⟩ := Finset.mem_filter.mp hstage₁
          obtain ⟨hstage₂, hcrk₂⟩ := Finset.mem_filter.mp hc₂
          obtain ⟨hcomp₂, hlt_eq₂, _, _⟩ := Finset.mem_filter.mp hstage₂
          funext s
          by_cases hsj : s = j
          · subst hsj
            rw [(mem_finsetCompositions.mp hcomp₁).1 s (by simp),
              (mem_finsetCompositions.mp hcomp₂).1 s (by simp)]
          · by_cases hsr : s = r
            · subst hsr; exact hcrk₁.trans hcrk₂.symm
            · have hmem : s ∈ S_lt ∪ S_gt := by rw [hdisj]; simp [hsj, hsr]
              rcases Finset.mem_union.mp hmem with hslt | hsgt
              · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hslt
                exact (hlt_eq₁ t (Finset.mem_filter.mp ht).2).trans
                  (hlt_eq₂ t (Finset.mem_filter.mp ht).2).symm
              · have := congrFun heq s
                simpa only [ite_eq_left hsgt] using this
        · intro f hf
          obtain ⟨hfcomp, hfle⟩ := Finset.mem_filter.mp hf
          let c : Fin 6 → ℕ := fun s ↦
            if s = r then k else if s ∈ S_lt then b s else if s ∈ S_gt then f s else 0
          have hc_lt : ∀ t : Fin 5, t < m → c (ord t).val = b (ord t).val := by
            intro t ht
            have hne : (ord t).val ≠ r := fun heq ↦ ne_of_lt ht (hord_inj heq)
            have hmem : (ord t).val ∈ S_lt :=
              Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩, rfl⟩
            simp only [c, ite_eq_right hne, ite_eq_left hmem]
          have hc_gt : ∀ s ∈ S_gt, c s = f s := by
            intro s hs
            have hne_r : s ≠ r := by
              have h := hdisj ▸ Finset.mem_union_right S_lt hs
              exact (Finset.mem_erase.mp h).1
            have hnmem_lt : s ∉ S_lt := Finset.disjoint_right.mp hsep hs
            simp only [c, ite_eq_right hne_r, ite_eq_right hnmem_lt, ite_eq_left hs]
          have hc_comp : c ∈ finsetCompositions (Finset.univ.erase j) Nj := by
            refine mem_finsetCompositions.mpr ⟨?_, ?_⟩
            · intro s hs
              have hsj : s = j := by simpa using hs
              rw [hsj]
              have hne_r : j ≠ r := hjr
              have hnmem_lt : j ∉ S_lt := by
                intro h'; have := hdisj ▸ Finset.mem_union_left S_gt h'; simp at this
              have hnmem_gt : j ∉ S_gt := by
                intro h'; have := hdisj ▸ Finset.mem_union_right S_lt h'; simp at this
              simp only [c, ite_eq_right hne_r, ite_eq_right hnmem_lt, ite_eq_right hnmem_gt]
            · have h2 := Finset.sum_erase_add (Finset.univ.erase j) c
                (Finset.mem_erase.mpr ⟨hjr.symm, Finset.mem_univ r⟩)
              rw [← hdisj, Finset.sum_union hsep] at h2
              have hsum_lt : ∑ s ∈ S_lt, c s = ∑ s ∈ S_lt, b s := by
                apply Finset.sum_congr rfl
                intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
                exact hc_lt t (Finset.mem_filter.mp ht).2
              have hsum_gt : ∑ s ∈ S_gt, c s = M - k := by
                rw [Finset.sum_congr rfl hc_gt, (mem_finsetCompositions.mp hfcomp).2]
              have hcr : c r = k := by simp [c]
              rw [hsum_lt, hsum_gt, hcr] at h2
              omega
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨hc_comp, hc_lt, by simp [c, hk_lt_br], fun s hs ↦ by rw [hc_gt s hs]; exact hfle s hs⟩,
            by simp [c]⟩, ?_⟩
          funext s
          by_cases hs : s ∈ S_gt
          · rw [ite_eq_left hs, hc_gt s hs]
          · rw [ite_eq_right hs, (mem_finsetCompositions.mp hfcomp).1 s hs]
        · intro c hc
          obtain ⟨hstage, hcrk⟩ := Finset.mem_filter.mp hc
          obtain ⟨hcomp, hlt_eq, _, hgt_le⟩ := Finset.mem_filter.mp hstage
          have hlt_c : ∀ s ∈ S_lt, c s = b s := by
            intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
            exact hlt_eq t (Finset.mem_filter.mp ht).2
          have hsum_c := (mem_finsetCompositions.mp hcomp).2
          have hsum_gt_c : ∑ s ∈ S_gt, c s = M - k := by
            have h2 := Finset.sum_erase_add (Finset.univ.erase j) c
              (Finset.mem_erase.mpr ⟨hjr.symm, Finset.mem_univ r⟩)
            rw [← hdisj, Finset.sum_union hsep, hsum_c, hcrk] at h2
            have hlt_sum : ∑ s ∈ S_lt, c s = ∑ s ∈ S_lt, b s := Finset.sum_congr rfl hlt_c
            rw [hlt_sum] at h2
            omega
          have hsum_diff : ∑ s ∈ S_gt, (b s - c s) = B - (M - k) := by
            have h1 : ∑ s ∈ S_gt, (b s - c s) + ∑ s ∈ S_gt, c s = ∑ s ∈ S_gt, b s := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun s hs ↦ Nat.sub_add_cancel (hgt_le s hs)
            rw [hsum_gt_c] at h1
            change ∑ s ∈ S_gt, (b s - c s) + (M - k) = B at h1
            omega
          have hfac_nz : ∀ n < p, (n.factorial : ZMod p) ≠ 0 := by
            intro n hn
            rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial, not_le]
            exact hn
          have hprod_c_nz : (∏ s ∈ Finset.univ.erase j, ((c s).factorial : ZMod p)) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro s hs
            have hle_nj : c s ≤ Nj := hsum_c ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hs
            exact hfac_nz (c s) (lt_of_le_of_lt hle_nj hNj_lt)
          have hprod_diff_nz : (∏ s ∈ S_gt, (((b s - c s).factorial : ZMod p))) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro s _
            exact hfac_nz (b s - c s)
              (lt_of_le_of_lt (Nat.sub_le _ _) (scaled_exponent_bounds hq e he s).2)
          have hmult1 : (Nat.multinomial (Finset.univ.erase j) c : ZMod p) =
              (Nj.factorial : ZMod p) *
                (∏ s ∈ Finset.univ.erase j, ((c s).factorial : ZMod p))⁻¹ := by
            have hm := Nat.multinomial_spec (Finset.univ.erase j) c
            rw [hsum_c] at hm
            have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hm
            push_cast at hcast
            apply mul_right_cancel₀ hprod_c_nz
            rw [mul_assoc, inv_mul_cancel₀ hprod_c_nz, mul_one, mul_comm, hcast]
          have hmult2 : (Nat.multinomial S_gt (fun s ↦ b s - c s) : ZMod p) =
              ((B - (M - k)).factorial : ZMod p) *
                (∏ s ∈ S_gt, (((b s - c s).factorial : ZMod p)))⁻¹ := by
            have hm := Nat.multinomial_spec S_gt (fun s ↦ b s - c s)
            rw [hsum_diff] at hm
            have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hm
            push_cast at hcast
            apply mul_right_cancel₀ hprod_diff_nz
            rw [mul_assoc, inv_mul_cancel₀ hprod_diff_nz, mul_one, mul_comm, hcast]
          have hprod_choose : (∏ s ∈ S_gt, ((b s).choose (if s ∈ S_gt then c s else 0) : ZMod p)) *
              ((∏ s ∈ S_gt, ((c s).factorial : ZMod p)) *
                (∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p))) =
              ∏ s ∈ S_gt, ((b s).factorial : ZMod p) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl
            intro s hs
            rw [ite_eq_left hs]
            have hc_spec := Nat.choose_mul_factorial_mul_factorial (hgt_le s hs)
            have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hc_spec
            push_cast at hcast
            linear_combination hcast
          have hprod_c_split : (∏ s ∈ Finset.univ.erase j, ((c s).factorial : ZMod p)) =
              (k.factorial : ZMod p) *
                (∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                (∏ s ∈ S_gt, ((c s).factorial : ZMod p)) := by
            rw [← Finset.mul_prod_erase (Finset.univ.erase j) _
              (Finset.mem_erase.mpr ⟨hjr.symm, Finset.mem_univ r⟩),
              ← hdisj, Finset.prod_union hsep, hcrk,
              Finset.prod_congr rfl fun s hs ↦ by rw [hlt_c s hs]]
            ring
          have hprod_b_split : (∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p)) =
              (∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                (∏ s ∈ S_gt, ((b s).factorial : ZMod p)) := by
            rw [← hdisj, Finset.prod_union hsep]
          have hchoose_eq :
              (∏ s ∈ Finset.univ.erase j, ((c s).factorial : ZMod p))⁻¹ *
                (∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p))⁻¹ =
              (∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p))⁻¹ *
                (k.factorial : ZMod p)⁻¹ *
                (∏ s ∈ S_gt, ((b s).choose (if s ∈ S_gt then c s else 0) : ZMod p)) := by
            have hprod_c_gt_nz : (∏ s ∈ S_gt, ((c s).factorial : ZMod p)) ≠ 0 := by
              rw [Finset.prod_ne_zero_iff]
              intro s hs
              exact hfac_nz (c s) (lt_of_le_of_lt (hgt_le s hs) (scaled_exponent_bounds hq e he s).2)
            have hk_nz : (k.factorial : ZMod p) ≠ 0 := hfac_nz k (lt_trans hk_lt_br hbr_lt)
            have hprod_b_lt_nz : (∏ s ∈ S_lt, ((b s).factorial : ZMod p)) ≠ 0 := by
              rw [Finset.prod_ne_zero_iff]
              intro s _; exact hfac_nz (b s) (scaled_exponent_bounds hq e he s).2
            have hprod_b_gt_nz : (∏ s ∈ S_gt, ((b s).factorial : ZMod p)) ≠ 0 := by
              rw [Finset.prod_ne_zero_iff]
              intro s _; exact hfac_nz (b s) (scaled_exponent_bounds hq e he s).2
            rw [hprod_c_split, hprod_b_split]
            apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hk_nz hprod_b_lt_nz) hprod_c_gt_nz)
            apply mul_left_cancel₀ hprod_diff_nz
            apply mul_left_cancel₀ (mul_ne_zero hprod_b_lt_nz hprod_b_gt_nz)
            have hinv1 : (k.factorial : ZMod p) * (∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                (∏ s ∈ S_gt, ((c s).factorial : ZMod p)) *
                ((k.factorial : ZMod p) * (∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                  (∏ s ∈ S_gt, ((c s).factorial : ZMod p)))⁻¹ = 1 :=
              mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hk_nz hprod_b_lt_nz) hprod_c_gt_nz)
            have hinv2 : (∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p)) *
                (∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p))⁻¹ = 1 :=
              mul_inv_cancel₀ hprod_diff_nz
            have hinv3 : ((∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                (∏ s ∈ S_gt, ((b s).factorial : ZMod p))) *
                ((∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                  (∏ s ∈ S_gt, ((b s).factorial : ZMod p)))⁻¹ = 1 :=
              mul_inv_cancel₀ (mul_ne_zero hprod_b_lt_nz hprod_b_gt_nz)
            have hinv4 : (k.factorial : ZMod p) * (k.factorial : ZMod p)⁻¹ = 1 :=
              mul_inv_cancel₀ hk_nz
            calc
              ((∏ s ∈ S_lt, ((b s).factorial : ZMod p)) * (∏ s ∈ S_gt, ((b s).factorial : ZMod p))) *
                  ((∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p)) *
                    ((k.factorial : ZMod p) * (∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                        (∏ s ∈ S_gt, ((c s).factorial : ZMod p)) *
                      (((k.factorial : ZMod p) * (∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                          (∏ s ∈ S_gt, ((c s).factorial : ZMod p)))⁻¹ *
                        (∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p))⁻¹))) =
                ((∏ s ∈ S_lt, ((b s).factorial : ZMod p)) * (∏ s ∈ S_gt, ((b s).factorial : ZMod p))) *
                  (((k.factorial : ZMod p) * (∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                      (∏ s ∈ S_gt, ((c s).factorial : ZMod p)) *
                    ((k.factorial : ZMod p) * (∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                      (∏ s ∈ S_gt, ((c s).factorial : ZMod p)))⁻¹) *
                    ((∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p)) *
                      (∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p))⁻¹)) := by ring
              _ = (∏ s ∈ S_lt, ((b s).factorial : ZMod p)) * (∏ s ∈ S_gt, ((b s).factorial : ZMod p)) := by
                rw [hinv1, hinv2, mul_one, mul_one]
              _ = (∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                    ((∏ s ∈ S_gt, ((b s).choose (if s ∈ S_gt then c s else 0) : ZMod p)) *
                      ((∏ s ∈ S_gt, ((c s).factorial : ZMod p)) *
                        (∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p)))) := by rw [hprod_choose]
              _ = ((∏ s ∈ S_lt, ((b s).factorial : ZMod p)) * (∏ s ∈ S_gt, ((b s).factorial : ZMod p)) *
                    ((∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                      (∏ s ∈ S_gt, ((b s).factorial : ZMod p)))⁻¹) *
                  ((k.factorial : ZMod p) * (k.factorial : ZMod p)⁻¹) *
                  ((∏ s ∈ S_lt, ((b s).factorial : ZMod p)) *
                    (∏ s ∈ S_gt, ((c s).factorial : ZMod p)) *
                    (∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p)) *
                    (∏ s ∈ S_gt, ((b s).choose (if s ∈ S_gt then c s else 0) : ZMod p))) := by
                rw [hinv3, hinv4, one_mul, one_mul]; ring
              _ = _ := by ring
          rw [hcrk, pow_add, hmult1, hmult2, mul_inv, mul_inv]
          calc
            ((e j : ZMod p) - 5) * ((-1 : ZMod p) ^ (Nj + p - b r) * (-1 : ZMod p) ^ k) *
                ((Nj.factorial : ZMod p) * (∏ s ∈ Finset.univ.erase j, ((c s).factorial : ZMod p))⁻¹) *
                (((B - (M - k)).factorial : ZMod p) * (∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p))⁻¹) *
                ((6 : ZMod p)⁻¹ * ((k : ZMod p) - (b r : ZMod p))⁻¹) =
              ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r) * (Nj.factorial : ZMod p) *
                (6 : ZMod p)⁻¹ * (-1 : ZMod p) ^ k * ((B - (M - k)).factorial : ZMod p) *
                ((k : ZMod p) - (b r : ZMod p))⁻¹ *
                ((∏ s ∈ Finset.univ.erase j, ((c s).factorial : ZMod p))⁻¹ *
                  (∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p))⁻¹) := by ring
            _ = _ := by rw [hchoose_eq]; ring
      rw [hbij_gt, ← Finset.mul_sum, ← Finset.mul_sum]
      have hvand : (∑ f ∈ gtSet, ∏ s ∈ S_gt, ((b s).choose (f s) : ZMod p)) =
          ((B.choose (M - k) : ℕ) : ZMod p) := by
        have hv := multinomial_vandermonde S_gt b (M - k)
        have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hv
        push_cast at hcast
        rw [← hcast]
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro f hf hnot
        have hex : ∃ s ∈ S_gt, b s < f s := by
          by_contra hall
          push Not at hall
          exact hnot (Finset.mem_filter.mpr ⟨hf, hall⟩)
        obtain ⟨s, hs, hlt⟩ := hex
        exact Finset.prod_eq_zero hs (by rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero])
      rw [hvand]
      have hMk_nz : ((M - k).factorial : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial, not_le]
        omega
      have hinv_Mk : ((M - k).factorial : ZMod p)⁻¹ * ((M - k).factorial : ZMod p) = 1 :=
        inv_mul_cancel₀ hMk_nz
      rw [mul_inv (k.factorial : ZMod p)]
      calc
        ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r) * (Nj.factorial : ZMod p) *
            ((6 : ZMod p) * ∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p))⁻¹ *
            (((-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹ * ((B - (M - k)).factorial : ZMod p) *
              ((k : ZMod p) - (b r : ZMod p))⁻¹) * (B.choose (M - k) : ZMod p)) =
          ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r) * (Nj.factorial : ZMod p) *
            ((6 : ZMod p) * ∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p))⁻¹ *
            ((-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹ *
              (((M - k).factorial : ZMod p)⁻¹ * ((M - k).factorial : ZMod p)) *
              ((B - (M - k)).factorial : ZMod p) * (B.choose (M - k) : ZMod p) *
              ((k : ZMod p) - (b r : ZMod p))⁻¹) := by rw [hinv_Mk]; ring
        _ = _ := by ring
    rw [Finset.sum_congr rfl hfiber_eval]
    by_cases hM_lt : M < b r
    · have hcond : ∑ s ∈ S_lt, b s ≤ Nj ∧ Nj < ∑ s ∈ S_lt, b s + b r := ⟨hle, by omega⟩
      rw [ite_eq_left hcond]
      have hmin : min (M + 1) (b r) = M + 1 := Nat.min_eq_left (by omega)
      rw [hmin, ← Finset.mul_sum]
      have hB_lt : B < p := by omega
      have hM_lt_p : M < p := by omega
      have hM_fac_nz : (M.factorial : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial, not_le]
        exact hM_lt_p
      have hterm_simp : ∀ k ∈ Finset.range (M + 1),
          (-1 : ZMod p) ^ k * ((k.factorial : ZMod p) * ((M - k).factorial : ZMod p))⁻¹ *
            ((B - (M - k)).factorial : ZMod p) * (B.choose (M - k) : ZMod p) *
            ((M - k).factorial : ZMod p) * ((k : ZMod p) - (b r : ZMod p))⁻¹ =
          (B.factorial : ZMod p) * (M.factorial : ZMod p)⁻¹ *
            ((-1 : ZMod p) ^ k * (M.choose k : ZMod p) * ((k : ZMod p) - (b r : ZMod p))⁻¹) := by
        intro k hk
        have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hMkB : M - k ≤ B := by omega
        have hBch := congrArg (fun n : ℕ ↦ (n : ZMod p))
          (Nat.choose_mul_factorial_mul_factorial hMkB)
        push_cast at hBch
        have hMch := congrArg (fun n : ℕ ↦ (n : ZMod p))
          (Nat.choose_mul_factorial_mul_factorial hkM)
        push_cast at hMch
        have hk_nz : (k.factorial : ZMod p) ≠ 0 := by
          rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial, not_le]; omega
        have hMk_nz : ((M - k).factorial : ZMod p) ≠ 0 := by
          rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial, not_le]; omega
        have hch_inv : ((k.factorial : ZMod p) * ((M - k).factorial : ZMod p))⁻¹ =
            (M.factorial : ZMod p)⁻¹ * (M.choose k : ZMod p) := by
          apply mul_left_cancel₀ (mul_ne_zero hk_nz hMk_nz)
          apply mul_left_cancel₀ hM_fac_nz
          have h1 := mul_inv_cancel₀ (mul_ne_zero hk_nz hMk_nz)
          have h2 := mul_inv_cancel₀ hM_fac_nz
          calc
            (M.factorial : ZMod p) *
                (((k.factorial : ZMod p) * ((M - k).factorial : ZMod p)) *
                  ((k.factorial : ZMod p) * ((M - k).factorial : ZMod p))⁻¹) =
              (M.factorial : ZMod p) := by rw [h1, mul_one]
            _ = (M.choose k : ZMod p) * (k.factorial : ZMod p) * ((M - k).factorial : ZMod p) := hMch.symm
            _ = ((M.factorial : ZMod p) * (M.factorial : ZMod p)⁻¹) *
                ((k.factorial : ZMod p) * ((M - k).factorial : ZMod p) * (M.choose k : ZMod p)) := by
                rw [h2, one_mul]; ring
            _ = _ := by ring
        rw [hch_inv]
        calc
          (-1 : ZMod p) ^ k * ((M.factorial : ZMod p)⁻¹ * (M.choose k : ZMod p)) *
              ((B - (M - k)).factorial : ZMod p) * (B.choose (M - k) : ZMod p) *
              ((M - k).factorial : ZMod p) * ((k : ZMod p) - (b r : ZMod p))⁻¹ =
            ((B.choose (M - k) : ZMod p) * ((M - k).factorial : ZMod p) *
              ((B - (M - k)).factorial : ZMod p)) *
              (M.factorial : ZMod p)⁻¹ *
              ((-1 : ZMod p) ^ k * (M.choose k : ZMod p) * ((k : ZMod p) - (b r : ZMod p))⁻¹) := by ring
          _ = _ := by rw [hBch]
      rw [Finset.sum_congr rfl hterm_simp, ← Finset.mul_sum]
      have hM_act : M + ∑ s ∈ S_lt, (e s + 1) * q = p - 2 - (e j + 1) * q := by
        simpa only [b, fermatB, hNj_eq] using hM_add
      have hact := fermat_active_stage_sum hq e hsum he j r hjr S_lt S_gt hdisj hsep M hM_act hM_lt
      dsimp only at hact
      rw [← hact]
      have hNj_def : p - 2 - (e j + 1) * q = Nj := hNj_eq.symm
      have hB_def : ∑ s ∈ S_gt, (e s + 1) * q = B := rfl
      have hbr_def : (e r + 1) * q = b r := rfl
      have hprod_def : ((∏ s ∈ (Finset.univ.erase j).erase r, ((e s + 1) * q).factorial : ℕ) : ZMod p) =
          ∏ s ∈ (Finset.univ.erase j).erase r, ((b s).factorial : ZMod p) := by
        rw [Nat.cast_prod]; rfl
      rw [hNj_def, hB_def, hbr_def, hprod_def, mul_inv, mul_inv, mul_inv]
      ring
    · have hnot : ¬ (∑ s ∈ S_lt, b s ≤ Nj ∧ Nj < ∑ s ∈ S_lt, b s + b r) := by omega
      rw [ite_eq_right hnot]
      apply Finset.sum_eq_zero
      intro k hk
      have hk_lt_br : k < b r := (lt_min_iff.mp (Finset.mem_range.mp hk)).2
      have hB_ge_p : p ≤ B := by omega
      have hMk_lt_p : M - k < p := by omega
      have hdiff_lt_p : B - (M - k) < p := by omega
      have hch0 : (B.choose (M - k) : ZMod p) = 0 :=
        choose_mod_p_eq_zero hMk_lt_p hdiff_lt_p hB_ge_p
      rw [hch0]
      ring
  · have hnot : ¬ (∑ s ∈ S_lt, b s ≤ Nj ∧ Nj < ∑ s ∈ S_lt, b s + b r) := fun h ↦ hle h.1
    rw [ite_eq_right hnot]
    apply Finset.sum_eq_zero
    intro c hc
    exfalso
    obtain ⟨hcomp, hlt_eq, _, _⟩ := Finset.mem_filter.mp hc
    have hsum_c := (mem_finsetCompositions.mp hcomp).2
    have hsub_lt : S_lt ⊆ Finset.univ.erase j := by
      intro s hs; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_erase.mpr ⟨(ord t).property, Finset.mem_univ _⟩
    have hlt_c : ∑ s ∈ S_lt, c s = ∑ s ∈ S_lt, b s := by
      apply Finset.sum_congr rfl
      intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact hlt_eq t (Finset.mem_filter.mp ht).2
    have hle' : ∑ s ∈ S_lt, b s ≤ Nj := by
      rw [← hlt_c, ← hsum_c]
      exact Finset.sum_le_sum_of_subset hsub_lt
    exact hle hle'

/-- Helper: `e_s + 6 * b_s = p * e_s + (p - 1)`. -/
private theorem fermat_e_add_six_b {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (s : Fin 6) :
    e s + 6 * fermatB q e s = p * e s + (p - 1) := by
  unfold fermatB
  have hp1 : p - 1 = 6 * q := by omega
  rw [hp1, hq]; ring

/-- Helper: `(e_r + 6 * c_r + 1 : ZMod p) = 6 * (c_r - b_r)`. -/
private theorem fermat_weight_eq_six_sub {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (r : Fin 6) (cr : ℕ) :
    ((e r + 6 * cr + 1 : ℕ) : ZMod p) =
      (6 : ZMod p) * ((cr : ZMod p) - (fermatB q e r : ZMod p)) := by
  have h6q : (6 : ZMod p) * (q : ZMod p) = -1 := by
    have : ((6 * q + 1 : ℕ) : ZMod p) = 0 := by rw [← hq, CharP.cast_eq_zero]
    push_cast at this; linear_combination this
  unfold fermatB
  push_cast
  linear_combination ((e r : ZMod p) + 1) * h6q

private theorem fermat_exponent_fill {p x b c : ℕ}
    (h : x + 6 * b = p * x + (p - 1)) (hc : c ≤ b) :
    x + 6 * c + 6 * (b - c) = p * x + (p - 1) := by
  omega

private theorem fermat_exponent_fill_succ {p x b c : ℕ}
    (h : x + 6 * b = p * x + (p - 1)) (hc : c < b) :
    x + 6 * c + 6 + 6 * (b - c - 1) = p * x + (p - 1) := by
  omega

/-- Pure polynomial `polyCartier` evaluation for `m = 0`, `c i < b i`. -/
theorem fermatOverlap_polyCartier_m0_lt {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (ia : FermatChartIndex) {j : Fin 6} (hij : ia.val.1 ≠ j) (hja : j ≠ ia.val.2)
    (c : Fin 6 → ℕ) (hc : c ∈ finsetCompositions (Finset.univ.erase j) (fermatN q e j))
    (hci_lt : c ia.val.1 < fermatB q e ia.val.1) :
    let i := ia.val.1
    let a := ia.val.2
    let b := fermatB q e
    let S := ((Finset.univ.erase i).erase j).erase a
    let S_gt := insert a S
    let hjmem : j ∈ fermatCoordinateSet i a :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩
    let m_j : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
    let S_j : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m_j, by
      change (Finset.univ.erase m_j).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m_j), Finset.card_fin]⟩
    let a_exp : Fin 4 → ℕ := fun u ↦
      if u = m_j then 0 else e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val
    let K := p - b i + c i
    polyCartier (ZMod p) p 4 3
      ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp) (1 : ZMod p) *
          (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) ^ K) •
        polyFormBasis (ZMod p) 4 3 S_j) =
      if ∀ s ∈ S_gt, c s ≤ b s then
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun u : Fin 4 ↦
            if u = m_j then 0 else e (fermatCoordinateEquiv ia u).val)
          (Nat.multinomial S_gt (fun s ↦ b s - c s) : ZMod p) •
          polyFormBasis (ZMod p) 4 3 S_j
      else 0 := by
  intro i a b S S_gt hjmem m_j S_j a_exp K
  have hci_lt' : c i < b i := hci_lt
  have hsum_c : ∑ s ∈ Finset.univ.erase j, c s = fermatN q e j := (mem_finsetCompositions.mp hc).2
  have hbi_lt : b i < p := (scaled_exponent_bounds hq e he i).2
  have hba_lt : b a < p := (scaled_exponent_bounds hq e he a).2
  have hK_def : K = p - b i + c i := rfl
  have hK_lt_p : K < p := by omega
  have hmj_val : (fermatCoordinateEquiv ia m_j).val = j :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨j, hjmem⟩)
  have hsetS' : ((Finset.univ.erase j).erase i).erase a = S := by
    ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hsp_b : ∑ s ∈ S, b s + b a + b i = fermatN q e j + p := by
    have h1 := Finset.sum_erase_add (Finset.univ.erase j) b
      (Finset.mem_erase.mpr ⟨show i ≠ j from hij, Finset.mem_univ i⟩)
    have h2 := Finset.sum_erase_add ((Finset.univ.erase j).erase i) b
      (Finset.mem_erase.mpr ⟨show a ≠ i from ia.property.symm,
        Finset.mem_erase.mpr ⟨show a ≠ j from hja.symm, Finset.mem_univ a⟩⟩)
    rw [hsetS'] at h2
    have h3 : ∑ s ∈ Finset.univ.erase j, b s = fermatN q e j + p := fermatB_sum_erase hq e hsum he j
    omega
  have hsp_c : ∑ s ∈ S, c s + c a + c i = fermatN q e j := by
    have h1 := Finset.sum_erase_add (Finset.univ.erase j) c
      (Finset.mem_erase.mpr ⟨show i ≠ j from hij, Finset.mem_univ i⟩)
    have h2 := Finset.sum_erase_add ((Finset.univ.erase j).erase i) c
      (Finset.mem_erase.mpr ⟨show a ≠ i from ia.property.symm,
        Finset.mem_erase.mpr ⟨show a ≠ j from hja.symm, Finset.mem_univ a⟩⟩)
    rw [hsetS'] at h2
    omega
  have hu_mem_S : ∀ u : Fin 4, u ≠ m_j → (fermatCoordinateEquiv ia u).val ∈ S := by
    intro u hu
    have hm := (fermatCoordinateEquiv ia u).property
    have hnej : (fermatCoordinateEquiv ia u).val ≠ j := fun heq ↦ hu (by
      have := congrArg (fermatCoordinateEquiv ia).symm
        (Subtype.ext heq : fermatCoordinateEquiv ia u = ⟨j, hjmem⟩)
      simpa only [Equiv.symm_apply_apply] using this)
    simp only [S, fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hm ⊢
    exact ⟨hm.2, hnej, hm.1⟩
  rw [polyCartier_monomial_mul_sextic_pow]
  have hdig_iff : ∀ d ∈ finsetCompositions (Finset.univ : Finset (Fin 5)) K,
      polyCartierDigits p S_j.val
        (Finsupp.equivFunOnFinite.symm fun u : Fin 4 ↦ a_exp u + 6 * d u.castSucc) ↔
      ((∀ s ∈ S_gt, c s ≤ b s) ∧
        d m_j.castSucc = 0 ∧
        (∀ u : Fin 4, u ≠ m_j → d u.castSucc = b (fermatCoordinateEquiv ia u).val -
          c (fermatCoordinateEquiv ia u).val) ∧
        d 4 = b a - c a) := by
    intro d hd
    have hsum_d : ∑ u : Fin 4, d u.castSucc + d 4 = K := by
      have h := (mem_finsetCompositions.mp hd).2
      rwa [Fin.sum_univ_castSucc] at h
    constructor
    · intro hdig
      have hdj0 : d m_j.castSucc = 0 := by
        have h := hdig m_j
        simp only [finsupp_symm_apply, a_exp, ↓reduceIte, zero_add,
          S_j, Finset.mem_erase, ne_eq, not_true_eq_false, false_and] at h
        have hdlt : d m_j.castSucc < p := by
          have hle : d m_j.castSucc ≤ ∑ u : Fin 4, d u.castSucc :=
            Finset.single_le_sum (f := fun u : Fin 4 ↦ d u.castSucc) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ m_j)
          omega
        have hdiv : p ∣ 6 * d m_j.castSucc := Nat.dvd_of_mod_eq_zero h
        have hcop : Nat.Coprime p 6 := by
          rw [(Fact.out : p.Prime).coprime_iff_not_dvd]
          have := quotient_pos hq; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdiv) hdlt
      have hdu_ge : ∀ u : Fin 4, u ≠ m_j →
          b (fermatCoordinateEquiv ia u).val ≤
            c (fermatCoordinateEquiv ia u).val + d u.castSucc := by
        intro u hu
        have h := hdig u
        simp only [finsupp_symm_apply, a_exp,
          S_j, Finset.mem_erase, ne_eq, hu, not_false_eq_true, Finset.mem_univ, and_self,
          ↓reduceIte] at h
        have hre : e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
            6 * d u.castSucc =
            e (fermatCoordinateEquiv ia u).val + 6 * (c (fermatCoordinateEquiv ia u).val + d u.castSucc) := by ring
        rw [hre] at h
        have hlb := cartier_residue_lower_bound hq (he (fermatCoordinateEquiv ia u).val) h
        unfold b fermatB; nlinarith
      have hdu_mod : ∀ u : Fin 4, u ≠ m_j →
          (c (fermatCoordinateEquiv ia u).val + d u.castSucc) % p =
            b (fermatCoordinateEquiv ia u).val := by
        intro u hu
        have h := hdig u
        simp only [finsupp_symm_apply, a_exp,
          S_j, Finset.mem_erase, ne_eq, hu, not_false_eq_true, Finset.mem_univ, and_self,
          ↓reduceIte] at h
        have hre : e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
            6 * d u.castSucc =
            e (fermatCoordinateEquiv ia u).val + 6 * (c (fermatCoordinateEquiv ia u).val + d u.castSucc) := by ring
        rw [hre] at h
        have hdiv : p ∣ e (fermatCoordinateEquiv ia u).val +
            6 * (c (fermatCoordinateEquiv ia u).val + d u.castSucc) + 1 := by
          apply Nat.dvd_of_mod_eq_zero
          have hp := (Fact.out : p.Prime).two_le
          rw [Nat.add_mod, h, Nat.mod_eq_of_lt (show 1 < p by omega),
            Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hcast0 : ((e (fermatCoordinateEquiv ia u).val +
            6 * (c (fermatCoordinateEquiv ia u).val + d u.castSucc) + 1 : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
        rw [fermat_weight_eq_six_sub hq] at hcast0
        have heq_z : ((c (fermatCoordinateEquiv ia u).val + d u.castSucc : ℕ) : ZMod p) =
            (b (fermatCoordinateEquiv ia u).val : ZMod p) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hcast0).resolve_left (six_ne_zero hq))
        have hval := (ZMod.natCast_eq_natCast_iff' _ _ p).mp heq_z
        have hbu_lt : b (fermatCoordinateEquiv ia u).val < p :=
          (scaled_exponent_bounds hq e he (fermatCoordinateEquiv ia u).val).2
        rwa [Nat.mod_eq_of_lt hbu_lt] at hval
      have hdu_exact : ∀ u : Fin 4, u ≠ m_j →
          c (fermatCoordinateEquiv ia u).val + d u.castSucc = b (fermatCoordinateEquiv ia u).val := by
        intro u hu
        have hge := hdu_ge u hu
        have hmod := hdu_mod u hu
        have hbu_lt : b (fermatCoordinateEquiv ia u).val < p :=
          (scaled_exponent_bounds hq e he (fermatCoordinateEquiv ia u).val).2
        by_contra hne_eq
        have hge_p : b (fermatCoordinateEquiv ia u).val + p ≤
            c (fermatCoordinateEquiv ia u).val + d u.castSucc := by
          have hdm := Nat.div_add_mod (c (fermatCoordinateEquiv ia u).val + d u.castSucc) p
          rw [hmod] at hdm
          have hqpos : 1 ≤ (c (fermatCoordinateEquiv ia u).val + d u.castSucc) / p := by
            by_contra h0
            have hq0 : (c (fermatCoordinateEquiv ia u).val + d u.castSucc) / p = 0 :=
              Nat.lt_one_iff.mp (not_le.mp h0)
            rw [hq0, mul_zero, zero_add] at hdm; exact hne_eq hdm.symm
          nlinarith
        have hsum_ge : ∑ u' ∈ Finset.univ.erase m_j, b (fermatCoordinateEquiv ia u').val + p ≤
            ∑ u' ∈ Finset.univ.erase m_j, (c (fermatCoordinateEquiv ia u').val + d u'.castSucc) := by
          have hrest := Finset.sum_le_sum (s := (Finset.univ.erase m_j).erase u)
            fun u' hu' ↦ hdu_ge u' (Finset.mem_erase.mp (Finset.mem_erase.mp hu').2).1
          have hsp1 := Finset.sum_erase_add (Finset.univ.erase m_j)
            (fun u' ↦ b (fermatCoordinateEquiv ia u').val)
            (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
          have hsp2 := Finset.sum_erase_add (Finset.univ.erase m_j)
            (fun u' ↦ c (fermatCoordinateEquiv ia u').val + d u'.castSucc)
            (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
          omega
        rw [Finset.sum_add_distrib, fermatCoordinateEquiv_erase_j_sum ia hjmem b,
          fermatCoordinateEquiv_erase_j_sum ia hjmem c] at hsum_ge
        have hsum_d_er : ∑ u' ∈ Finset.univ.erase m_j, d u'.castSucc = ∑ u' : Fin 4, d u'.castSucc := by
          rw [← Finset.sum_erase_add Finset.univ (fun u' : Fin 4 ↦ d u'.castSucc) (Finset.mem_univ m_j),
            hdj0, add_zero]
        rw [hsum_d_er] at hsum_ge
        change ∑ s ∈ S, b s + p ≤ ∑ s ∈ S, c s + ∑ u' : Fin 4, d u'.castSucc at hsum_ge
        omega
      have hS_le : ∀ s ∈ S, c s ≤ b s := by
        intro s hs
        have hsmem : s ∈ fermatCoordinateSet i a := by
          simp only [S, fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hs ⊢
          exact ⟨hs.2.2, hs.1⟩
        let u := (fermatCoordinateEquiv ia).symm ⟨s, hsmem⟩
        have hu_val : (fermatCoordinateEquiv ia u).val = s :=
          congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hsmem⟩)
        have hum : u ≠ m_j := fun heq ↦ by
          have hsj : s ≠ j := by simp only [S, Finset.mem_erase] at hs; exact hs.2.1
          apply hsj; rw [← hu_val, heq, hmj_val]
        have hex := hdu_exact u hum
        rw [hu_val] at hex; omega
      have hsum_d_S : ∑ u : Fin 4, d u.castSucc = ∑ s ∈ S, (b s - c s) := by
        rw [← Finset.sum_erase_add Finset.univ (fun u : Fin 4 ↦ d u.castSucc) (Finset.mem_univ m_j),
          hdj0, add_zero, ← fermatCoordinateEquiv_erase_j_sum ia hjmem (fun s ↦ b s - c s)]
        apply Finset.sum_congr rfl
        intro u hu
        have := hdu_exact u (Finset.mem_erase.mp hu).1; omega
      have hsub_add : ∑ s ∈ S, (b s - c s) + ∑ s ∈ S, c s = ∑ s ∈ S, b s := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s hs ↦ Nat.sub_add_cancel (hS_le s hs)
      have hd4_eq : d 4 + c a = b a := by omega
      refine ⟨?_, hdj0, fun u hu ↦ by have := hdu_exact u hu; omega, by omega⟩
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · omega
      · exact hS_le s hsS
    · rintro ⟨hgt_le, hdj0, hdu_eq, _⟩
      intro u
      by_cases hum : u = m_j
      · subst hum
        simp only [finsupp_symm_apply, a_exp, ↓reduceIte, hdj0, mul_zero, add_zero, Nat.zero_mod,
          S_j, Finset.mem_erase, ne_eq, not_true_eq_false, false_and]
      · simp only [finsupp_symm_apply, a_exp,
          S_j, Finset.mem_erase, ne_eq, hum, not_false_eq_true, Finset.mem_univ, and_self,
          ↓reduceIte]
        rw [hdu_eq u hum]
        have hle_s := hgt_le _ (Finset.mem_insert_of_mem (hu_mem_S u hum))
        have hadd : e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
            6 * (b (fermatCoordinateEquiv ia u).val - c (fermatCoordinateEquiv ia u).val) =
            p * e (fermatCoordinateEquiv ia u).val + (p - 1) := by
          exact fermat_exponent_fill (fermat_e_add_six_b hq e _) hle_s
        rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos)]
  split_ifs with hgt_le
  · let d_star : Fin 5 → ℕ := Fin.lastCases (b a - c a) fun u : Fin 4 ↦
      if u = m_j then 0 else b (fermatCoordinateEquiv ia u).val - c (fermatCoordinateEquiv ia u).val
    have hca_le : c a ≤ b a := hgt_le a (Finset.mem_insert_self a S)
    have hS_le : ∀ s ∈ S, c s ≤ b s := fun s hs ↦ hgt_le s (Finset.mem_insert_of_mem hs)
    have hsub_add : ∑ s ∈ S, (b s - c s) + ∑ s ∈ S, c s = ∑ s ∈ S, b s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s hs ↦ Nat.sub_add_cancel (hS_le s hs)
    have hd_star_mem : d_star ∈ finsetCompositions (Finset.univ : Finset (Fin 5)) K := by
      refine mem_finsetCompositions.mpr ⟨fun s hs ↦ (hs (Finset.mem_univ s)).elim, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [d_star, Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ m_j), ite_eq_left rfl, add_zero]
      have hS_sum : ∑ u ∈ Finset.univ.erase m_j,
          (if u = m_j then 0 else b (fermatCoordinateEquiv ia u).val - c (fermatCoordinateEquiv ia u).val) =
          ∑ s ∈ S, (b s - c s) := by
        rw [← fermatCoordinateEquiv_erase_j_sum ia hjmem (fun s ↦ b s - c s)]
        exact Finset.sum_congr rfl fun u hu ↦ ite_eq_right (Finset.mem_erase.mp hu).1
      rw [hS_sum]; omega
    rw [Finset.sum_eq_single d_star]
    · have hdig_star : polyCartierDigits p S_j.val
          (Finsupp.equivFunOnFinite.symm fun u : Fin 4 ↦ a_exp u + 6 * d_star u.castSucc) :=
        (hdig_iff d_star hd_star_mem).mpr ⟨hgt_le, by simp [d_star],
          fun u hu ↦ by simp only [d_star, Fin.lastCases_castSucc, ite_eq_right hu],
          Fin.lastCases_last⟩
      rw [ite_eq_left hdig_star]
      refine congrArg (· • polyFormBasis (ZMod p) 4 3 S_j)
        (congrArg₂ (fun exp val ↦ MvPolynomial.monomial exp val) ?_ ?_)
      · ext u
        change (a_exp u + 6 * d_star u.castSucc) / p = _
        rw [finsupp_symm_apply]
        by_cases hum : u = m_j
        · subst hum; simp [a_exp, d_star]
        · simp only [a_exp, d_star, Fin.lastCases_castSucc, ite_eq_right hum]
          have hle_s := hS_le _ (hu_mem_S u hum)
          have hadd : e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
              6 * (b (fermatCoordinateEquiv ia u).val - c (fermatCoordinateEquiv ia u).val) =
              p * e (fermatCoordinateEquiv ia u).val + (p - 1) := by
            exact fermat_exponent_fill (fermat_e_add_six_b hq e _) hle_s
          rw [hadd, Nat.mul_add_div (Fact.out : p.Prime).pos,
            Nat.div_eq_of_lt (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos), add_zero]
      · congr 1
        have hspec1 := Nat.multinomial_spec (Finset.univ : Finset (Fin 5)) d_star
        have hspec2 := Nat.multinomial_spec S_gt (fun s ↦ b s - c s)
        have hsum1 : ∑ x : Fin 5, d_star x = ∑ s ∈ S_gt, (b s - c s) := by
          rw [(mem_finsetCompositions.mp hd_star_mem).2,
            Finset.sum_insert (by simp [S])]; omega
        have hprod1 : ∏ x : Fin 5, (d_star x).factorial = ∏ s ∈ S_gt, (b s - c s).factorial := by
          rw [Fin.prod_univ_castSucc]
          simp only [d_star, Fin.lastCases_last, Fin.lastCases_castSucc]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_j), ite_eq_left rfl,
            Nat.factorial_zero, one_mul, Finset.prod_insert (by simp [S]), mul_comm]
          congr 1
          rw [← fermatCoordinateEquiv_erase_j_prod ia hjmem (fun s ↦ (b s - c s).factorial)]
          exact Finset.prod_congr rfl fun u hu ↦ by rw [ite_eq_right (Finset.mem_erase.mp hu).1]
        rw [hsum1, hprod1] at hspec1
        have hpos : 0 < ∏ s ∈ S_gt, (b s - c s).factorial :=
          Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
        exact Nat.eq_of_mul_eq_mul_left hpos (hspec1.trans hspec2.symm)
    · intro d hd hdne
      rw [ite_eq_right]
      intro hdig
      obtain ⟨_, hdj0, hdu_eq, hd4_eq⟩ := (hdig_iff d hd).mp hdig
      apply hdne
      funext x
      refine Fin.lastCases ?_ ?_ x
      · simp only [d_star, Fin.lastCases_last]; exact hd4_eq
      · intro u
        simp only [d_star, Fin.lastCases_castSucc]
        by_cases hum : u = m_j
        · subst hum; simp [hdj0]
        · rw [ite_eq_right hum]; exact hdu_eq u hum
    · intro hnot; exact (hnot hd_star_mem).elim
  · apply Finset.sum_eq_zero
    intro d hd
    rw [ite_eq_right]
    intro hdig
    exact hgt_le ((hdig_iff d hd).mp hdig).1

/-- Pure polynomial `polyCartier` vanishing for `m = 0`, `c i > b i`. -/
theorem fermatOverlap_polyCartier_m0_gt {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (ia : FermatChartIndex) {j : Fin 6} (hij : ia.val.1 ≠ j) (hja : j ≠ ia.val.2)
    (c : Fin 6 → ℕ) (hc : c ∈ finsetCompositions (Finset.univ.erase j) (fermatN q e j))
    (hci_gt : fermatB q e ia.val.1 < c ia.val.1) :
    let i := ia.val.1
    let a := ia.val.2
    let hjmem : j ∈ fermatCoordinateSet i a :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩
    let m_j : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
    let S_j : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m_j, by
      change (Finset.univ.erase m_j).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m_j), Finset.card_fin]⟩
    let a_exp : Fin 4 → ℕ := fun u ↦
      if u = m_j then 0 else e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val
    polyCartier (ZMod p) p 4 3
      ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp) (1 : ZMod p) *
          (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) ^ (c i - fermatB q e i)) •
        polyFormBasis (ZMod p) 4 3 S_j) = 0 := by
  intro i a hjmem m_j S_j a_exp
  let b := fermatB q e
  let S := ((Finset.univ.erase i).erase j).erase a
  have hci_gt' : b i < c i := hci_gt
  have hsum_c : ∑ s ∈ Finset.univ.erase j, c s = fermatN q e j := (mem_finsetCompositions.mp hc).2
  have hsetS' : ((Finset.univ.erase j).erase i).erase a = S := by
    ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hsp_b : ∑ s ∈ S, b s + b a + b i = fermatN q e j + p := by
    have h1 := Finset.sum_erase_add (Finset.univ.erase j) b
      (Finset.mem_erase.mpr ⟨show i ≠ j from hij, Finset.mem_univ i⟩)
    have h2 := Finset.sum_erase_add ((Finset.univ.erase j).erase i) b
      (Finset.mem_erase.mpr ⟨show a ≠ i from ia.property.symm,
        Finset.mem_erase.mpr ⟨show a ≠ j from hja.symm, Finset.mem_univ a⟩⟩)
    rw [hsetS'] at h2
    have h3 : ∑ s ∈ Finset.univ.erase j, b s = fermatN q e j + p := fermatB_sum_erase hq e hsum he j
    omega
  have hsp_c : ∑ s ∈ S, c s + c a + c i = fermatN q e j := by
    have h1 := Finset.sum_erase_add (Finset.univ.erase j) c
      (Finset.mem_erase.mpr ⟨show i ≠ j from hij, Finset.mem_univ i⟩)
    have h2 := Finset.sum_erase_add ((Finset.univ.erase j).erase i) c
      (Finset.mem_erase.mpr ⟨show a ≠ i from ia.property.symm,
        Finset.mem_erase.mpr ⟨show a ≠ j from hja.symm, Finset.mem_univ a⟩⟩)
    rw [hsetS'] at h2
    omega
  have hba_lt : b a < p := (scaled_exponent_bounds hq e he a).2
  rw [polyCartier_monomial_mul_sextic_pow]
  apply Finset.sum_eq_zero
  intro d hd
  dsimp only
  rw [ite_eq_right]
  intro hdig
  have hdu_ge : ∀ u ∈ Finset.univ.erase m_j,
      b (fermatCoordinateEquiv ia u).val ≤ c (fermatCoordinateEquiv ia u).val + d u.castSucc := by
    intro u hu
    have hne := (Finset.mem_erase.mp hu).1
    have h := hdig u
    simp only [finsupp_symm_apply, a_exp,
      S_j, Finset.mem_erase, ne_eq, hne, not_false_eq_true, Finset.mem_univ, and_self,
      ↓reduceIte] at h
    have hre : e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
        6 * d u.castSucc =
        e (fermatCoordinateEquiv ia u).val + 6 * (c (fermatCoordinateEquiv ia u).val + d u.castSucc) := by ring
    rw [hre] at h
    have hlb := cartier_residue_lower_bound hq (he (fermatCoordinateEquiv ia u).val) h
    unfold b fermatB; nlinarith
  have hsum_ge := Finset.sum_le_sum hdu_ge
  rw [Finset.sum_add_distrib, fermatCoordinateEquiv_erase_j_sum ia hjmem b,
    fermatCoordinateEquiv_erase_j_sum ia hjmem c] at hsum_ge
  change ∑ s ∈ S, b s ≤ ∑ s ∈ S, c s + ∑ u ∈ Finset.univ.erase m_j, d u.castSucc at hsum_ge
  have hd_le : ∑ u ∈ Finset.univ.erase m_j, d u.castSucc ≤ c i - b i := by
    have htot := (mem_finsetCompositions.mp hd).2
    rw [Fin.sum_univ_castSucc] at htot
    change ∑ u : Fin 4, d u.castSucc + d 4 = c i - b i at htot
    have hsub := Finset.sum_le_sum_of_subset (Finset.erase_subset m_j Finset.univ)
      (f := fun u : Fin 4 ↦ d u.castSucc)
    omega
  omega

/-- Pure polynomial `polyCartier` vanishing for `m ∈ {1,2,3}`, `u = j` (`basis_r`) term. -/
theorem fermatOverlap_polyCartier_m_pos_uj {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (ia : FermatChartIndex) {j r : Fin 6}
    (hjmem : j ∈ fermatCoordinateSet ia.val.1 ia.val.2)
    (hrmem : r ∈ fermatCoordinateSet ia.val.1 ia.val.2) (hrj : r ≠ j)
    (c : Fin 6 → ℕ) (hne_w : ((e r + 6 * c r + 1 : ℕ) : ZMod p) ≠ 0) :
    let m_j : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
    let m_r : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨r, hrmem⟩
    let S_r : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m_r, by
      change (Finset.univ.erase m_r).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m_r), Finset.card_fin]⟩
    let a_exp_r : Fin 4 → ℕ := fun u ↦
      if u = m_j then 5
      else e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
        if u = m_r then 1 else 0
    polyCartier (ZMod p) p 4 3
      ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp_r) (1 : ZMod p) *
          (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) ^ (p - 1)) •
        polyFormBasis (ZMod p) 4 3 S_r) = 0 := by
  intro m_j m_r S_r a_exp_r
  have hmj_val : (fermatCoordinateEquiv ia m_j).val = j :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨j, hjmem⟩)
  have hmr_val : (fermatCoordinateEquiv ia m_r).val = r :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨r, hrmem⟩)
  have hmr_ne_mj : m_r ≠ m_j := fun heq ↦ hrj (by rw [← hmr_val, heq, hmj_val])
  rw [polyCartier_monomial_mul_sextic_pow]
  apply Finset.sum_eq_zero
  intro d hd
  dsimp only
  rw [ite_eq_right]
  intro hdig
  have hdj := hdig m_j
  simp only [finsupp_symm_apply, a_exp_r, ↓reduceIte,
    S_r, Finset.mem_erase, ne_eq, hmr_ne_mj.symm, not_false_eq_true, Finset.mem_univ,
    and_true] at hdj
  have hdiv6 : p ∣ 6 * (d m_j.castSucc + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    have hp := (Fact.out : p.Prime).two_le
    have hadd : 6 * (d m_j.castSucc + 1) = (5 + 6 * d m_j.castSucc) + 1 := by ring
    rw [hadd, Nat.add_mod, hdj, Nat.mod_eq_of_lt (show 1 < p by omega),
      Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hcop : Nat.Coprime p 6 := by
    rw [(Fact.out : p.Prime).coprime_iff_not_dvd]
    have := quotient_pos hq; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hdiv : p ∣ d m_j.castSucc + 1 := hcop.dvd_of_dvd_mul_left hdiv6
  have htot := (mem_finsetCompositions.mp hd).2
  rw [Fin.sum_univ_castSucc] at htot
  have hdj_le : d m_j.castSucc ≤ p - 1 := by
    have h1 := Finset.single_le_sum (f := fun u : Fin 4 ↦ d u.castSucc)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m_j)
    omega
  have hdj_eq : d m_j.castSucc = p - 1 := by
    obtain ⟨k, hk⟩ := hdiv
    have hp := (Fact.out : p.Prime).pos
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
    have hkpos : 1 ≤ k := by cases k with | zero => simp at hk | succ _ => omega
    nlinarith
  have hdr0 : d m_r.castSucc = 0 := by
    have h2 := Finset.sum_erase_add Finset.univ (fun u : Fin 4 ↦ d u.castSucc) (Finset.mem_univ m_j)
    have h3 := Finset.single_le_sum (f := fun u : Fin 4 ↦ d u.castSucc)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hmr_ne_mj, Finset.mem_univ m_r⟩)
    omega
  have hdr := hdig m_r
  simp only [finsupp_symm_apply, a_exp_r, ite_eq_right hmr_ne_mj, ↓reduceIte, hmr_val, hdr0,
    mul_zero, add_zero, S_r, Finset.mem_erase, ne_eq, not_true_eq_false, false_and] at hdr
  exact hne_w ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hdr))

/-- Pure polynomial `polyCartier` evaluation (with Wilson reflection!) for `m ∈ {1,2,3}`, `u = r` (`basis_j`) term. -/
theorem fermatOverlap_polyCartier_m_pos_ur {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (ia : FermatChartIndex) {j : Fin 6} (hij : ia.val.1 ≠ j) (hja : j ≠ ia.val.2)
    (c : Fin 6 → ℕ) (hc : c ∈ finsetCompositions (Finset.univ.erase j) (fermatN q e j))
    (m : Fin 5) (hm0 : m ≠ 0) (hm4 : m ≠ 4)
    (hlt_eq : ∀ t : Fin 5, t < m →
      c (fermatOverlapOrd (⟨hij, ia.property, hja⟩ : ia.val.1 ≠ j ∧ ia.val.1 ≠ ia.val.2 ∧ j ≠ ia.val.2) t).val =
        fermatB q e (fermatOverlapOrd (⟨hij, ia.property, hja⟩ : ia.val.1 ≠ j ∧ ia.val.1 ≠ ia.val.2 ∧ j ≠ ia.val.2) t).val) :
    let i := ia.val.1
    let a := ia.val.2
    let htriple : i ≠ j ∧ i ≠ a ∧ j ≠ a := ⟨hij, ia.property, hja⟩
    let ord_j := fermatOverlapOrd htriple
    let r := (ord_j m).val
    let b := fermatB q e
    let S_gt : Finset (Fin 6) := (Finset.univ.filter (m < ·)).image (fun t ↦ (ord_j t).val)
    let hjmem : j ∈ fermatCoordinateSet i a :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩
    let hrS : r ∈ ((Finset.univ.erase i).erase j).erase a := fermatOverlapOrd_mem_S htriple hm0 hm4
    let hrmem : r ∈ fermatCoordinateSet i a := by
      simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hrS ⊢
      exact ⟨hrS.2.2, hrS.1⟩
    let m_j : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
    let m_r : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨r, hrmem⟩
    let S_j : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m_j, by
      change (Finset.univ.erase m_j).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m_j), Finset.card_fin]⟩
    let a_exp_j : Fin 4 → ℕ := fun u ↦
      if u = m_j then 0
      else e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
        if u = m_r then 6 else 0
    polyCartier (ZMod p) p 4 3
      ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp_j) (1 : ZMod p) *
          (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) ^ (p - 1)) •
        polyFormBasis (ZMod p) 4 3 S_j) =
      if c r < b r ∧ ∀ s ∈ S_gt, c s ≤ b s then
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun u : Fin 4 ↦
            if u = m_j then 0 else e (fermatCoordinateEquiv ia u).val)
          ((-1 : ZMod p) ^ (p - b r + c r) *
            (Nat.multinomial S_gt (fun s ↦ b s - c s) : ZMod p)) •
          polyFormBasis (ZMod p) 4 3 S_j
      else 0 := by
  intro i a htriple ord_j r b S_gt hjmem hrS hrmem m_j m_r S_j a_exp_j
  let S := ((Finset.univ.erase i).erase j).erase a
  have hsum_c : ∑ s ∈ Finset.univ.erase j, c s = fermatN q e j := (mem_finsetCompositions.mp hc).2
  have hci_eq : c i = b i := by
    have h0 := hlt_eq 0 (Fin.pos_iff_ne_zero.mpr hm0)
    rwa [fermatOverlapOrd_zero htriple] at h0
  have hmj_val : (fermatCoordinateEquiv ia m_j).val = j :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨j, hjmem⟩)
  have hmr_val : (fermatCoordinateEquiv ia m_r).val = r :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨r, hrmem⟩)
  have hmr_ne_mj : m_r ≠ m_j := fun heq ↦ (show r ≠ j from (ord_j m).property) (by rw [← hmr_val, heq, hmj_val])
  have hsetS' : ((Finset.univ.erase j).erase i).erase a = S := by
    ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hsum_S_c_b : ∑ s ∈ S, c s + c a + p = ∑ s ∈ S, b s + b a := by
    have h1 := Finset.sum_erase_add (Finset.univ.erase j) b
      (Finset.mem_erase.mpr ⟨show i ≠ j from hij, Finset.mem_univ i⟩)
    have h2 := Finset.sum_erase_add ((Finset.univ.erase j).erase i) b
      (Finset.mem_erase.mpr ⟨show a ≠ i from ia.property.symm,
        Finset.mem_erase.mpr ⟨show a ≠ j from hja.symm, Finset.mem_univ a⟩⟩)
    rw [hsetS'] at h2
    have h3 := Finset.sum_erase_add (Finset.univ.erase j) c
      (Finset.mem_erase.mpr ⟨show i ≠ j from hij, Finset.mem_univ i⟩)
    have h4 := Finset.sum_erase_add ((Finset.univ.erase j).erase i) c
      (Finset.mem_erase.mpr ⟨show a ≠ i from ia.property.symm,
        Finset.mem_erase.mpr ⟨show a ≠ j from hja.symm, Finset.mem_univ a⟩⟩)
    rw [hsetS'] at h4
    have h5 : ∑ s ∈ Finset.univ.erase j, b s = fermatN q e j + p := fermatB_sum_erase hq e hsum he j
    omega
  have ha_mem_Sgt : a ∈ S_gt :=
    Finset.mem_image.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ 4, by omega⟩,
      fermatOverlapOrd_four htriple⟩
  have hS_split_lt_gt : ∀ s ∈ S, s ≠ r →
      (s ∈ (Finset.univ.filter (· < m)).image (fun t ↦ (ord_j t).val) ∨ s ∈ S_gt) := by
    intro s hs hsr
    have hsj : s ≠ j := by simp only [S, Finset.mem_erase] at hs; exact hs.2.1
    let t := ord_j.symm ⟨s, hsj⟩
    have hts : (ord_j t).val = s := congrArg Subtype.val (ord_j.apply_symm_apply ⟨s, hsj⟩)
    rcases lt_or_gt_of_ne (show t ≠ m from fun heq ↦ hsr (by rw [← hts, heq])) with hlt | hgt
    · exact Or.inl (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩, hts⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hgt⟩, hts⟩)
  have hS_lt_eq : ∀ s ∈ S, s ∈ (Finset.univ.filter (· < m)).image (fun t ↦ (ord_j t).val) →
      c s = b s := by
    intro s _ hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact hlt_eq t (Finset.mem_filter.mp ht).2
  have hu_mem_S : ∀ u : Fin 4, u ≠ m_j → (fermatCoordinateEquiv ia u).val ∈ S := by
    intro u hu
    have hm := (fermatCoordinateEquiv ia u).property
    have hnej : (fermatCoordinateEquiv ia u).val ≠ j := fun heq ↦ hu (by
      have := congrArg (fermatCoordinateEquiv ia).symm
        (Subtype.ext heq : fermatCoordinateEquiv ia u = ⟨j, hjmem⟩)
      simpa only [Equiv.symm_apply_apply] using this)
    simp only [S, fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hm ⊢
    exact ⟨hm.2, hnej, hm.1⟩
  have hba_lt : b a < p := (scaled_exponent_bounds hq e he a).2
  have hbr_lt : b r < p := (scaled_exponent_bounds hq e he r).2
  rw [polyCartier_monomial_mul_sextic_pow]
  have hdig_iff : ∀ d ∈ finsetCompositions (Finset.univ : Finset (Fin 5)) (p - 1),
      polyCartierDigits p S_j.val
        (Finsupp.equivFunOnFinite.symm fun u : Fin 4 ↦ a_exp_j u + 6 * d u.castSucc) ↔
      ((c r < b r ∧ ∀ s ∈ S_gt, c s ≤ b s) ∧
        d m_j.castSucc = 0 ∧
        d m_r.castSucc = b r - c r - 1 ∧
        (∀ u : Fin 4, u ≠ m_j → u ≠ m_r →
          d u.castSucc = b (fermatCoordinateEquiv ia u).val - c (fermatCoordinateEquiv ia u).val) ∧
        d 4 = b a - c a) := by
    intro d hd
    have hsum_d : ∑ u : Fin 4, d u.castSucc + d 4 = p - 1 := by
      have h := (mem_finsetCompositions.mp hd).2; rwa [Fin.sum_univ_castSucc] at h
    constructor
    · intro hdig
      have hdj0 : d m_j.castSucc = 0 := by
        have h := hdig m_j
        simp only [finsupp_symm_apply, a_exp_j, ↓reduceIte, zero_add,
          S_j, Finset.mem_erase, ne_eq, not_true_eq_false, false_and] at h
        have hdlt : d m_j.castSucc < p := by
          have hle := Finset.single_le_sum (f := fun u : Fin 4 ↦ d u.castSucc)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m_j)
          have hp := (Fact.out : p.Prime).pos; omega
        have hdiv : p ∣ 6 * d m_j.castSucc := Nat.dvd_of_mod_eq_zero h
        have hcop : Nat.Coprime p 6 := by
          rw [(Fact.out : p.Prime).coprime_iff_not_dvd]
          have := quotient_pos hq; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdiv) hdlt
      let shift : Fin 4 → ℕ := fun u ↦ if u = m_r then 1 else 0
      have hdu_ge : ∀ u ∈ Finset.univ.erase m_j,
          b (fermatCoordinateEquiv ia u).val ≤
            c (fermatCoordinateEquiv ia u).val + shift u + d u.castSucc := by
        intro u hu
        have hne := (Finset.mem_erase.mp hu).1
        have h := hdig u
        simp only [finsupp_symm_apply, a_exp_j,
          S_j, Finset.mem_erase, ne_eq, hne, not_false_eq_true, Finset.mem_univ, and_self,
          ↓reduceIte] at h
        have hre : e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
            (if u = m_r then 6 else 0) + 6 * d u.castSucc =
            e (fermatCoordinateEquiv ia u).val +
              6 * (c (fermatCoordinateEquiv ia u).val + shift u + d u.castSucc) := by
          simp only [shift]; split_ifs <;> ring
        rw [hre] at h
        have hlb := cartier_residue_lower_bound hq (he (fermatCoordinateEquiv ia u).val) h
        unfold b fermatB; nlinarith
      have hdu_mod : ∀ u ∈ Finset.univ.erase m_j,
          (c (fermatCoordinateEquiv ia u).val + shift u + d u.castSucc) % p =
            b (fermatCoordinateEquiv ia u).val := by
        intro u hu
        have hne := (Finset.mem_erase.mp hu).1
        have h := hdig u
        simp only [finsupp_symm_apply, a_exp_j,
          S_j, Finset.mem_erase, ne_eq, hne, not_false_eq_true, Finset.mem_univ, and_self,
          ↓reduceIte] at h
        have hre : e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
            (if u = m_r then 6 else 0) + 6 * d u.castSucc =
            e (fermatCoordinateEquiv ia u).val +
              6 * (c (fermatCoordinateEquiv ia u).val + shift u + d u.castSucc) := by
          simp only [shift]; split_ifs <;> ring
        rw [hre] at h
        have hdiv : p ∣ e (fermatCoordinateEquiv ia u).val +
            6 * (c (fermatCoordinateEquiv ia u).val + shift u + d u.castSucc) + 1 := by
          apply Nat.dvd_of_mod_eq_zero
          have hp := (Fact.out : p.Prime).two_le
          rw [Nat.add_mod, h, Nat.mod_eq_of_lt (show 1 < p by omega),
            Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hcast0 : ((e (fermatCoordinateEquiv ia u).val +
            6 * (c (fermatCoordinateEquiv ia u).val + shift u + d u.castSucc) + 1 : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
        rw [fermat_weight_eq_six_sub hq] at hcast0
        have heq_z : ((c (fermatCoordinateEquiv ia u).val + shift u + d u.castSucc : ℕ) : ZMod p) =
            (b (fermatCoordinateEquiv ia u).val : ZMod p) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hcast0).resolve_left (six_ne_zero hq))
        have hval := (ZMod.natCast_eq_natCast_iff' _ _ p).mp heq_z
        have hbu_lt : b (fermatCoordinateEquiv ia u).val < p :=
          (scaled_exponent_bounds hq e he (fermatCoordinateEquiv ia u).val).2
        rwa [Nat.mod_eq_of_lt hbu_lt] at hval
      have hsum_shift : ∑ u' ∈ Finset.univ.erase m_j, shift u' = 1 := by
        rw [Finset.sum_eq_single m_r]
        · simp [shift]
        · intro u' _ hne; simp [shift, hne]
        · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨hmr_ne_mj, Finset.mem_univ m_r⟩)).elim
      have hsum_d_er : ∑ u' ∈ Finset.univ.erase m_j, d u'.castSucc = ∑ u' : Fin 4, d u'.castSucc := by
        rw [← Finset.sum_erase_add Finset.univ (fun u' : Fin 4 ↦ d u'.castSucc) (Finset.mem_univ m_j),
          hdj0, add_zero]
      have hdu_exact : ∀ u ∈ Finset.univ.erase m_j,
          c (fermatCoordinateEquiv ia u).val + shift u + d u.castSucc =
            b (fermatCoordinateEquiv ia u).val := by
        intro u hu
        have hge := hdu_ge u hu
        have hmod := hdu_mod u hu
        have hbu_lt : b (fermatCoordinateEquiv ia u).val < p :=
          (scaled_exponent_bounds hq e he (fermatCoordinateEquiv ia u).val).2
        by_contra hne_eq
        have hge_p : b (fermatCoordinateEquiv ia u).val + p ≤
            c (fermatCoordinateEquiv ia u).val + shift u + d u.castSucc := by
          have hdm := Nat.div_add_mod (c (fermatCoordinateEquiv ia u).val + shift u + d u.castSucc) p
          rw [hmod] at hdm
          have hqpos : 1 ≤ (c (fermatCoordinateEquiv ia u).val + shift u + d u.castSucc) / p := by
            by_contra h0
            have hq0 : (c (fermatCoordinateEquiv ia u).val + shift u + d u.castSucc) / p = 0 :=
              Nat.lt_one_iff.mp (not_le.mp h0)
            rw [hq0, mul_zero, zero_add] at hdm; exact hne_eq hdm.symm
          nlinarith
        have hsum_ge : ∑ u' ∈ Finset.univ.erase m_j, b (fermatCoordinateEquiv ia u').val + p ≤
            ∑ u' ∈ Finset.univ.erase m_j,
              (c (fermatCoordinateEquiv ia u').val + shift u' + d u'.castSucc) := by
          have hrest := Finset.sum_le_sum (s := (Finset.univ.erase m_j).erase u)
            fun u' hu' ↦ hdu_ge u' (Finset.mem_erase.mp hu').2
          have hsp1 := Finset.sum_erase_add (Finset.univ.erase m_j)
            (fun u' ↦ b (fermatCoordinateEquiv ia u').val) hu
          have hsp2 := Finset.sum_erase_add (Finset.univ.erase m_j)
            (fun u' ↦ c (fermatCoordinateEquiv ia u').val + shift u' + d u'.castSucc) hu
          omega
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          fermatCoordinateEquiv_erase_j_sum ia hjmem b,
          fermatCoordinateEquiv_erase_j_sum ia hjmem c, hsum_shift, hsum_d_er] at hsum_ge
        change ∑ s ∈ S, b s + p ≤ ∑ s ∈ S, c s + 1 + ∑ u' : Fin 4, d u'.castSucc at hsum_ge
        omega
      have hmr_ex := hdu_exact m_r (Finset.mem_erase.mpr ⟨hmr_ne_mj, Finset.mem_univ m_r⟩)
      simp only [hmr_val, shift, ↓reduceIte] at hmr_ex
      have hcr_lt : c r < b r := by omega
      have hS_le : ∀ s ∈ S, c s ≤ b s := by
        intro s hs
        have hsmem : s ∈ fermatCoordinateSet i a := by
          simp only [S, fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hs ⊢
          exact ⟨hs.2.2, hs.1⟩
        let u := (fermatCoordinateEquiv ia).symm ⟨s, hsmem⟩
        have hu_val : (fermatCoordinateEquiv ia u).val = s :=
          congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨s, hsmem⟩)
        have hum : u ≠ m_j := fun heq ↦ by
          have hsj : s ≠ j := by simp only [S, Finset.mem_erase] at hs; exact hs.2.1
          apply hsj; rw [← hu_val, heq, hmj_val]
        have hex := hdu_exact u (Finset.mem_erase.mpr ⟨hum, Finset.mem_univ u⟩)
        rw [hu_val] at hex; omega
      have hsum_d_S : ∑ u : Fin 4, d u.castSucc + 1 = ∑ s ∈ S, (b s - c s) := by
        have hsum_all := Finset.sum_congr (s₁ := Finset.univ.erase m_j) rfl (fun u hu ↦ hdu_exact u hu)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          fermatCoordinateEquiv_erase_j_sum ia hjmem b,
          fermatCoordinateEquiv_erase_j_sum ia hjmem c, hsum_shift, hsum_d_er] at hsum_all
        change ∑ s ∈ S, c s + 1 + ∑ u : Fin 4, d u.castSucc = ∑ s ∈ S, b s at hsum_all
        have hsub_add : ∑ s ∈ S, (b s - c s) + ∑ s ∈ S, c s = ∑ s ∈ S, b s := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s hs ↦ Nat.sub_add_cancel (hS_le s hs)
        omega
      have hp := (Fact.out : p.Prime).pos
      have hsub_add : ∑ s ∈ S, (b s - c s) + ∑ s ∈ S, c s = ∑ s ∈ S, b s := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s hs ↦ Nat.sub_add_cancel (hS_le s hs)
      have hd4_eq : d 4 + c a = b a := by omega
      refine ⟨⟨hcr_lt, ?_⟩, hdj0, by omega, ?_, by omega⟩
      · intro s hs
        by_cases hsa : s = a
        · subst hsa; omega
        · have hsS : s ∈ S := by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
            have ht_gt : m < t := (Finset.mem_filter.mp ht).2
            have ht0 : t ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) ht_gt)
            have ht4 : t ≠ 4 := fun h4 ↦ hsa (by rw [h4]; exact fermatOverlapOrd_four htriple)
            exact fermatOverlapOrd_mem_S htriple ht0 ht4
          exact hS_le s hsS
      · intro u hum hmr
        have hex := hdu_exact u (Finset.mem_erase.mpr ⟨hum, Finset.mem_univ u⟩)
        simp only [shift, ite_eq_right hmr, add_zero] at hex
        omega
    · rintro ⟨⟨hcr_lt, hgt_le⟩, hdj0, hdmr, hdu_eq, _⟩
      intro u
      by_cases hum : u = m_j
      · subst hum
        simp only [finsupp_symm_apply, a_exp_j, ↓reduceIte, hdj0, mul_zero, add_zero, Nat.zero_mod,
          S_j, Finset.mem_erase, ne_eq, not_true_eq_false, false_and]
      · simp only [finsupp_symm_apply, a_exp_j,
          S_j, Finset.mem_erase, ne_eq, hum, not_false_eq_true, Finset.mem_univ, and_self,
          ↓reduceIte]
        by_cases hur : u = m_r
        · subst hur
          simp only [↓reduceIte, hmr_val, hdmr]
          have hadd : e r + 6 * c r + 6 + 6 * (b r - c r - 1) = p * e r + (p - 1) := by
            exact fermat_exponent_fill_succ (fermat_e_add_six_b hq e r) hcr_lt
          rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos)]
        · simp only [ite_eq_right hur, add_zero, hdu_eq u hum hur]
          have hsS := hu_mem_S u hum
          have hne_r : (fermatCoordinateEquiv ia u).val ≠ r := fun heq ↦ hur (by
            have := congrArg (fermatCoordinateEquiv ia).symm
              (Subtype.ext heq : fermatCoordinateEquiv ia u = ⟨r, hrmem⟩)
            simpa only [Equiv.symm_apply_apply] using this)
          have hle_s : c (fermatCoordinateEquiv ia u).val ≤ b (fermatCoordinateEquiv ia u).val := by
            rcases hS_split_lt_gt _ hsS hne_r with hslt | hsgt
            · rw [hS_lt_eq _ hsS hslt]
            · exact hgt_le _ hsgt
          have hadd : e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
              6 * (b (fermatCoordinateEquiv ia u).val - c (fermatCoordinateEquiv ia u).val) =
              p * e (fermatCoordinateEquiv ia u).val + (p - 1) := by
            exact fermat_exponent_fill (fermat_e_add_six_b hq e _) hle_s
          rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos)]
  split_ifs with hcond
  · obtain ⟨hcr_lt, hgt_le⟩ := hcond
    let d_star : Fin 5 → ℕ := Fin.lastCases (b a - c a) fun u : Fin 4 ↦
      if u = m_j then 0
      else if u = m_r then b r - c r - 1
      else b (fermatCoordinateEquiv ia u).val - c (fermatCoordinateEquiv ia u).val
    have hS_le_all : ∀ s ∈ S, c s ≤ b s := by
      intro s hs
      by_cases hsr : s = r
      · subst hsr; omega
      · rcases hS_split_lt_gt s hs hsr with hslt | hsgt
        · rw [hS_lt_eq s hs hslt]
        · exact hgt_le s hsgt
    have hsub_S : ∑ s ∈ S, (b s - c s) + ∑ s ∈ S, c s = ∑ s ∈ S, b s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s hs ↦ Nat.sub_add_cancel (hS_le_all s hs)
    have hca_le : c a ≤ b a := hgt_le a ha_mem_Sgt
    have hp := (Fact.out : p.Prime).pos
    have hd_star_mem : d_star ∈ finsetCompositions (Finset.univ : Finset (Fin 5)) (p - 1) := by
      refine mem_finsetCompositions.mpr ⟨fun s hs ↦ (hs (Finset.mem_univ s)).elim, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [d_star, Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ m_j), ite_eq_left rfl, add_zero,
        ← Finset.sum_erase_add (Finset.univ.erase m_j) _
          (Finset.mem_erase.mpr ⟨hmr_ne_mj, Finset.mem_univ m_r⟩),
        ite_eq_right hmr_ne_mj, ite_eq_left rfl]
      have hrest : ∑ u ∈ (Finset.univ.erase m_j).erase m_r,
          (if u = m_j then 0 else if u = m_r then b r - c r - 1
            else b (fermatCoordinateEquiv ia u).val - c (fermatCoordinateEquiv ia u).val) =
          ∑ s ∈ S.erase r, (b s - c s) := by
        rw [← fermatCoordinateEquiv_erase_jr_sum ia hjmem hrmem (fun s ↦ b s - c s)]
        apply Finset.sum_congr rfl
        intro u hu
        rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1,
          ite_eq_right (Finset.mem_erase.mp hu).1]
      rw [hrest]
      have hsp := Finset.sum_erase_add S (fun s ↦ b s - c s) hrS
      omega
    rw [Finset.sum_eq_single d_star]
    · have hdig_star : polyCartierDigits p S_j.val
          (Finsupp.equivFunOnFinite.symm fun u : Fin 4 ↦ a_exp_j u + 6 * d_star u.castSucc) :=
        (hdig_iff d_star hd_star_mem).mpr ⟨⟨hcr_lt, hgt_le⟩, by simp [d_star],
          by simp [d_star, hmr_ne_mj],
          fun u hum hmr ↦ by simp only [d_star, Fin.lastCases_castSucc, ite_eq_right hum, ite_eq_right hmr],
          Fin.lastCases_last⟩
      rw [ite_eq_left hdig_star]
      refine congrArg (· • polyFormBasis (ZMod p) 4 3 S_j)
        (congrArg₂ (fun exp val ↦ MvPolynomial.monomial exp val) ?_ ?_)
      · ext u
        change (a_exp_j u + 6 * d_star u.castSucc) / p = _
        rw [finsupp_symm_apply]
        by_cases hum : u = m_j
        · subst hum; simp [a_exp_j, d_star]
        · simp only [a_exp_j, d_star, Fin.lastCases_castSucc, ite_eq_right hum]
          by_cases hur : u = m_r
          · subst hur
            simp only [↓reduceIte, hmr_val]
            have hadd : e r + 6 * c r + 6 + 6 * (b r - c r - 1) = p * e r + (p - 1) := by
              exact fermat_exponent_fill_succ (fermat_e_add_six_b hq e r) hcr_lt
            rw [hadd, Nat.mul_add_div hp, Nat.div_eq_of_lt (Nat.sub_lt hp Nat.one_pos), add_zero]
          · simp only [ite_eq_right hur, add_zero]
            have hle_s := hS_le_all _ (hu_mem_S u hum)
            have hadd : e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
                6 * (b (fermatCoordinateEquiv ia u).val - c (fermatCoordinateEquiv ia u).val) =
                p * e (fermatCoordinateEquiv ia u).val + (p - 1) := by
              exact fermat_exponent_fill (fermat_e_add_six_b hq e _) hle_s
            rw [hadd, Nat.mul_add_div hp, Nat.div_eq_of_lt (Nat.sub_lt hp Nat.one_pos), add_zero]
      · -- Wilson reflection: `(Nat.multinomial Finset.univ d_star : ZMod p) = (-1)^{p - b r + c r} * (Nat.multinomial S_gt (b - c) : ZMod p)`!
        have hSgt_er : S_gt.erase a ⊆ S.erase r := by
          intro s hs
          have hsa : s ≠ a := (Finset.mem_erase.mp hs).1
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).2
          have ht_gt : m < t := (Finset.mem_filter.mp ht).2
          have ht0 : t ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) ht_gt)
          have ht4 : t ≠ 4 := fun h4 ↦ hsa (by rw [h4]; exact fermatOverlapOrd_four htriple)
          have hner : (ord_j t).val ≠ r := fun heq ↦
            ne_of_gt ht_gt (ord_j.injective (Subtype.ext heq))
          exact Finset.mem_erase.mpr ⟨hner, fermatOverlapOrd_mem_S htriple ht0 ht4⟩
        have hsum_Sgt : ∑ s ∈ S_gt, (b s - c s) = p - b r + c r := by
          have hsum_er : ∑ s ∈ S.erase r, (b s - c s) = ∑ s ∈ S_gt.erase a, (b s - c s) := by
            symm
            refine Finset.sum_subset hSgt_er fun s hs hnot ↦ ?_
            have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
            have hsS : s ∈ S := (Finset.mem_erase.mp hs).2
            have hsa : s ≠ a := by simp only [S, Finset.mem_erase] at hsS; exact hsS.1
            have hslt := (hS_split_lt_gt s hsS hsr).resolve_right (fun h' ↦ hnot (Finset.mem_erase.mpr ⟨hsa, h'⟩))
            rw [hS_lt_eq s hsS hslt, Nat.sub_self]
          have h1 := Finset.sum_erase_add S (fun s ↦ b s - c s) hrS
          have h2 := Finset.sum_erase_add S_gt (fun s ↦ b s - c s) ha_mem_Sgt
          omega
        have hprod_dstar : ∏ x : Fin 5, (d_star x).factorial =
            (b r - c r - 1).factorial * ∏ s ∈ S_gt, (b s - c s).factorial := by
          rw [Fin.prod_univ_castSucc]
          simp only [d_star, Fin.lastCases_last, Fin.lastCases_castSucc]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_j),
            ite_eq_left rfl, Nat.factorial_zero, one_mul,
            ← Finset.mul_prod_erase (Finset.univ.erase m_j) _
              (Finset.mem_erase.mpr ⟨hmr_ne_mj, Finset.mem_univ m_r⟩),
            ite_eq_right hmr_ne_mj, ite_eq_left rfl]
          have hprod_S_er : ∏ u ∈ (Finset.univ.erase m_j).erase m_r,
              (if u = m_j then 0 else if u = m_r then b r - c r - 1
                else b (fermatCoordinateEquiv ia u).val - c (fermatCoordinateEquiv ia u).val).factorial =
              ∏ s ∈ S_gt.erase a, (b s - c s).factorial := by
            trans (∏ s ∈ S.erase r, (b s - c s).factorial)
            · rw [← fermatCoordinateEquiv_erase_jr_prod ia hjmem hrmem (fun s ↦ (b s - c s).factorial)]
              apply Finset.prod_congr rfl
              intro u hu
              rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1,
                ite_eq_right (Finset.mem_erase.mp hu).1]
            · symm
              refine Finset.prod_subset hSgt_er fun s hs hnot ↦ ?_
              have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
              have hsS : s ∈ S := (Finset.mem_erase.mp hs).2
              have hsa : s ≠ a := by simp only [S, Finset.mem_erase] at hsS; exact hsS.1
              have hslt := (hS_split_lt_gt s hsS hsr).resolve_right (fun h' ↦ hnot (Finset.mem_erase.mpr ⟨hsa, h'⟩))
              rw [hS_lt_eq s hsS hslt, Nat.sub_self, Nat.factorial_zero]
          rw [hprod_S_er, ← Finset.mul_prod_erase S_gt (fun s ↦ (b s - c s).factorial) ha_mem_Sgt]
          ring
        have hspec1 := Nat.multinomial_spec (Finset.univ : Finset (Fin 5)) d_star
        rw [(mem_finsetCompositions.mp hd_star_mem).2, hprod_dstar] at hspec1
        have hspec2 := Nat.multinomial_spec S_gt (fun s ↦ b s - c s)
        rw [hsum_Sgt] at hspec2
        have hfac_nz : ∀ n < p, (n.factorial : ZMod p) ≠ 0 := by
          intro n hn
          rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial, not_le]; exact hn
        have hprod_Sgt_nz : (∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro s _
          exact hfac_nz (b s - c s) (lt_of_le_of_lt (Nat.sub_le _ _) (scaled_exponent_bounds hq e he s).2)
        have hbr_c_nz : ((b r - c r - 1).factorial : ZMod p) ≠ 0 := hfac_nz _ (by omega)
        have hcast1 := congrArg (fun n : ℕ ↦ (n : ZMod p)) hspec1
        have hcast2 := congrArg (fun n : ℕ ↦ (n : ZMod p)) hspec2
        push_cast at hcast1 hcast2
        have hwil : (((p - 1).factorial : ZMod p)) = -1 := by
          have h := factorial_reflection_mod p 0 hp
          simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, pow_one] at h
          exact h
        have hrefl : ((b r - c r - 1).factorial : ZMod p) *
            ((p - b r + c r).factorial : ZMod p) = (-1 : ZMod p) ^ (b r - c r) := by
          have h := factorial_reflection_mod p (b r - c r - 1) (by omega)
          have hsub1 : p - 1 - (b r - c r - 1) = p - b r + c r := by omega
          have hsub2 : b r - c r - 1 + 1 = b r - c r := by omega
          rwa [hsub1, hsub2] at h
        have hsign_eq : (-1 : ZMod p) ^ (p - b r + c r) * (-1 : ZMod p) ^ (b r - c r) = -1 := by
          rw [← pow_add]
          have hadd : (p - b r + c r) + (b r - c r) = p := by omega
          rw [hadd]
          have hodd : p = 2 * (3 * q) + 1 := by omega
          have hpow : (-1 : ZMod p) ^ p = (-1 : ZMod p) ^ (2 * (3 * q) + 1) :=
            congrArg ((-1 : ZMod p) ^ ·) hodd
          rw [hpow, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
        apply mul_left_cancel₀ (mul_ne_zero hbr_c_nz hprod_Sgt_nz)
        calc
          ((b r - c r - 1).factorial : ZMod p) * (∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p)) *
              (Nat.multinomial (Finset.univ : Finset (Fin 5)) d_star : ZMod p) =
            ((p - 1).factorial : ZMod p) := hcast1
          _ = -1 := hwil
          _ = (-1 : ZMod p) ^ (p - b r + c r) * (-1 : ZMod p) ^ (b r - c r) := hsign_eq.symm
          _ = (-1 : ZMod p) ^ (p - b r + c r) *
              (((b r - c r - 1).factorial : ZMod p) * ((p - b r + c r).factorial : ZMod p)) := by rw [hrefl]
          _ = (-1 : ZMod p) ^ (p - b r + c r) *
              (((b r - c r - 1).factorial : ZMod p) *
                ((∏ s ∈ S_gt, ((b s - c s).factorial : ZMod p)) *
                  (Nat.multinomial S_gt (fun s ↦ b s - c s) : ZMod p))) := by rw [hcast2]
          _ = _ := by ring
    · intro d hd hdne
      rw [ite_eq_right]
      intro hdig
      obtain ⟨_, hdj0, hdmr, hdu_eq, hd4_eq⟩ := (hdig_iff d hd).mp hdig
      apply hdne
      funext x
      refine Fin.lastCases ?_ ?_ x
      · simp only [d_star, Fin.lastCases_last]; exact hd4_eq
      · intro u
        simp only [d_star, Fin.lastCases_castSucc]
        by_cases hum : u = m_j
        · subst hum; simp [hdj0]
        · rw [ite_eq_right hum]
          by_cases hur : u = m_r
          · subst hur; simp [hdmr]
          · rw [ite_eq_right hur]; exact hdu_eq u hum hur
    · intro hnot; exact (hnot hd_star_mem).elim
  · apply Finset.sum_eq_zero
    intro d hd
    rw [ite_eq_right]
    intro hdig
    exact hcond ((hdig_iff d hd).mp hdig).1

/-- Generic ring evaluation of `φ(monomial (fun u => if u = m_j then 0 else g(coord u)) 1)`. -/
theorem fermatOverlap_monomial_S_eval {p : ℕ}
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (ia : FermatChartIndex) {j : Fin 6}
    (hjmem : j ∈ fermatCoordinateSet ia.val.1 ia.val.2)
    (φ : FermatBase p →ₐ[ZMod p] A) (v : Fin 6 → A)
    (hcoord : ∀ u : Fin 4, φ (MvPolynomial.X u) = v (fermatCoordinateEquiv ia u).val)
    (g : Fin 6 → ℕ) :
    let m_j : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
    φ (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun u : Fin 4 ↦
          if u = m_j then 0 else g (fermatCoordinateEquiv ia u).val)
        (1 : ZMod p)) =
      ∏ s ∈ ((Finset.univ.erase ia.val.1).erase j).erase ia.val.2, v s ^ g s := by
  intro m_j
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp), map_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_j),
    finsupp_symm_apply, ite_eq_left rfl, pow_zero, map_one, one_mul,
    ← fermatCoordinateEquiv_erase_j_prod ia hjmem (fun s ↦ v s ^ g s)]
  apply Finset.prod_congr rfl
  intro u hu
  rw [map_pow, hcoord, finsupp_symm_apply, ite_eq_right (Finset.mem_erase.mp hu).1]

/-- Generic pullback factorization of a single `fermatOrderedXi` term in the `m = 0, c i < b i` case. -/
theorem fermatOverlap_term_pullback_m0_lt {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (ia : FermatChartIndex) {j : Fin 6} (hij : ia.val.1 ≠ j) (hja : j ≠ ia.val.2)
    (e : Fin 6 → ℕ) (he : ∀ r, e r ≤ 4) (c : Fin 6 → ℕ)
    (_hci_lt : c ia.val.1 < fermatB q e ia.val.1)
    (φ : FermatBase p →ₐ[ZMod p] A) (v : Fin 6 → A)
    (hva : v ia.val.2 = 1)
    (hcoord : ∀ u : Fin 4, φ (MvPolynomial.X u) = v (fermatCoordinateEquiv ia u).val)
    (hvi6 : v ia.val.1 ^ 6 = -(φ (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6)))
    (ui : IsRingUnit (v ia.val.1)) (uj : IsRingUnit (v j)) :
    let i := ia.val.1
    let a := ia.val.2
    let K := p - fermatB q e i + c i
    let hjmem : j ∈ fermatCoordinateSet i a :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩
    let m_j : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
    let S_j : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m_j, by
      change (Finset.univ.erase m_j).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m_j), Finset.card_fin]⟩
    let a_exp : Fin 4 → ℕ := fun u ↦
      if u = m_j then 0 else e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val
    deRhamMap φ 3 (polyFormBasis (ZMod p) 4 3 S_j) =
      fermatWedge p v 3 ((fermatCoordinateSet i a).erase j)
        (by rw [Finset.card_erase_of_mem hjmem, fermatCoordinateSet_card ia.property]) →
    (algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c i) *
      (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
      (∏ s ∈ Finset.univ.erase j, v s ^ (e s + 6 * c s)) * v i) •
      fermatOmega3 p v j i =
      (FrobTwist.tmul (ZMod p) p A
        ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (5 - e i))) *
          (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (5 - e j))))
        (fermatOrderedXiCoeff p q e j c i * (-fermatEpsInt i j a : ZMod p) *
          (-1 : ZMod p) ^ K)) •
      deRhamMap φ 3
        ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp) (1 : ZMod p) *
            (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) ^ K) •
          polyFormBasis (ZMod p) 4 3 S_j) := by
  intro i a K hjmem m_j S_j a_exp hbasis
  let S := ((Finset.univ.erase i).erase j).erase a
  have htriple : i ≠ j ∧ i ≠ a ∧ j ≠ a := ⟨hij, ia.property, hja⟩
  have hS_eq : ((Finset.univ.erase i).erase j).erase a = (fermatCoordinateSet i a).erase j := by
    ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hOmega_ji : fermatOmega3 p v j i =
      (-fermatEpsInt i j a) • fermatWedge p v 3 ((fermatCoordinateSet i a).erase j)
        (by rw [Finset.card_erase_of_mem hjmem, fermatCoordinateSet_card ia.property]) := by
    rw [fermatOmega3_swap, fermatOmega3_eq_of_one p v htriple hva, neg_zsmul]
    congr 1; simp only [hS_eq]
  rw [hOmega_ji]
  refine fermat_pullback_zsmul_eq φ 3 _ _ _ _ _ hbasis _ (-fermatEpsInt i j a) ?_
  have hprod_erase_j : ∏ s ∈ Finset.univ.erase j, v s ^ (e s + 6 * c s) =
      v i ^ (e i + 6 * c i) * ∏ s ∈ S, v s ^ (e s + 6 * c s) := by
    have h1 := Finset.mul_prod_erase (Finset.univ.erase j) (fun s ↦ v s ^ (e s + 6 * c s))
      (Finset.mem_erase.mpr ⟨hja.symm, Finset.mem_univ a⟩)
    have h2 := Finset.mul_prod_erase ((Finset.univ.erase j).erase a) (fun s ↦ v s ^ (e s + 6 * c s))
      (Finset.mem_erase.mpr ⟨ia.property, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩)
    have hset : ((Finset.univ.erase j).erase a).erase i = S := by
      ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    rw [hva, one_pow, one_mul] at h1; rw [hset] at h2; rw [← h1, ← h2]
  have hbi_lt : fermatB q e i < p := (scaled_exponent_bounds hq e he i).2
  have hvi_pow : v i ^ (e i + 6 * c i) * v i =
      (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (p * (5 - e i)))) * (v i ^ 6) ^ K := by
    let invi := @Units.val A (ringMonoid A) ui.unit⁻¹
    have hmul : v i * invi = 1 := isRingUnit_mul_inv ui
    have hexp : 6 * K = p * (5 - e i) + (e i + 6 * c i + 1) := by
      have hi := he i
      have hK_add : K + fermatB q e i = p + c i := by unfold K; omega
      have h1 := fermat_e_add_six_b hq e i
      have hp1 : p - 1 = 6 * q := by omega
      have hsub : 5 - e i + e i = 5 := Nat.sub_add_cancel (by omega)
      nlinarith
    change v i ^ (e i + 6 * c i) * v i = invi ^ (p * (5 - e i)) * (v i ^ 6) ^ K
    calc
      v i ^ (e i + 6 * c i) * v i = v i ^ (e i + 6 * c i + 1) := (pow_succ _ _).symm
      _ = (v i * invi) ^ (p * (5 - e i)) * v i ^ (e i + 6 * c i + 1) := by rw [hmul, one_pow, one_mul]
      _ = invi ^ (p * (5 - e i)) * v i ^ (p * (5 - e i) + (e i + 6 * c i + 1)) := by
        rw [mul_pow, pow_add]; ring
      _ = invi ^ (p * (5 - e i)) * v i ^ (6 * K) := by rw [← hexp]
      _ = invi ^ (p * (5 - e i)) * (v i ^ 6) ^ K := by congr 1; rw [pow_mul]
  have hpow_p : ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (5 - e i))) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (5 - e j)))) ^ p =
      (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (p * (5 - e i)))) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) := by
    rw [mul_pow]; congr 1
    · change ((@Units.val A (ringMonoid A) ui.unit⁻¹) ^ (5 - e i)) ^ p =
        (@Units.val A (ringMonoid A) ui.unit⁻¹) ^ (p * (5 - e i))
      rw [← pow_mul, mul_comm]
    · change ((@Units.val A (ringMonoid A) uj.unit⁻¹) ^ (5 - e j)) ^ p =
        (@Units.val A (ringMonoid A) uj.unit⁻¹) ^ (p * (5 - e j))
      rw [← pow_mul, mul_comm]
  have hvi6_K : (v i ^ 6) ^ K = (-1 : A) ^ K *
      (φ (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6)) ^ K := by rw [hvi6, neg_pow]
  have hmon := fermatOverlap_monomial_S_eval ia hjmem φ v hcoord (fun s ↦ e s + 6 * c s)
  rw [hprod_erase_j, map_mul φ, map_pow φ, hmon, hpow_p, map_mul, map_mul, map_neg, map_intCast,
    map_pow, map_neg, map_one, Int.cast_neg]
  calc
    algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c i) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
        (v i ^ (e i + 6 * c i) * ∏ s ∈ S, v s ^ (e s + 6 * c s)) * v i *
        (-(fermatEpsInt i j a : A)) =
      algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c i) *
        (-(fermatEpsInt i j a : A)) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
        (v i ^ (e i + 6 * c i) * v i) * (∏ s ∈ S, v s ^ (e s + 6 * c s)) := by ring
    _ = algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c i) *
        (-(fermatEpsInt i j a : A)) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
        ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (p * (5 - e i)))) * (v i ^ 6) ^ K) *
        (∏ s ∈ S, v s ^ (e s + 6 * c s)) := by rw [hvi_pow]
    _ = _ := by rw [hvi6_K]; ring

/-- Generic pullback factorization of a single `fermatOrderedXi` term in the `m = 0, c i > b i` case. -/
theorem fermatOverlap_term_pullback_m0_gt {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (ia : FermatChartIndex) {j : Fin 6} (hij : ia.val.1 ≠ j) (hja : j ≠ ia.val.2)
    (e : Fin 6 → ℕ) (c : Fin 6 → ℕ)
    (hci_gt : fermatB q e ia.val.1 < c ia.val.1)
    (φ : FermatBase p →ₐ[ZMod p] A) (v : Fin 6 → A)
    (hva : v ia.val.2 = 1)
    (hcoord : ∀ u : Fin 4, φ (MvPolynomial.X u) = v (fermatCoordinateEquiv ia u).val)
    (hvi6 : v ia.val.1 ^ 6 = -(φ (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6)))
    (uj : IsRingUnit (v j)) :
    let i := ia.val.1
    let a := ia.val.2
    let K := c i - fermatB q e i
    let hjmem : j ∈ fermatCoordinateSet i a :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩
    let m_j : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
    let S_j : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m_j, by
      change (Finset.univ.erase m_j).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m_j), Finset.card_fin]⟩
    let a_exp : Fin 4 → ℕ := fun u ↦
      if u = m_j then 0 else e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val
    deRhamMap φ 3 (polyFormBasis (ZMod p) 4 3 S_j) =
      fermatWedge p v 3 ((fermatCoordinateSet i a).erase j)
        (by rw [Finset.card_erase_of_mem hjmem, fermatCoordinateSet_card ia.property]) →
    (algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c i) *
      (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
      (∏ s ∈ Finset.univ.erase j, v s ^ (e s + 6 * c s)) * v i) •
      fermatOmega3 p v j i =
      (FrobTwist.tmul (ZMod p) p A
        (v i ^ (e i + 1) * (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (5 - e j))))
        (fermatOrderedXiCoeff p q e j c i * (-fermatEpsInt i j a : ZMod p) *
          (-1 : ZMod p) ^ K)) •
      deRhamMap φ 3
        ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp) (1 : ZMod p) *
            (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) ^ K) •
          polyFormBasis (ZMod p) 4 3 S_j) := by
  intro i a K hjmem m_j S_j a_exp hbasis
  let S := ((Finset.univ.erase i).erase j).erase a
  have htriple : i ≠ j ∧ i ≠ a ∧ j ≠ a := ⟨hij, ia.property, hja⟩
  have hS_eq : ((Finset.univ.erase i).erase j).erase a = (fermatCoordinateSet i a).erase j := by
    ext s; simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hOmega_ji : fermatOmega3 p v j i =
      (-fermatEpsInt i j a) • fermatWedge p v 3 ((fermatCoordinateSet i a).erase j)
        (by rw [Finset.card_erase_of_mem hjmem, fermatCoordinateSet_card ia.property]) := by
    rw [fermatOmega3_swap, fermatOmega3_eq_of_one p v htriple hva, neg_zsmul]
    congr 1; simp only [hS_eq]
  rw [hOmega_ji]
  refine fermat_pullback_zsmul_eq φ 3 _ _ _ _ _ hbasis _ (-fermatEpsInt i j a) ?_
  have hprod_erase_j : ∏ s ∈ Finset.univ.erase j, v s ^ (e s + 6 * c s) =
      v i ^ (e i + 6 * c i) * ∏ s ∈ S, v s ^ (e s + 6 * c s) := by
    have h1 := Finset.mul_prod_erase (Finset.univ.erase j) (fun s ↦ v s ^ (e s + 6 * c s))
      (Finset.mem_erase.mpr ⟨hja.symm, Finset.mem_univ a⟩)
    have h2 := Finset.mul_prod_erase ((Finset.univ.erase j).erase a) (fun s ↦ v s ^ (e s + 6 * c s))
      (Finset.mem_erase.mpr ⟨ia.property, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩)
    have hset : ((Finset.univ.erase j).erase a).erase i = S := by
      ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    rw [hva, one_pow, one_mul] at h1; rw [hset] at h2; rw [← h1, ← h2]
  have hvi_pow : v i ^ (e i + 6 * c i) * v i = (v i ^ (e i + 1)) ^ p * (v i ^ 6) ^ K := by
    rw [← pow_succ, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have h1 := fermat_e_add_six_b hq e i
    have hK_add : K + fermatB q e i = c i := by
      have hgt : fermatB q e i < c i := hci_gt; unfold K; omega
    have hp1 : p - 1 = 6 * q := by omega
    nlinarith
  have hpow_p : (v i ^ (e i + 1) * (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (5 - e j)))) ^ p =
      (v i ^ (e i + 1)) ^ p * (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) := by
    rw [mul_pow]; congr 1
    change ((@Units.val A (ringMonoid A) uj.unit⁻¹) ^ (5 - e j)) ^ p =
      (@Units.val A (ringMonoid A) uj.unit⁻¹) ^ (p * (5 - e j))
    rw [← pow_mul, mul_comm]
  have hvi6_K : (v i ^ 6) ^ K = (-1 : A) ^ K *
      (φ (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6)) ^ K := by rw [hvi6, neg_pow]
  have hmon := fermatOverlap_monomial_S_eval ia hjmem φ v hcoord (fun s ↦ e s + 6 * c s)
  rw [hprod_erase_j, map_mul φ, map_pow φ, hmon, hpow_p, map_mul, map_mul, map_neg, map_intCast,
    map_pow, map_neg, map_one, Int.cast_neg]
  calc
    algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c i) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
        (v i ^ (e i + 6 * c i) * ∏ s ∈ S, v s ^ (e s + 6 * c s)) * v i *
        (-(fermatEpsInt i j a : A)) =
      algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c i) *
        (-(fermatEpsInt i j a : A)) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
        (v i ^ (e i + 6 * c i) * v i) * (∏ s ∈ S, v s ^ (e s + 6 * c s)) := by ring
    _ = algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c i) *
        (-(fermatEpsInt i j a : A)) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
        ((v i ^ (e i + 1)) ^ p * (v i ^ 6) ^ K) * (∏ s ∈ S, v s ^ (e s + 6 * c s)) := by rw [hvi_pow]
    _ = _ := by rw [hvi6_K]; ring

/-- Generic pullback decomposition of a single `fermatOrderedXi` term in the `m ∈ {1,2,3}` case (`r ∈ S`, `c i = b i`). -/
theorem fermatOverlap_term_pullback_m_pos {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (ia : FermatChartIndex) {j r : Fin 6} (hij : ia.val.1 ≠ j) (hja : j ≠ ia.val.2)
    (hrS : r ∈ ((Finset.univ.erase ia.val.1).erase j).erase ia.val.2)
    (e : Fin 6 → ℕ) (he : ∀ s, e s ≤ 4) (c : Fin 6 → ℕ) (hci_eq : c ia.val.1 = fermatB q e ia.val.1)
    (φ : FermatBase p →ₐ[ZMod p] A) (v : Fin 6 → A)
    (hsum_v : ∑ s : Fin 6, v s ^ 6 = 0)
    (hva : v ia.val.2 = 1)
    (hcoord : ∀ u : Fin 4, φ (MvPolynomial.X u) = v (fermatCoordinateEquiv ia u).val)
    (hvi6 : v ia.val.1 ^ 6 = -(φ (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6)))
    (ui : IsRingUnit (v ia.val.1)) (uj : IsRingUnit (v j)) :
    let i := ia.val.1
    let a := ia.val.2
    let S := ((Finset.univ.erase i).erase j).erase a
    let hjmem : j ∈ fermatCoordinateSet i a :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩
    let hrmem : r ∈ fermatCoordinateSet i a := by
      simp only [fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hrS ⊢
      exact ⟨hrS.2.2, hrS.1⟩
    let m_j : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
    let m_r : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨r, hrmem⟩
    let S_j : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m_j, by
      change (Finset.univ.erase m_j).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m_j), Finset.card_fin]⟩
    let S_r : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m_r, by
      change (Finset.univ.erase m_r).card = 3
      rw [Finset.card_erase_of_mem (Finset.mem_univ m_r), Finset.card_fin]⟩
    let a_exp_j : Fin 4 → ℕ := fun u ↦
      if u = m_j then 0
      else e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
        if u = m_r then 6 else 0
    let a_exp_r : Fin 4 → ℕ := fun u ↦
      if u = m_j then 5
      else e (fermatCoordinateEquiv ia u).val + 6 * c (fermatCoordinateEquiv ia u).val +
        if u = m_r then 1 else 0
    let sgn_r : ℤ := -(fermatEpsInt j r a *
      (-1 : ℤ) ^ ((S.erase r).filter (· < i)).card *
      (-1 : ℤ) ^ ((S.erase r).filter (· < j)).card)
    deRhamMap φ 3 (polyFormBasis (ZMod p) 4 3 S_j) =
      fermatWedge p v 3 ((fermatCoordinateSet i a).erase j)
        (by rw [Finset.card_erase_of_mem hjmem, fermatCoordinateSet_card ia.property]) →
    deRhamMap φ 3 (polyFormBasis (ZMod p) 4 3 S_r) =
      fermatWedge p v 3 ((fermatCoordinateSet i a).erase r)
        (by rw [Finset.card_erase_of_mem hrmem, fermatCoordinateSet_card ia.property]) →
    (algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c r) *
      (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
      (∏ s ∈ Finset.univ.erase j, v s ^ (e s + 6 * c s)) * v r) •
      fermatOmega3 p v j r =
      (FrobTwist.tmul (ZMod p) p A
        ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (5 - e i))) *
          (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (5 - e j))))
        (fermatOrderedXiCoeff p q e j c r * (-(fermatEpsInt i j a : ZMod p)))) •
      deRhamMap φ 3
        ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp_j) (1 : ZMod p) *
            (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) ^ (p - 1)) •
          polyFormBasis (ZMod p) 4 3 S_j) +
      (FrobTwist.tmul (ZMod p) p A
        ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (5 - e i))) *
          (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (5 - e j))))
        (fermatOrderedXiCoeff p q e j c r * (sgn_r : ZMod p))) •
      deRhamMap φ 3
        ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp_r) (1 : ZMod p) *
            (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) ^ (p - 1)) •
          polyFormBasis (ZMod p) 4 3 S_r) := by
  intro i a S hjmem hrmem m_j m_r S_j S_r a_exp_j a_exp_r sgn_r hbasis_j hbasis_r
  have htriple : i ≠ j ∧ i ≠ a ∧ j ≠ a := ⟨hij, ia.property, hja⟩
  have hmj_val : (fermatCoordinateEquiv ia m_j).val = j :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨j, hjmem⟩)
  have hmr_val : (fermatCoordinateEquiv ia m_r).val = r :=
    congrArg Subtype.val ((fermatCoordinateEquiv ia).apply_symm_apply ⟨r, hrmem⟩)
  have hrj : r ≠ j := by simp only [Finset.mem_erase] at hrS; exact hrS.2.1
  have hmr_ne_mj : m_r ≠ m_j := fun heq ↦ hrj (by rw [← hmr_val, heq, hmj_val])
  have hprod_erase_j : ∏ s ∈ Finset.univ.erase j, v s ^ (e s + 6 * c s) =
      v i ^ (e i + 6 * fermatB q e i) * ∏ s ∈ S, v s ^ (e s + 6 * c s) := by
    have h1 := Finset.mul_prod_erase (Finset.univ.erase j) (fun s ↦ v s ^ (e s + 6 * c s))
      (Finset.mem_erase.mpr ⟨hja.symm, Finset.mem_univ a⟩)
    have h2 := Finset.mul_prod_erase ((Finset.univ.erase j).erase a) (fun s ↦ v s ^ (e s + 6 * c s))
      (Finset.mem_erase.mpr ⟨ia.property, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩)
    have hset : ((Finset.univ.erase j).erase a).erase i = S := by
      ext s; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    rw [hva, one_pow, one_mul] at h1; rw [hset] at h2; rw [← h1, ← h2, hci_eq]
  have hvi_pow : v i ^ (e i + 6 * fermatB q e i) * (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5)) =
      (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (p * (5 - e i)))) * (v i ^ 6) ^ (p - 1) := by
    let invi := @Units.val A (ringMonoid A) ui.unit⁻¹
    have hmul : v i * invi = 1 := isRingUnit_mul_inv ui
    have hexp2 : p * (5 - e i) + (e i + 6 * fermatB q e i) = 6 * (p - 1) + 5 := by
      have hi := he i; have hp1 : p - 1 = 6 * q := by omega
      have hsub : 5 - e i + e i = 5 := Nat.sub_add_cancel (by omega)
      have h1 := fermat_e_add_six_b hq e i
      nlinarith
    change v i ^ (e i + 6 * fermatB q e i) * invi ^ 5 = invi ^ (p * (5 - e i)) * (v i ^ 6) ^ (p - 1)
    rw [← pow_mul]
    calc
      v i ^ (e i + 6 * fermatB q e i) * invi ^ 5 =
          (v i * invi) ^ (p * (5 - e i)) * (v i ^ (e i + 6 * fermatB q e i) * invi ^ 5) := by
        rw [hmul, one_pow, one_mul]
      _ = invi ^ (p * (5 - e i)) * (v i ^ (p * (5 - e i) + (e i + 6 * fermatB q e i)) * invi ^ 5) := by
        rw [mul_pow, pow_add]; ring
      _ = invi ^ (p * (5 - e i)) * (v i ^ (6 * (p - 1) + 5) * invi ^ 5) := by rw [hexp2]
      _ = invi ^ (p * (5 - e i)) * (v i ^ (6 * (p - 1)) * (v i * invi) ^ 5) := by
        rw [pow_add, mul_pow]; ring
      _ = invi ^ (p * (5 - e i)) * v i ^ (6 * (p - 1)) := by rw [hmul, one_pow, mul_one]
  have hneg1_p1 : (-1 : A) ^ (p - 1) = 1 := by
    have heven : p - 1 = 2 * (3 * q) := by omega
    rw [heven, pow_mul, neg_one_sq, one_pow]
  have hvi6_p1 : (v i ^ 6) ^ (p - 1) =
      (φ (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6)) ^ (p - 1) := by
    rw [hvi6, neg_pow, hneg1_p1, one_mul]
  have hpow_p : ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (5 - e i))) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (5 - e j)))) ^ p =
      (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ (p * (5 - e i)))) *
        (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) := by
    rw [mul_pow]; congr 1
    · change ((@Units.val A (ringMonoid A) ui.unit⁻¹) ^ (5 - e i)) ^ p =
        (@Units.val A (ringMonoid A) ui.unit⁻¹) ^ (p * (5 - e i))
      rw [← pow_mul, mul_comm]
    · change ((@Units.val A (ringMonoid A) uj.unit⁻¹) ^ (5 - e j)) ^ p =
        (@Units.val A (ringMonoid A) uj.unit⁻¹) ^ (p * (5 - e j))
      rw [← pow_mul, mul_comm]
  have hmon_aj : φ (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp_j) (1 : ZMod p)) =
      (∏ s ∈ S, v s ^ (e s + 6 * c s)) * v r * v r ^ 5 := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
      Finsupp.prod_fintype _ _ (by simp), map_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_j),
      finsupp_symm_apply]
    have h0j : a_exp_j m_j = 0 := by simp [a_exp_j]
    rw [h0j, pow_zero, map_one, one_mul,
      ← Finset.mul_prod_erase (Finset.univ.erase m_j) _
        (Finset.mem_erase.mpr ⟨hmr_ne_mj, Finset.mem_univ m_r⟩),
      finsupp_symm_apply]
    have hrj_exp : a_exp_j m_r = e r + 6 * c r + 6 := by simp [a_exp_j, hmr_ne_mj, hmr_val]
    rw [hrj_exp, map_pow, hcoord, hmr_val]
    have hrest : ∏ u ∈ (Finset.univ.erase m_j).erase m_r,
        φ (MvPolynomial.X u ^ (Finsupp.equivFunOnFinite.symm a_exp_j) u) =
        ∏ s ∈ S.erase r, v s ^ (e s + 6 * c s) := by
      rw [← fermatCoordinateEquiv_erase_jr_prod ia hjmem hrmem (fun s ↦ v s ^ (e s + 6 * c s))]
      apply Finset.prod_congr rfl
      intro u hu
      have h1 := (Finset.mem_erase.mp hu).1
      have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      rw [map_pow, hcoord, finsupp_symm_apply]
      simp only [a_exp_j, ite_eq_right h2, ite_eq_right h1, add_zero]
    rw [hrest, ← Finset.mul_prod_erase S (fun s ↦ v s ^ (e s + 6 * c s)) hrS, pow_add]
    ring
  have hmon_ar : φ (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a_exp_r) (1 : ZMod p)) =
      v j ^ 5 * (∏ s ∈ S, v s ^ (e s + 6 * c s)) * v r := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
      Finsupp.prod_fintype _ _ (by simp), map_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_j),
      finsupp_symm_apply]
    have h0r : a_exp_r m_j = 5 := by simp [a_exp_r]
    rw [h0r, map_pow, hcoord, hmj_val,
      ← Finset.mul_prod_erase (Finset.univ.erase m_j) _
        (Finset.mem_erase.mpr ⟨hmr_ne_mj, Finset.mem_univ m_r⟩),
      finsupp_symm_apply]
    have hrr_exp : a_exp_r m_r = e r + 6 * c r + 1 := by simp [a_exp_r, hmr_ne_mj, hmr_val]
    rw [hrr_exp, map_pow, hcoord, hmr_val]
    have hrest : ∏ u ∈ (Finset.univ.erase m_j).erase m_r,
        φ (MvPolynomial.X u ^ (Finsupp.equivFunOnFinite.symm a_exp_r) u) =
        ∏ s ∈ S.erase r, v s ^ (e s + 6 * c s) := by
      rw [← fermatCoordinateEquiv_erase_jr_prod ia hjmem hrmem (fun s ↦ v s ^ (e s + 6 * c s))]
      apply Finset.prod_congr rfl
      intro u hu
      have h1 := (Finset.mem_erase.mp hu).1
      have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      rw [map_pow, hcoord, finsupp_symm_apply]
      simp only [a_exp_r, ite_eq_right h2, ite_eq_right h1, add_zero]
    rw [hrest, ← Finset.mul_prod_erase S (fun s ↦ v s ^ (e s + 6 * c s)) hrS, pow_succ]
    ring
  rw [fermatOmega3_expand_for_overlap hq v hsum_v htriple hrS hva ui, smul_add]
  congr 1
  · refine fermat_pullback_smul_smul_eq φ 3 _ _ _ _ _ hbasis_j _ _ ?_
    rw [hprod_erase_j, map_mul φ, map_pow φ, hmon_aj, hpow_p, map_mul, map_neg, map_intCast,
      zsmul_eq_mul, ← hvi6_p1]
    calc
      algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c r) *
          (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
          (v i ^ (e i + 6 * fermatB q e i) * ∏ s ∈ S, v s ^ (e s + 6 * c s)) * v r *
          -((fermatEpsInt i j a : A) * ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5)) * v r ^ 5)) =
        algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c r) *
          (-(fermatEpsInt i j a : A)) *
          (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
          (v i ^ (e i + 6 * fermatB q e i) * (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5))) *
          ((∏ s ∈ S, v s ^ (e s + 6 * c s)) * v r * v r ^ 5) := by ring
      _ = _ := by rw [hvi_pow]; ring
  · refine fermat_pullback_smul_smul_eq φ 3 _ _ _ _ _ hbasis_r _ _ ?_
    rw [hprod_erase_j, map_mul φ, map_pow φ, hmon_ar, hpow_p, map_mul, map_intCast,
      zsmul_eq_mul, ← hvi6_p1]
    calc
      algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c r) *
          (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
          (v i ^ (e i + 6 * fermatB q e i) * ∏ s ∈ S, v s ^ (e s + 6 * c s)) * v r *
          ((sgn_r : A) * ((@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5)) * v j ^ 5)) =
        algebraMap (ZMod p) A (fermatOrderedXiCoeff p q e j c r) *
          (sgn_r : A) *
          (@Units.val A (ringMonoid A) (uj.unit⁻¹ ^ (p * (5 - e j)))) *
          (v i ^ (e i + 6 * fermatB q e i) * (@Units.val A (ringMonoid A) (ui.unit⁻¹ ^ 5))) *
          (v j ^ 5 * (∏ s ∈ S, v s ^ (e s + 6 * c s)) * v r) := by ring
      _ = _ := by rw [hvi_pow]; ring

private theorem fermat_pick_ne_last (p Nj : ℕ) (b c : Fin 6 → ℕ)
    (j a : Fin 6) (hja : j ≠ a) (ord_j : Fin 5 ≃ {r : Fin 6 // r ≠ j})
    (hord4 : (ord_j 4).val = a) (m : Fin 5)
    (hlt_eq : ∀ t : Fin 5, t < m → c (ord_j t).val = b (ord_j t).val)
    (hsum_c : ∑ s ∈ Finset.univ.erase j, c s = Nj)
    (hba_lt : b a < p) (hsum_er : ∑ s ∈ Finset.univ.erase j, b s = Nj + p) :
    m ≠ 4 := by
  intro hm4
  have hlt_all : ∀ t : Fin 5, t < 4 → c (ord_j t).val = b (ord_j t).val :=
    fun t ht ↦ hlt_eq t (hm4 ▸ ht)
  have hbi : ∑ s ∈ (Finset.univ.erase j).erase a, b s ≤ Nj := by
    have heq_on : ∑ s ∈ (Finset.univ.erase j).erase a, c s =
        ∑ s ∈ (Finset.univ.erase j).erase a, b s := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsj : s ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      have hsa : s ≠ a := (Finset.mem_erase.mp hs).1
      let t := ord_j.symm ⟨s, hsj⟩
      have hts : (ord_j t).val = s := congrArg Subtype.val (ord_j.apply_symm_apply ⟨s, hsj⟩)
      have ht4 : t < 4 := by
        have hne4 : t ≠ 4 := fun h4 ↦ hsa (by rw [← hts, h4]; exact hord4)
        omega
      rw [← hts]; exact hlt_all t ht4
    rw [← heq_on, ← hsum_c]
    exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  have hsp := Finset.sum_erase_add (Finset.univ.erase j) b
    (Finset.mem_erase.mpr ⟨hja.symm, Finset.mem_univ a⟩)
  omega

/-- Evaluation of a single term `c` of `fermatOrderedXiExpr` under `etaleCartierCoordinateMap`
on the overlap `V_{i,a} ∩ V_{j,a}` (`i ≠ j`). -/
theorem fermatOverlap_term_cartier {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    {ia jb : FermatChartIndex} (hij : ia.val.1 ≠ jb.val.1) (hab : ia.val.2 = jb.val.2)
    (c : ↥(finsetCompositions (Finset.univ.erase jb.val.1) (fermatN q e jb.val.1))) :
    letI := fermatOverlap_hasEtaleFrobSquare hq ia jb
    let i := ia.val.1
    let j := jb.val.1
    let a := ia.val.2
    let hja : j ≠ a := by change jb.val.1 ≠ ia.val.2; rw [hab]; exact jb.property
    let htriple : i ≠ j ∧ i ≠ a ∧ j ≠ a := ⟨hij, ia.property, hja⟩
    let ord_j := fermatOverlapOrd htriple
    let m := fermatPickIndex hq e hsum he j ord_j c.val c.property
    let r := (ord_j m).val
    let b := fermatB q e
    let Nj := fermatN q e j
    let S_gt : Finset (Fin 6) := (Finset.univ.filter (m < ·)).image (fun t ↦ (ord_j t).val)
    let v := fermatOverlapVar p ia jb
    let uj := (fermatOverlapVar_isUnit_j p ia jb).unit
    etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
      ((algebraMap (ZMod p) (fermatOverlapRing p ia jb) (fermatOrderedXiCoeff p q e j c.val r) *
        (@Units.val _ (ringMonoid _) (uj⁻¹ ^ (p * (5 - e j)))) *
        (∏ s ∈ Finset.univ.erase j, v s ^ (e s + 6 * c.val s)) * v r) •
        fermatOmega3 p v j r) =
    -(if c.val r < b r ∧ ∀ s ∈ S_gt, c.val s ≤ b s then
        ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r + c.val r) *
          (Nat.multinomial (Finset.univ.erase j) c.val : ZMod p) *
          (Nat.multinomial S_gt (fun s ↦ b s - c.val s) : ZMod p) *
          ((6 : ZMod p) * ((c.val r : ZMod p) - (b r : ZMod p)))⁻¹
      else 0) • fermatGammaTwist p e ia jb := by
  have := fermatOverlap_hasEtaleFrobSquare hq ia jb
  intro i j a hja htriple ord_j m r b Nj S_gt v uj
  let S := ((Finset.univ.erase i).erase j).erase a
  have hjmem : j ∈ fermatCoordinateSet i a :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩
  let m_j : Fin 4 := (fermatCoordinateEquiv ia).symm ⟨j, hjmem⟩
  let S_j : Set.powersetCard (Fin 4) 3 := ⟨Finset.univ.erase m_j, by
    change (Finset.univ.erase m_j).card = 3
    rw [Finset.card_erase_of_mem (Finset.mem_univ m_j), Finset.card_fin]⟩
  let ui := (fermatOverlapVar_isUnit_i p ia jb).unit
  have hva : v a = 1 := fermatOverlapVar_proj p ia jb
  have hcoord (u : Fin 4) : fermatOverlapCoordinates p ia jb (MvPolynomial.X u) =
      v (fermatCoordinateEquiv ia u).val := by
    change fermatOverlapResLeft p ia jb (fermatChartCoordinates p ia (MvPolynomial.X u)) = _
    rw [← fermatChartVariable_independent]; rfl
  have hvi6 : v i ^ 6 = -(fermatOverlapCoordinates p ia jb
      (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6)) := by
    have hrel := congrArg (fermatOverlapResLeft p ia jb) (fermatChart_relation p ia)
    rw [map_add, map_add, map_pow, map_one, map_sum, map_zero] at hrel
    have hvi_eq : fermatOverlapResLeft p ia jb (fermatChartImplicit p ia) = v i := by
      rw [← fermatChartVariable_implicit]; rfl
    rw [hvi_eq] at hrel
    have hcomp : fermatOverlapCoordinates p ia jb
        (1 + ∑ u : Fin 4, (MvPolynomial.X u : FermatBase p) ^ 6) =
        1 + ∑ u : Fin 4, fermatOverlapResLeft p ia jb
          (fermatChartCoordinates p ia (MvPolynomial.X u) ^ 6) := by
      change fermatOverlapResLeft p ia jb (fermatChartCoordinates p ia _) = _
      simp only [map_add, map_one, map_sum, map_pow]
    rw [hcomp]
    exact eq_neg_of_add_eq_zero_left hrel
  have hgam_twist : fermatGammaTwist p e ia jb =
      (FrobTwist.tmul (ZMod p) p (fermatOverlapRing p ia jb)
        ((@Units.val _ (ringMonoid _) (ui⁻¹ ^ (5 - e i))) *
          (@Units.val _ (ringMonoid _) (uj⁻¹ ^ (5 - e j))) *
          ∏ s ∈ S, v s ^ e s)
        ((36 : ZMod p)⁻¹ * (fermatEpsInt i j a : ZMod p))) •
      deRhamMap (FrobTwist.map (fermatOverlapCoordinates p ia jb)) 3
        (polynomialTwistFormEquiv (ZMod p) p 4 3 (polyFormBasis (ZMod p) 4 3 S_j)) :=
    (fermatGammaExpr_twist_eq_smul_basis v e he htriple hva
      (fermatOverlapVar_isUnit_i p ia jb) (fermatOverlapVar_isUnit_j p ia jb)).trans
      (congrArg _ (fermatOverlap_twist_basis3_eq ia jb hjmem).symm)
  have hmon_e := fermatOverlap_monomial_S_eval ia hjmem (fermatOverlapCoordinates p ia jb) v hcoord e
  have hcr_ne : c.val r ≠ b r := fermatPickIndex_ne hq e hsum he j ord_j c.val c.property
  have hlt_eq : ∀ t : Fin 5, t < m → c.val (ord_j t).val = b (ord_j t).val :=
    fun t ht ↦ fermatPickIndex_eq_of_lt hq e hsum he j ord_j c.val c.property ht
  have hm_ne4 : m ≠ 4 :=
    fermat_pick_ne_last p Nj b c.val j a hja ord_j (fermatOverlapOrd_four htriple) m
      hlt_eq (mem_finsetCompositions.mp c.property).2
      (scaled_exponent_bounds hq e he a).2 (fermatB_sum_erase hq e hsum he j)
  by_cases hm0 : m = 0
  · have hri : r = i := by simp only [r, hm0]; exact fermatOverlapOrd_zero htriple
    have hSgt_eq : S_gt = insert a S := by
      ext s
      simp only [S_gt, hm0, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase, and_true]
      constructor
      · rintro ⟨t, ht, rfl⟩
        by_cases ht4 : t = 4
        · left; rw [ht4]; exact fermatOverlapOrd_four htriple
        · right
          have hmS := fermatOverlapOrd_mem_S htriple (ne_of_gt ht) ht4
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hmS; exact hmS
      · rintro (rfl | ⟨hsa, hsj, hsi⟩)
        · exact ⟨4, by decide, fermatOverlapOrd_four htriple⟩
        · let t := ord_j.symm ⟨s, hsj⟩
          have hts : (ord_j t).val = s := congrArg Subtype.val (ord_j.apply_symm_apply ⟨s, hsj⟩)
          have ht0 : 0 < t := Fin.pos_iff_ne_zero.mpr (fun h0 ↦ hsi (by rw [← hts, h0]; exact fermatOverlapOrd_zero htriple))
          exact ⟨t, ht0, hts⟩
    have hterm_eq :
        (algebraMap (ZMod p) (fermatOverlapRing p ia jb) (fermatOrderedXiCoeff p q e j c.val r) *
          (@Units.val _ (ringMonoid _) (uj⁻¹ ^ (p * (5 - e j)))) *
          (∏ s ∈ Finset.univ.erase j, v s ^ (e s + 6 * c.val s)) * v r) •
          fermatOmega3 p v j r =
        (algebraMap (ZMod p) (fermatOverlapRing p ia jb) (fermatOrderedXiCoeff p q e j c.val i) *
          (@Units.val _ (ringMonoid _) (uj⁻¹ ^ (p * (5 - e j)))) *
          (∏ s ∈ Finset.univ.erase j, v s ^ (e s + 6 * c.val s)) * v i) •
          fermatOmega3 p v j i := by rw [hri]
    by_cases hci_lt : c.val i < b i
    · have hpull := fermatOverlap_term_pullback_m0_lt hq ia hij hja e he c.val hci_lt
        (fermatOverlapCoordinates p ia jb) v hva hcoord hvi6
        (fermatOverlapVar_isUnit_i p ia jb) (fermatOverlapVar_isUnit_j p ia jb)
        (fermatOverlap_basis3_eq_wedge3 ia jb hjmem)
      have hpoly := fermatOverlap_polyCartier_m0_lt hq e hsum he ia hij hja c.val c.property hci_lt
      dsimp only at hpoly
      by_cases hgt_le : ∀ s ∈ S_gt, c.val s ≤ b s
      · have hgt_le' : ∀ s ∈ insert a S, c.val s ≤ b s := hSgt_eq ▸ hgt_le
        rw [ite_eq_left hgt_le'] at hpoly
        have hcond : c.val r < b r ∧ ∀ s ∈ S_gt, c.val s ≤ b s := ⟨hri.symm ▸ hci_lt, hgt_le⟩
        have heval := (congrArg (etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3)
          (hterm_eq.trans hpull)).trans
          (etaleCartierCoordinateMap_pullback_monomial (fermatOverlapCoordinates p ia jb) 3 _ _ _ _ _ S_j hpoly)
        have hbi_lt : b i < p := (scaled_exponent_bounds hq e he i).2
        have hpow_nat : Nj + p - b r + c.val r = Nj + (p - b i + c.val i) := by rw [hri]; omega
        have hscalar :
            fermatOrderedXiCoeff p q e j c.val i * (-fermatEpsInt i j a : ZMod p) *
              (-1 : ZMod p) ^ (p - b i + c.val i) *
              (Nat.multinomial (insert a S) (fun s ↦ b s - c.val s) : ZMod p) =
            -(((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r + c.val r) *
              (Nat.multinomial (Finset.univ.erase j) c.val : ZMod p) *
              (Nat.multinomial S_gt (fun s ↦ b s - c.val s) : ZMod p) *
              ((6 : ZMod p) * ((c.val r : ZMod p) - (b r : ZMod p)))⁻¹) *
            ((36 : ZMod p)⁻¹ * (fermatEpsInt i j a : ZMod p)) := by
          unfold fermatOrderedXiCoeff
          rw [fermat_weight_eq_six_sub hq, hpow_nat, pow_add, hSgt_eq, hri]
          ring
        have hring_eq :
            (@Units.val _ (ringMonoid _) (ui⁻¹ ^ (5 - e i))) *
              (@Units.val _ (ringMonoid _) (uj⁻¹ ^ (5 - e j))) *
              fermatOverlapCoordinates p ia jb (MvPolynomial.monomial
                (Finsupp.equivFunOnFinite.symm fun u : Fin 4 ↦
                  if u = m_j then 0 else e (fermatCoordinateEquiv ia u).val) (1 : ZMod p)) =
            (@Units.val _ (ringMonoid _) (ui⁻¹ ^ (5 - e i))) *
              (@Units.val _ (ringMonoid _) (uj⁻¹ ^ (5 - e j))) * ∏ s ∈ S, v s ^ e s :=
          congrArg (_ * ·) hmon_e
        have hstep := heval.trans
          ((congrArg (fun x ↦ (FrobTwist.tmul (ZMod p) p (fermatOverlapRing p ia jb) x _) • _) hring_eq).trans
            (frobTwist_tmul_smul_eq_zmod_smul 3 _ _ _ _ _ hscalar))
        exact hstep.trans (congrArg₂ (· • ·)
          (congrArg Neg.neg (ite_eq_left hcond).symm) hgam_twist.symm)
      · have hgt_le' : ¬ ∀ s ∈ insert a S, c.val s ≤ b s := hSgt_eq ▸ hgt_le
        rw [ite_eq_right hgt_le'] at hpoly
        have hnot : ¬ (c.val r < b r ∧ ∀ s ∈ S_gt, c.val s ≤ b s) := fun h ↦ hgt_le h.2
        have h0 := (congrArg (etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3)
          (hterm_eq.trans hpull)).trans
          (etaleCartierCoordinateMap_pullback_zero (fermatOverlapCoordinates p ia jb) 3 _ _ hpoly)
        exact h0.trans ((zero_smul (ZMod p) _).symm.trans
          (congrArg (· • fermatGammaTwist p e ia jb)
            (neg_zero.symm.trans (congrArg Neg.neg (ite_eq_right hnot).symm))))
    · have hci_gt : b i < c.val i := lt_of_le_of_ne (not_lt.mp hci_lt) (hri ▸ hcr_ne).symm
      have hpull := fermatOverlap_term_pullback_m0_gt hq ia hij hja e c.val hci_gt
        (fermatOverlapCoordinates p ia jb) v hva hcoord hvi6
        (fermatOverlapVar_isUnit_j p ia jb) (fermatOverlap_basis3_eq_wedge3 ia jb hjmem)
      have hpoly0 := fermatOverlap_polyCartier_m0_gt hq e hsum he ia hij hja c.val c.property hci_gt
      have hnot : ¬ (c.val r < b r ∧ ∀ s ∈ S_gt, c.val s ≤ b s) := fun h ↦ hci_lt (hri ▸ h.1)
      have h0 := (congrArg (etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3)
        (hterm_eq.trans hpull)).trans
        (etaleCartierCoordinateMap_pullback_zero (fermatOverlapCoordinates p ia jb) 3 _ _ hpoly0)
      exact h0.trans ((zero_smul (ZMod p) _).symm.trans
        (congrArg (· • fermatGammaTwist p e ia jb)
          (neg_zero.symm.trans (congrArg Neg.neg (ite_eq_right hnot).symm))))
  · have hrS : r ∈ S := fermatOverlapOrd_mem_S htriple hm0 hm_ne4
    have hrmem : r ∈ fermatCoordinateSet i a := by
      simp only [S, fermatCoordinateSet, Finset.mem_erase, Finset.mem_univ, and_true] at hrS ⊢
      exact ⟨hrS.2.2, hrS.1⟩
    have hci_eq : c.val i = b i := by
      have h0 := hlt_eq 0 (Fin.pos_iff_ne_zero.mpr hm0)
      rwa [fermatOverlapOrd_zero htriple] at h0
    have hpull := fermatOverlap_term_pullback_m_pos hq ia hij hja hrS e he c.val hci_eq
      (fermatOverlapCoordinates p ia jb) v (fermatOverlapVar_sum_sixth_powers p ia jb)
      hva hcoord hvi6 (fermatOverlapVar_isUnit_i p ia jb) (fermatOverlapVar_isUnit_j p ia jb)
      (fermatOverlap_basis3_eq_wedge3 ia jb hjmem) (fermatOverlap_basis3_eq_wedge3 ia jb hrmem)
    have hne_w := fermatPickCoord_weight_ne_zero hq e hsum he j ord_j c.val c.property
    have hpoly_uj := fermatOverlap_polyCartier_m_pos_uj hq e ia hjmem hrmem (ord_j m).property c.val hne_w
    have hadd_eval :
        etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
          ((algebraMap (ZMod p) (fermatOverlapRing p ia jb) (fermatOrderedXiCoeff p q e j c.val r) *
            (@Units.val _ (ringMonoid _) (uj⁻¹ ^ (p * (5 - e j)))) *
            (∏ s ∈ Finset.univ.erase j, v s ^ (e s + 6 * c.val s)) * v r) •
            fermatOmega3 p v j r) =
        etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3 _ :=
      (congrArg (etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3) hpull).trans
        ((map_add (etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3) _ _).trans
          ((congrArg (_ + ·)
            (etaleCartierCoordinateMap_pullback_zero (fermatOverlapCoordinates p ia jb) 3 _ _ hpoly_uj)).trans
            (add_zero _)))
    have hpoly_ur := fermatOverlap_polyCartier_m_pos_ur hq e hsum he ia hij hja c.val c.property
      m hm0 hm_ne4 hlt_eq
    dsimp only at hpoly_ur
    by_cases hcond : c.val r < b r ∧ ∀ s ∈ S_gt, c.val s ≤ b s
    · rw [ite_eq_left hcond] at hpoly_ur
      have heval := hadd_eval.trans
        (etaleCartierCoordinateMap_pullback_monomial (fermatOverlapCoordinates p ia jb) 3 _ _ _ _ _ S_j hpoly_ur)
      have hbr_lt : b r < p := (scaled_exponent_bounds hq e he r).2
      have hpow_nat : Nj + p - b r + c.val r = Nj + (p - b r + c.val r) := by omega
      have hscalar :
          fermatOrderedXiCoeff p q e j c.val r * (-(fermatEpsInt i j a : ZMod p)) *
            ((-1 : ZMod p) ^ (p - b r + c.val r) *
              (Nat.multinomial S_gt (fun s ↦ b s - c.val s) : ZMod p)) =
          -(((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r + c.val r) *
            (Nat.multinomial (Finset.univ.erase j) c.val : ZMod p) *
            (Nat.multinomial S_gt (fun s ↦ b s - c.val s) : ZMod p) *
            ((6 : ZMod p) * ((c.val r : ZMod p) - (b r : ZMod p)))⁻¹) *
          ((36 : ZMod p)⁻¹ * (fermatEpsInt i j a : ZMod p)) := by
        unfold fermatOrderedXiCoeff
        rw [fermat_weight_eq_six_sub hq, hpow_nat, pow_add]
        ring
      have hring_eq :
          (@Units.val _ (ringMonoid _) (ui⁻¹ ^ (5 - e i))) *
            (@Units.val _ (ringMonoid _) (uj⁻¹ ^ (5 - e j))) *
            fermatOverlapCoordinates p ia jb (MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun u : Fin 4 ↦
                if u = m_j then 0 else e (fermatCoordinateEquiv ia u).val) (1 : ZMod p)) =
          (@Units.val _ (ringMonoid _) (ui⁻¹ ^ (5 - e i))) *
            (@Units.val _ (ringMonoid _) (uj⁻¹ ^ (5 - e j))) * ∏ s ∈ S, v s ^ e s :=
        congrArg (_ * ·) hmon_e
      have hstep := heval.trans
        ((congrArg (fun x ↦ (FrobTwist.tmul (ZMod p) p (fermatOverlapRing p ia jb) x _) • _) hring_eq).trans
          (frobTwist_tmul_smul_eq_zmod_smul 3 _ _ _ _ _ hscalar))
      exact hstep.trans (congrArg₂ (· • ·)
        (congrArg Neg.neg (ite_eq_left hcond).symm) hgam_twist.symm)
    · rw [ite_eq_right hcond] at hpoly_ur
      have h0 := hadd_eval.trans
        (etaleCartierCoordinateMap_pullback_zero (fermatOverlapCoordinates p ia jb) 3 _ _ hpoly_ur)
      exact h0.trans ((zero_smul (ZMod p) _).symm.trans
        (congrArg (· • fermatGammaTwist p e ia jb)
          (neg_zero.symm.trans (congrArg Neg.neg (ite_eq_right hcond).symm))))

/-- Step 1 of the overlap Cartier identity on `V_{i,a} ∩ V_{j,a}` (`i ≠ j`):
reducing `etaleCartier (fermatBetaClosed)` to `-etaleCartierCoordinateMap (fermatOrderedXi_j)`. -/
theorem fermatBeta_cartier_same_a_reduction {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    {ia jb : FermatChartIndex} (hij : ia.val.1 ≠ jb.val.1) (hab : ia.val.2 = jb.val.2) :
    letI := fermatOverlap_hasEtaleFrobSquare hq ia jb
    let hja : jb.val.1 ≠ ia.val.2 := by rw [hab]; exact jb.property
    let ord_j : Fin 5 ≃ {r : Fin 6 // r ≠ jb.val.1} :=
      fermatOverlapOrd (⟨hij, ia.property, hja⟩ : ia.val.1 ≠ jb.val.1 ∧ ia.val.1 ≠ ia.val.2 ∧ jb.val.1 ≠ ia.val.2)
    etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
      (fermatBetaClosed hq e hsum he ia jb) =
      -(etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
        (fermatOrderedXiExpr hq e hsum he jb.val.1 ord_j (fermatOverlapVar p ia jb)
          (fermatOverlapVar_isUnit_j p ia jb))) := by
  have hsq_ov := fermatOverlap_hasEtaleFrobSquare hq ia jb
  have hsq_ia := fermatChart_hasEtaleFrobSquare hq ia
  have hsq_jb := fermatChart_hasEtaleFrobSquare hq jb
  intro hja ord_j
  let i := ia.val.1
  let j := jb.val.1
  let a := ia.val.2
  let ord_i : Fin 5 ≃ {r : Fin 6 // r ≠ i} := fermatDefaultOrd i
  let ζ_ia := fermatXi hq e ia -
    fermatOrderedXiExpr hq e hsum he i ord_i (fermatChartVariable p ia)
      (fermatChartVariable_isUnit_i p ia)
  let ζ_jb := fermatXi hq e jb -
    fermatOrderedXiExpr hq e hsum he j ord_j (fermatChartVariable p jb)
      (fermatChartVariable_isUnit_i p jb)
  have hcl_ia : deRhamDiff (ZMod p) (fermatChartRing p ia) 3 ζ_ia = 0 := by
    rw [map_sub, fermatXi_diff hq e hsum he ia,
      fermatOrderedXiExpr_diff hq e hsum he i ord_i (fermatChartVariable p ia)
        (fermatChart_sum_sixth_powers p ia) (fermatChartVariable_isUnit_i p ia),
      fermatPhi_eq_phiExpr e ia, sub_self]
  have hcl_jb : deRhamDiff (ZMod p) (fermatChartRing p jb) 3 ζ_jb = 0 := by
    rw [map_sub, fermatXi_diff hq e hsum he jb,
      fermatOrderedXiExpr_diff hq e hsum he j ord_j (fermatChartVariable p jb)
        (fermatChart_sum_sixth_powers p jb) (fermatChartVariable_isUnit_i p jb),
      fermatPhi_eq_phiExpr e jb, sub_self]
  let v := fermatOverlapVar p ia jb
  have hva : v a = 1 := fermatOverlapVar_proj p ia jb
  have hresR_var : ∀ r : Fin 6, fermatOverlapResRight p ia jb (fermatChartVariable p jb r) = v r := by
    intro r
    rw [fermatOverlapResRight_variable]
    have hvb : v jb.val.2 = 1 := (congrArg v hab.symm).trans hva
    have hinv1 : @Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p ia jb).unit⁻¹ = 1 := by
      have hm := isRingUnit_mul_inv (fermatOverlapVar_isUnit_b p ia jb)
      change v jb.val.2 * _ = 1 at hm
      rw [hvb, one_mul] at hm
      exact hm
    rw [hinv1, mul_one]
  let ω_ord := fermatGamma p e ia jb -
    (fermatOrderedXiExpr hq e hsum he j ord_j v (fermatOverlapVar_isUnit_j p ia jb) -
      deRhamMap (fermatOverlapResLeft p ia jb) 3
        (fermatOrderedXiExpr hq e hsum he i ord_i (fermatChartVariable p ia)
          (fermatChartVariable_isUnit_i p ia)))
  have hpullR : deRhamMap (fermatOverlapResRight p ia jb) 3
      (fermatOrderedXiExpr hq e hsum he j ord_j (fermatChartVariable p jb)
        (fermatChartVariable_isUnit_i p jb)) =
      fermatOrderedXiExpr hq e hsum he j ord_j v (fermatOverlapVar_isUnit_j p ia jb) :=
    fermatOrderedXiExpr_map hq e hsum he j ord_j (fermatOverlapResRight p ia jb)
      (fermatChartVariable p jb) v hresR_var
      (fermatChartVariable_isUnit_i p jb) (fermatOverlapVar_isUnit_j p ia jb)
  have hlin_sub : ∀ {R M N : Type} [Semiring R] [AddCommGroup M] [AddCommGroup N]
      [Module R M] [Module R N] (f : M →ₗ[R] N) (x y : M), f (x - y) = f x - f y :=
    fun f x y ↦ map_sub f x y
  let ωL : deRhamModule (ZMod p) (fermatOverlapRing p ia jb) 3 :=
    deRhamMap (fermatOverlapResLeft p ia jb) 3 ζ_ia
  let ωR : deRhamModule (ZMod p) (fermatOverlapRing p ia jb) 3 :=
    deRhamMap (fermatOverlapResRight p ia jb) 3 ζ_jb
  have hbeta_split : fermatBeta hq e ia jb = ω_ord + (ωL - ωR) := by
    have hLsub := hlin_sub (deRhamMap (fermatOverlapResLeft p ia jb) 3) (fermatXi hq e ia)
      (fermatOrderedXiExpr hq e hsum he i ord_i (fermatChartVariable p ia)
        (fermatChartVariable_isUnit_i p ia))
    have hRsub := hlin_sub (deRhamMap (fermatOverlapResRight p ia jb) 3) (fermatXi hq e jb)
      (fermatOrderedXiExpr hq e hsum he j ord_j (fermatChartVariable p jb)
        (fermatChartVariable_isUnit_i p jb))
    have halg : ∀ {M : Type} [AddCommGroup M] (g xL xR oL oR : M),
        g - (xR - xL) = (g - (oR - oL)) + ((xL - oL) - (xR - oR)) := fun _ _ _ _ _ ↦ by abel
    exact (halg _ _ _ _ _).trans (congrArg₂ (· + ·) rfl
      (congrArg₂ (· - ·) hLsub.symm ((congrArg (fun t ↦ _ - t) hpullR.symm).trans hRsub.symm)))
  have hcl_L : deRhamDiff (ZMod p) (fermatOverlapRing p ia jb) 3 ωL = 0 :=
    (deRhamMap_diff (fermatOverlapResLeft p ia jb) 3 ζ_ia).symm.trans
      ((congrArg (deRhamMap (fermatOverlapResLeft p ia jb) 4) hcl_ia).trans (map_zero _))
  have hcl_R : deRhamDiff (ZMod p) (fermatOverlapRing p ia jb) 3 ωR = 0 :=
    (deRhamMap_diff (fermatOverlapResRight p ia jb) 3 ζ_jb).symm.trans
      ((congrArg (deRhamMap (fermatOverlapResRight p ia jb) 4) hcl_jb).trans (map_zero _))
  let cycL : (deRhamFrobComplex (ZMod p) p (fermatOverlapRing p ia jb)).cycles (Int.ofNat 3) := ⟨ωL, hcl_L⟩
  let cycR : (deRhamFrobComplex (ZMod p) p (fermatOverlapRing p ia jb)).cycles (Int.ofNat 3) := ⟨ωR, hcl_R⟩
  have hcl_ord : deRhamDiff (ZMod p) (fermatOverlapRing p ia jb) 3 ω_ord = 0 := by
    have hsub_cl : ω_ord = fermatBeta hq e ia jb - (ωL - ωR) :=
      eq_sub_of_add_eq hbeta_split.symm
    have h1 := linearMap_sub_sub (deRhamDiff (ZMod p) (fermatOverlapRing p ia jb) 3)
      (fermatBeta hq e ia jb) ωL ωR
    exact (congrArg (deRhamDiff (ZMod p) (fermatOverlapRing p ia jb) 3) hsub_cl).trans
      (h1.trans ((congrArg₂ (· - ·) (fermatBeta_deRham_closed hq e hsum he ia jb)
        ((congrArg₂ (· - ·) hcl_L hcl_R).trans (sub_self _))).trans (sub_self _)))
  have hC_L : etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3 cycL = 0 :=
    (etaleCartier_natural (ZMod p) p 4 (fermatChartCoordinates p ia) 4
      (fermatOverlapCoordinates p ia jb) (fermatOverlapResLeft p ia jb) 3 ⟨ζ_ia, hcl_ia⟩).trans
      ((congrArg (deRhamMap (FrobTwist.map (fermatOverlapResLeft p ia jb)) 3)
        (fermatXi_sub_orderedXi_cartier_zero hq e hsum he ia ord_i hcl_ia)).trans (map_zero _))
  have hC_R : etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3 cycR = 0 :=
    (etaleCartier_natural (ZMod p) p 4 (fermatChartCoordinates p jb) 4
      (fermatOverlapCoordinates p ia jb) (fermatOverlapResRight p ia jb) 3 ⟨ζ_jb, hcl_jb⟩).trans
      ((congrArg (deRhamMap (FrobTwist.map (fermatOverlapResRight p ia jb)) 3)
        (fermatXi_sub_orderedXi_cartier_zero hq e hsum he jb ord_j hcl_jb)).trans (map_zero _))
  have hcyc_eq : fermatBetaClosed hq e hsum he ia jb = ⟨ω_ord, hcl_ord⟩ + (cycL - cycR) :=
    Subtype.ext hbeta_split
  have hC1 : etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
        (fermatBetaClosed hq e hsum he ia jb) =
      etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3 ⟨ω_ord, hcl_ord⟩ := by
    have hadd := map_add (etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3)
      ⟨ω_ord, hcl_ord⟩ (cycL - cycR)
    have hsub := hlin_sub (etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3) cycL cycR
    exact (congrArg (etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3) hcyc_eq).trans
      (hadd.trans ((congrArg (_ + ·) (hsub.trans ((congrArg₂ (· - ·) hC_L hC_R).trans (sub_self _)))).trans
        (add_zero _)))
  have hC2 : etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3 ⟨ω_ord, hcl_ord⟩ =
      etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3 ω_ord :=
    etaleCartier_eq_coefficients (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3 ⟨ω_ord, hcl_ord⟩
  have hC_ord_i : etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
      (deRhamMap (fermatOverlapResLeft p ia jb) 3
        (fermatOrderedXiExpr hq e hsum he i ord_i (fermatChartVariable p ia)
          (fermatChartVariable_isUnit_i p ia))) = 0 :=
    (@etaleCartierCoordinateMap_natural_comp (ZMod p) _ p _ _ (fermatChartRing p ia)
      (fermatOverlapRing p ia jb) _ _ _ _ 4 (fermatChartCoordinates p ia) hsq_ia
      (fermatOverlapResLeft p ia jb) hsq_ov 3 _).trans
      ((congrArg (deRhamMap (FrobTwist.map (fermatOverlapResLeft p ia jb)) 3)
        (fermatOrderedXi_coordinateCartier_zero hq e hsum he ia ord_i)).trans (map_zero _))
  have hC3 := linearMap_sub_sub
    (etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3)
    (fermatGamma p e ia jb)
    (fermatOrderedXiExpr hq e hsum he j ord_j v (fermatOverlapVar_isUnit_j p ia jb))
    (deRhamMap (fermatOverlapResLeft p ia jb) 3
      (fermatOrderedXiExpr hq e hsum he i ord_i (fermatChartVariable p ia)
        (fermatChartVariable_isUnit_i p ia)))
  exact hC1.trans (hC2.trans (hC3.trans
    ((congrArg₂ (· - ·) (fermatGamma_coordinateCartier_zero hq e hsum he hij hab)
      ((congrArg (_ - ·) hC_ord_i).trans (sub_zero _))).trans (zero_sub _))))

/-- Pure combinatorial total of the stage-sum coefficients across all compositions `c`. -/
theorem fermat_ordered_stage_total {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (j : Fin 6) (ord_j : Fin 5 ≃ {r : Fin 6 // r ≠ j}) :
    let b := fermatB q e
    let Nj := fermatN q e j
    (∑ c ∈ (finsetCompositions (Finset.univ.erase j) Nj).attach,
      let m := fermatPickIndex hq e hsum he j ord_j c.val c.property
      let r := (ord_j m).val
      let S_gt : Finset (Fin 6) := (Finset.univ.filter (m < ·)).image (fun t ↦ (ord_j t).val)
      if c.val r < b r ∧ ∀ s ∈ S_gt, c.val s ≤ b s then
        ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r + c.val r) *
          (Nat.multinomial (Finset.univ.erase j) c.val : ZMod p) *
          (Nat.multinomial S_gt (fun s ↦ b s - c.val s) : ZMod p) *
          ((6 : ZMod p) * ((c.val r : ZMod p) - (b r : ZMod p)))⁻¹
      else 0) = -(fermatMultinomial p e : ZMod p) := by
  intro b Nj
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin 5)))
    (g := fun c : ↥(finsetCompositions (Finset.univ.erase j) Nj) ↦
      fermatPickIndex hq e hsum he j ord_j c.val c.property)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfiber_sum : ∀ m : Fin 5,
      (∑ c ∈ (finsetCompositions (Finset.univ.erase j) Nj).attach.filter
          (fun c ↦ fermatPickIndex hq e hsum he j ord_j c.val c.property = m),
        let m' := fermatPickIndex hq e hsum he j ord_j c.val c.property
        let r := (ord_j m').val
        let S_gt : Finset (Fin 6) := (Finset.univ.filter (m' < ·)).image (fun t ↦ (ord_j t).val)
        if c.val r < b r ∧ ∀ s ∈ S_gt, c.val s ≤ b s then
          ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r + c.val r) *
            (Nat.multinomial (Finset.univ.erase j) c.val : ZMod p) *
            (Nat.multinomial S_gt (fun s ↦ b s - c.val s) : ZMod p) *
            ((6 : ZMod p) * ((c.val r : ZMod p) - (b r : ZMod p)))⁻¹
        else 0) =
      if ∑ s ∈ (Finset.univ.filter (· < m)).image (fun t ↦ (ord_j t).val), b s ≤ Nj ∧
          Nj < ∑ s ∈ (Finset.univ.filter (· < m)).image (fun t ↦ (ord_j t).val), b s + b (ord_j m).val then
        -(fermatMultinomial p e : ZMod p)
      else 0 := by
    intro m
    let r := (ord_j m).val
    let S_gt : Finset (Fin 6) := (Finset.univ.filter (m < ·)).image (fun t ↦ (ord_j t).val)
    let stageSet := (finsetCompositions (Finset.univ.erase j) Nj).filter
      (fun c ↦ (∀ t : Fin 5, t < m → c (ord_j t).val = b (ord_j t).val) ∧ c r < b r ∧
        ∀ s ∈ S_gt, c s ≤ b s)
    rw [← fermat_stage_sum_eval hq e hsum he j ord_j m]
    trans (∑ c ∈ ((finsetCompositions (Finset.univ.erase j) Nj).attach.filter
        (fun c ↦ fermatPickIndex hq e hsum he j ord_j c.val c.property = m)).filter
          (fun c ↦ c.val r < b r ∧ ∀ s ∈ S_gt, c.val s ≤ b s),
      ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r + c.val r) *
        (Nat.multinomial (Finset.univ.erase j) c.val : ZMod p) *
        (Nat.multinomial S_gt (fun s ↦ b s - c.val s) : ZMod p) *
        ((6 : ZMod p) * ((c.val r : ZMod p) - (b r : ZMod p)))⁻¹)
    · symm
      rw [Finset.sum_filter]
      symm
      apply Finset.sum_congr rfl
      intro c hc
      dsimp only
      rw [(Finset.mem_filter.mp hc).2]
    · refine Finset.sum_bij (fun c _ ↦ c.val) ?_ ?_ ?_ ?_
      · intro c hc
        obtain ⟨hc1, hcond⟩ := Finset.mem_filter.mp hc
        have hm_eq := (Finset.mem_filter.mp hc1).2
        refine Finset.mem_filter.mpr ⟨c.property, ?_, hcond⟩
        intro t ht
        exact fermatPickIndex_eq_of_lt hq e hsum he j ord_j c.val c.property (hm_eq.symm ▸ ht)
      · intro c₁ _ c₂ _ h; exact Subtype.ext h
      · intro c hc
        obtain ⟨hcomp, hlt_eq, hcr_lt, hgt_le⟩ := Finset.mem_filter.mp hc
        have hpick : fermatPickIndex hq e hsum he j ord_j c hcomp = m := by
          apply le_antisymm
          · unfold fermatPickIndex
            exact Finset.min'_le (Finset.univ.filter fun m' : Fin 5 ↦
                c (ord_j m').val ≠ fermatB q e (ord_j m').val) m
              (Finset.mem_filter.mpr ⟨Finset.mem_univ m, ne_of_lt hcr_lt⟩)
          · by_contra hlt
            exact fermatPickIndex_ne hq e hsum he j ord_j c hcomp (hlt_eq _ (not_le.mp hlt))
        exact ⟨⟨c, hcomp⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_attach _ _, hpick⟩, hcr_lt, hgt_le⟩, rfl⟩
      · intro _ _; rfl
  rw [Finset.sum_congr rfl fun m _ ↦ hfiber_sum m]
  let pref (m : Fin 5) : ℕ :=
    ∑ s ∈ (Finset.univ.filter (· < m)).image (fun t ↦ (ord_j t).val), b s
  have hord_inj : Function.Injective (fun t : Fin 5 ↦ (ord_j t).val) :=
    fun t₁ t₂ h ↦ ord_j.injective (Subtype.ext h)
  have hpref_eq (m : Fin 5) : pref m = ∑ t ∈ Finset.univ.filter (· < m), b (ord_j t).val :=
    Finset.sum_image fun _ _ _ _ h ↦ hord_inj h
  have hpref_add (m : Fin 5) : pref m + b (ord_j m).val =
      ∑ t ∈ Finset.univ.filter (· ≤ m), b (ord_j t).val := by
    rw [hpref_eq]
    have hflt : Finset.univ.filter (· ≤ m) = insert m (Finset.univ.filter (· < m)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; omega
    rw [hflt, Finset.sum_insert (by simp), add_comm]
  have hpref_mono : ∀ m₁ m₂ : Fin 5, m₁ < m₂ → pref m₁ + b (ord_j m₁).val ≤ pref m₂ := by
    intro m₁ m₂ hlt
    rw [hpref_add, hpref_eq]
    exact Finset.sum_le_sum_of_subset fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact lt_of_le_of_lt ht hlt
  have hne_active : (Finset.univ.filter fun m : Fin 5 ↦ Nj < pref m + b (ord_j m).val).Nonempty := by
    refine ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ 4, ?_⟩⟩
    rw [hpref_add]
    have hall : Finset.univ.filter (· ≤ (4 : Fin 5)) = Finset.univ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [hall]
    have hbi : ∑ t : Fin 5, b (ord_j t).val = ∑ s ∈ Finset.univ.erase j, b s := by
      let e' : Fin 5 ≃ ↥(Finset.univ.erase j) :=
        ord_j.trans (Equiv.subtypeEquivRight fun s ↦ by simp)
      exact (Equiv.sum_comp e' (fun s : ↥(Finset.univ.erase j) ↦ b s.val)).trans
        (Finset.sum_coe_sort (Finset.univ.erase j) b)
    have hsum_er : ∑ s ∈ Finset.univ.erase j, b s = Nj + p := fermatB_sum_erase hq e hsum he j
    rw [hbi, hsum_er]
    have hp := (Fact.out : p.Prime).pos
    omega
  let m_star : Fin 5 := (Finset.univ.filter fun m : Fin 5 ↦ Nj < pref m + b (ord_j m).val).min' hne_active
  have hm_star_cond : pref m_star ≤ Nj ∧ Nj < pref m_star + b (ord_j m_star).val := by
    refine ⟨?_, (Finset.mem_filter.mp (Finset.min'_mem _ hne_active)).2⟩
    by_cases h0 : m_star = 0
    · rw [h0, hpref_eq]; simp
    · let prev : Fin 5 := ⟨m_star.val - 1, by omega⟩
      have hprev_lt : prev < m_star := by
        change m_star.val - 1 < m_star.val
        have : 0 < m_star.val := Fin.pos_iff_ne_zero.mpr h0
        omega
      have hnot : ¬ (Nj < pref prev + b (ord_j prev).val) := fun hlt ↦
        not_le_of_gt hprev_lt (Finset.min'_le _ prev (Finset.mem_filter.mpr ⟨Finset.mem_univ prev, hlt⟩))
      have heq_prev : pref prev + b (ord_j prev).val = pref m_star := by
        rw [hpref_add, hpref_eq]
        congr 1; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, prev]
        change t.val ≤ m_star.val - 1 ↔ t.val < m_star.val
        have : 0 < m_star.val := Fin.pos_iff_ne_zero.mpr h0
        omega
      omega
  rw [Finset.sum_eq_single m_star]
  · exact ite_eq_left hm_star_cond
  · intro m _ hne
    rw [ite_eq_right]
    rintro ⟨hle, hgt⟩
    change pref m ≤ Nj at hle
    change Nj < pref m + b (ord_j m).val at hgt
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have := hpref_mono m m_star hlt; omega
    · have := hpref_mono m_star m hgt'; omega
  · intro hnot; exact (hnot (Finset.mem_univ m_star)).elim

private theorem neg_sum_smul_of_term {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R N] {ι : Type*} (s : Finset ι) (L : M → N) (f : ι → M) (g : ι → R) (ω : N)
    (hsumL : L (∑ x ∈ s, f x) = ∑ x ∈ s, L (f x))
    (hfg : ∀ x ∈ s, L (f x) = -(g x) • ω) :
    -(L (∑ x ∈ s, f x)) = (∑ x ∈ s, g x) • ω := by
  rw [hsumL, Finset.sum_congr rfl hfg, ← Finset.sum_smul, ← neg_smul,
    Finset.sum_neg_distrib, neg_neg]

/-- The exact overlap Cartier identity on `V_{i,a} ∩ V_{j,a}` when `i ≠ j` and `ia.val.2 = jb.val.2`. -/
theorem fermatBeta_cartier_same_a {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    {ia jb : FermatChartIndex} (hij : ia.val.1 ≠ jb.val.1) (hab : ia.val.2 = jb.val.2) :
    letI := fermatOverlap_hasEtaleFrobSquare hq ia jb
    etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
      (fermatBetaClosed hq e hsum he ia jb) =
      (-(fermatMultinomial p e : ZMod p)) • fermatGammaTwist p e ia jb := by
  have := fermatOverlap_hasEtaleFrobSquare hq ia jb
  have hja : jb.val.1 ≠ ia.val.2 := by rw [hab]; exact jb.property
  let ord_j : Fin 5 ≃ {r : Fin 6 // r ≠ jb.val.1} :=
    fermatOverlapOrd (⟨hij, ia.property, hja⟩ : ia.val.1 ≠ jb.val.1 ∧ ia.val.1 ≠ ia.val.2 ∧ jb.val.1 ≠ ia.val.2)
  have hred := fermatBeta_cartier_same_a_reduction hq e hsum he hij hab
  dsimp only at hred
  let j := jb.val.1
  let b := fermatB q e
  let Nj := fermatN q e j
  let v := fermatOverlapVar p ia jb
  let fterm : ↥(finsetCompositions (Finset.univ.erase j) Nj) →
      deRhamModule (ZMod p) (fermatOverlapRing p ia jb) 3 := fun c ↦
    let r := (ord_j (fermatPickIndex hq e hsum he j ord_j c.val c.property)).val
    (algebraMap (ZMod p) (fermatOverlapRing p ia jb) (fermatOrderedXiCoeff p q e j c.val r) *
      (@Units.val _ (ringMonoid _) ((fermatOverlapVar_isUnit_j p ia jb).unit⁻¹ ^ (p * (5 - e j)))) *
      (∏ s ∈ Finset.univ.erase j, v s ^ (e s + 6 * c.val s)) * v r) •
      fermatOmega3 p v j r
  let gterm : ↥(finsetCompositions (Finset.univ.erase j) Nj) → ZMod p := fun c ↦
    let m := fermatPickIndex hq e hsum he j ord_j c.val c.property
    let r := (ord_j m).val
    let S_gt : Finset (Fin 6) := (Finset.univ.filter (m < ·)).image (fun t ↦ (ord_j t).val)
    if c.val r < b r ∧ ∀ s ∈ S_gt, c.val s ≤ b s then
      ((e j : ZMod p) - 5) * (-1 : ZMod p) ^ (Nj + p - b r + c.val r) *
        (Nat.multinomial (Finset.univ.erase j) c.val : ZMod p) *
        (Nat.multinomial S_gt (fun s ↦ b s - c.val s) : ZMod p) *
        ((6 : ZMod p) * ((c.val r : ZMod p) - (b r : ZMod p)))⁻¹
    else 0
  have hsum_terms :
      -(etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
        (∑ c ∈ (finsetCompositions (Finset.univ.erase j) Nj).attach, fterm c)) =
      (∑ c ∈ (finsetCompositions (Finset.univ.erase j) Nj).attach, gterm c) •
        fermatGammaTwist p e ia jb :=
    neg_sum_smul_of_term (finsetCompositions (Finset.univ.erase j) Nj).attach
      (fun x ↦ etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3 x)
      fterm gterm (fermatGammaTwist p e ia jb)
      (map_sum (etaleCartierCoordinateMap (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3) fterm _)
      (fun c _ ↦ fermatOverlap_term_cartier hq e hsum he hij hab c)
  have htot := fermat_ordered_stage_total hq e hsum he j ord_j
  exact hred.trans (hsum_terms.trans (congrArg (· • fermatGammaTwist p e ia jb) htot))

/-! ### Section 4E: Global 30-Open Fermat Cartier Identity on All Pairwise Overlaps -/

/-- An injective algebra map preserving an étale Frobenius square is injective on twisted `deRhamModule`. -/
theorem deRhamMap_frobTwist_injective_of_frobSquare {p : ℕ} [Fact p.Prime] {A B : Type}
    [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (n r : ℕ) (φ : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] A)
    [HasEtaleFrobSquare (ZMod p) p φ]
    (f : A →ₐ[ZMod p] B) [HasEtaleFrobSquare (ZMod p) p (f.comp φ)]
    (hf : Function.Injective f) :
    Function.Injective (deRhamMap (FrobTwist.map (p := p) f) r) := by
  intro ω η h
  have hcompA : (fermatFrobTwistEquiv p A).toAlgHom.comp (fermatFrobTwistEquiv p A).symm.toAlgHom =
      AlgHom.id (ZMod p) (FrobTwist (ZMod p) p A) :=
    AlgHom.ext fun x ↦ (fermatFrobTwistEquiv p A).apply_symm_apply x
  have hcompB : (fermatFrobTwistEquiv p B).symm.toAlgHom.comp (fermatFrobTwistEquiv p B).toAlgHom =
      AlgHom.id (ZMod p) B :=
    AlgHom.ext fun x ↦ (fermatFrobTwistEquiv p B).symm_apply_apply x
  have heqA : deRhamMap (fermatFrobTwistEquiv p A).toAlgHom r
      (deRhamMap (fermatFrobTwistEquiv p A).symm.toAlgHom r ω) = ω := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, hcompA, deRhamMap_id, LinearMap.id_apply]
  have heqA' : deRhamMap (fermatFrobTwistEquiv p A).toAlgHom r
      (deRhamMap (fermatFrobTwistEquiv p A).symm.toAlgHom r η) = η := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, hcompA, deRhamMap_id, LinearMap.id_apply]
  have hB_inj : Function.Injective (deRhamMap (fermatFrobTwistEquiv p B).toAlgHom r) := by
    intro x y hxy
    have hx := congrArg (deRhamMap (fermatFrobTwistEquiv p B).symm.toAlgHom r) hxy
    simpa only [← LinearMap.comp_apply, ← deRhamMap_comp, hcompB,
      deRhamMap_id, LinearMap.id_apply] using hx
  have hf_inj := deRhamMap_injective_of_frobSquare n r φ f hf
  have h1 : deRhamMap (fermatFrobTwistEquiv p B).toAlgHom r
      (deRhamMap f r (deRhamMap (fermatFrobTwistEquiv p A).symm.toAlgHom r ω)) =
      deRhamMap (fermatFrobTwistEquiv p B).toAlgHom r
      (deRhamMap f r (deRhamMap (fermatFrobTwistEquiv p A).symm.toAlgHom r η)) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← fermatFrobTwistEquiv_natural p f,
      deRhamMap_comp, LinearMap.comp_apply, heqA,
      ← LinearMap.comp_apply, ← deRhamMap_comp, ← fermatFrobTwistEquiv_natural p f,
      deRhamMap_comp, LinearMap.comp_apply, heqA', h]
  have h2 := hf_inj (hB_inj h1)
  rw [← heqA, ← heqA', h2]

/-- Lifting `Localization.Away d₁ → Localization.Away (d₁ * d₂)` is injective when `d₂` is a non-zero-divisor in `Localization.Away d₁`. -/
theorem fermatAwayLift_mul_injective {p : ℕ} {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (d₁ d₂ : A)
    (hd₂ : algebraMap A (Localization.Away d₁) d₂ ∈ nonZeroDivisors (Localization.Away d₁)) :
    Function.Injective (fermatAwayLift d₁ (Algebra.algHom (ZMod p) A (Localization.Away (d₁ * d₂)))
      (away_isUnit_mul_left (S := Localization.Away (d₁ * d₂)) d₁ d₂)) := by
  let f := fermatAwayLift d₁ (Algebra.algHom (ZMod p) A (Localization.Away (d₁ * d₂)))
    (away_isUnit_mul_left (S := Localization.Away (d₁ * d₂)) d₁ d₂)
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d₁) y
  have hfr : f (algebraMap A (Localization.Away d₁) r) = 0 := by
    have hmul : algebraMap A (Localization.Away d₁) s.val *
        IsLocalization.mk' (Localization.Away d₁) r s = algebraMap A (Localization.Away d₁) r :=
      IsLocalization.mk'_spec' (Localization.Away d₁) r s
    rw [← hmul, map_mul, hy, mul_zero]
  have halg0 : algebraMap A (Localization.Away (d₁ * d₂)) r = 0 :=
    (fermatAwayLift_algebraMap d₁ (Algebra.algHom (ZMod p) A (Localization.Away (d₁ * d₂)))
      (away_isUnit_mul_left (S := Localization.Away (d₁ * d₂)) d₁ d₂) r).symm.trans hfr
  obtain ⟨⟨c, k, hk⟩, hcr⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (d₁ * d₂))
    (Localization.Away (d₁ * d₂)) r).mp halg0
  have hcr' : d₂ ^ k * (d₁ ^ k * r) = 0 := by
    dsimp only at hk hcr
    rw [← hk, mul_pow] at hcr
    linear_combination hcr
  have h1 : (algebraMap A (Localization.Away d₁) d₂) ^ k *
      algebraMap A (Localization.Away d₁) (d₁ ^ k * r) = 0 := by
    rw [← map_pow, ← map_mul, hcr', map_zero]
  have hd2k : (algebraMap A (Localization.Away d₁) d₂) ^ k ∈ nonZeroDivisors (Localization.Away d₁) :=
    pow_mem hd₂ k
  have h2 : algebraMap A (Localization.Away d₁) (d₁ ^ k * r) = 0 :=
    (mem_nonZeroDivisors_iff_left.mp hd2k) _ h1
  have hu1 : IsUnit (algebraMap A (Localization.Away d₁) (d₁ ^ k)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d₁) d₁).pow k
  have h3 : algebraMap A (Localization.Away d₁) r = 0 := by
    rw [map_mul] at h2
    exact hu1.mul_right_eq_zero.mp h2
  have h4 : IsLocalization.mk' (Localization.Away d₁) r s =
      algebraMap A (Localization.Away d₁) r * IsLocalization.mk' (Localization.Away d₁) 1 s := by
    rw [← IsLocalization.mk'_one (M := Submonoid.powers d₁) (Localization.Away d₁) r,
      ← IsLocalization.mk'_mul, mul_one, one_mul]
  change IsLocalization.mk' (Localization.Away d₁) r s = 0
  rw [h4, h3, zero_mul]

/-- `Localization.Away d₁ → Localization.Away (d₁ * d₂)` induces an injection on twisted `deRhamModule`. -/
theorem deRhamMap_frobTwist_away_mul_injective {p : ℕ} [Fact p.Prime] {A : Type}
    [CommRing A] [Algebra (ZMod p) A] (n r : ℕ)
    (φ : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] A)
    [HasEtaleFrobSquare (ZMod p) p φ] (d₁ d₂ : A)
    (hd₂ : algebraMap A (Localization.Away d₁) d₂ ∈ nonZeroDivisors (Localization.Away d₁)) :
    Function.Injective (deRhamMap (FrobTwist.map (p := p)
      (fermatAwayLift d₁ (Algebra.algHom (ZMod p) A (Localization.Away (d₁ * d₂)))
        (away_isUnit_mul_left (S := Localization.Away (d₁ * d₂)) d₁ d₂))) r) := by
  let f := fermatAwayLift d₁ (Algebra.algHom (ZMod p) A (Localization.Away (d₁ * d₂)))
    (away_isUnit_mul_left (S := Localization.Away (d₁ * d₂)) d₁ d₂)
  have hsq1 := hasEtaleFrobSquare_away (ZMod p) p φ d₁
  have hsq2 := hasEtaleFrobSquare_away (ZMod p) p φ (d₁ * d₂)
  have hcomp : f.comp ((Algebra.algHom (ZMod p) A (Localization.Away d₁)).comp φ) =
      (Algebra.algHom (ZMod p) A (Localization.Away (d₁ * d₂))).comp φ := by
    rw [← AlgHom.comp_assoc]
    exact congrArg (·.comp φ) (fermatAwayLift_comp_algHom d₁
      (Algebra.algHom (ZMod p) A (Localization.Away (d₁ * d₂)))
      (away_isUnit_mul_left (S := Localization.Away (d₁ * d₂)) d₁ d₂))
  let _ : HasEtaleFrobSquare (ZMod p) p
      ((Algebra.algHom (ZMod p) A (Localization.Away d₁)).comp φ) := hsq1
  let _ : HasEtaleFrobSquare (ZMod p) p
      (f.comp ((Algebra.algHom (ZMod p) A (Localization.Away d₁)).comp φ)) := hcomp.symm ▸ hsq2
  exact deRhamMap_frobTwist_injective_of_frobSquare n r
    ((Algebra.algHom (ZMod p) A (Localization.Away d₁)).comp φ) f
    (fermatAwayLift_mul_injective d₁ d₂ hd₂)

/-- Matching twisted forms along two maps into a common target ring `C`. -/
theorem deRhamMap_frobTwist_eq_of_deRhamMap_eq {p : ℕ} [Fact p.Prime] {A B C : Type}
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] [Algebra (ZMod p) C]
    (r : ℕ) (f : A →ₐ[ZMod p] C) (g : B →ₐ[ZMod p] C)
    (ω : deRhamModule (ZMod p) A r) (η : deRhamModule (ZMod p) B r)
    (h : deRhamMap f r ω = deRhamMap g r η) :
    deRhamMap (FrobTwist.map (p := p) f) r (deRhamMap (fermatFrobTwistEquiv p A).toAlgHom r ω) =
      deRhamMap (FrobTwist.map (p := p) g) r (deRhamMap (fermatFrobTwistEquiv p B).toAlgHom r η) := by
  have hL : deRhamMap (FrobTwist.map (p := p) f) r
      (deRhamMap (fermatFrobTwistEquiv p A).toAlgHom r ω) =
      deRhamMap (fermatFrobTwistEquiv p C).toAlgHom r (deRhamMap f r ω) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, fermatFrobTwistEquiv_natural p f,
      deRhamMap_comp, LinearMap.comp_apply]
  have hR : deRhamMap (FrobTwist.map (p := p) g) r
      (deRhamMap (fermatFrobTwistEquiv p B).toAlgHom r η) =
      deRhamMap (fermatFrobTwistEquiv p C).toAlgHom r (deRhamMap g r η) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, fermatFrobTwistEquiv_natural p g,
      deRhamMap_comp, LinearMap.comp_apply]
  exact hL.trans ((congrArg (deRhamMap (fermatFrobTwistEquiv p C).toAlgHom r) h).trans hR.symm)

private theorem eq_of_mul_eq_one {R : Type} [CommMonoid R] {a b c : R}
    (hab : a * b = 1) (hbc : b * c = 1) : c = a := by
  calc c = 1 * c := (one_mul c).symm
    _ = (a * b) * c := by rw [hab]
    _ = a * (b * c) := mul_assoc a b c
    _ = a * 1 := by rw [hbc]
    _ = a := mul_one a

private theorem mul_inv_cancel_pair {R : Type} [CommMonoid R] {a b ia ib : R}
    (ha : a * ia = 1) (hb : ib * b = 1) : (a * ib) * (b * ia) = 1 := by
  calc (a * ib) * (b * ia) = (a * ia) * (ib * b) := by
        rw [mul_assoc, ← mul_assoc ib b ia, mul_comm (ib * b) ia, ← mul_assoc]
    _ = 1 * 1 := by rw [ha, hb]
    _ = 1 := mul_one 1

private theorem mul_inv_cancel_right {R : Type} [CommMonoid R] {x a ia ib : R}
    (ha : ia * a = 1) : x * ia * (a * ib) = x * ib := by
  calc x * ia * (a * ib) = x * ((ia * a) * ib) := by rw [mul_assoc, mul_assoc]
    _ = x * (1 * ib) := by rw [ha]
    _ = x * ib := by rw [one_mul]

private theorem deRhamMap_comp_eq {p : ℕ} {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] [Algebra (ZMod p) C]
    (r : ℕ) (f : B →ₐ[ZMod p] C) (g : A →ₐ[ZMod p] B) (h : A →ₐ[ZMod p] C)
    (hfg : f.comp g = h) (ω : deRhamModule (ZMod p) A r) :
    deRhamMap f r (deRhamMap g r ω) = deRhamMap h r ω := by
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, hfg]

private theorem linearMap_sub_sub_eq {R M N : Type} [Semiring R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (L : M →ₗ[R] N) {a b c : M} {b' c' : N}
    (hb : L b = b') (hc : L c = c') :
    L (a - (b - c)) = L a - (b' - c') := by
  rw [map_sub, map_sub, hb, hc]

private theorem fermat_four_overlap_beta_rel' {M : Type} [AddCommGroup M]
    {b1 b2 b3 b4 g1 g2 g3 g4 x_ia x_jb x_ic x_jc : M}
    (hb1 : b1 = g1 - (x_jb - x_ia)) (hb2 : b2 = g2 - (x_jc - x_ic))
    (hb3 : b3 = g3 - (x_ic - x_ia)) (hb4 : b4 = g4 - (x_jc - x_jb))
    (hg12 : g1 = g2) (hg3 : g3 = 0) (hg4 : g4 = 0) :
    b1 - b2 = b3 - b4 := by
  rw [hb1, hb2, hb3, hb4, hg12, hg3, hg4]; abel

private theorem linearMap_eq_of_sub_eq_sub_zero {R M N : Type} [Semiring R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (L : M →ₗ[R] N) (a b c d : M)
    (heq : a - b = c - d) (hc : L c = 0) (hd : L d = 0) :
    L a = L b := by
  have h1 : L a - L b = L c - L d := by rw [← map_sub, ← map_sub, heq]
  rw [hc, hd, sub_self] at h1
  exact sub_eq_zero.mp h1

private theorem deRhamMap_zmod_smul {p : ℕ} {A B : Type} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (f : A →ₐ[ZMod p] B) (r : ℕ)
    (c : ZMod p) (ω : deRhamModule (ZMod p) A r) :
    deRhamMap f r (c • ω) = c • deRhamMap f r ω :=
  (deRhamMap f r).map_smul c ω

private theorem deRhamMap_eq_zero_of_eq_zero {p : ℕ} {A B : Type} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (f : A →ₐ[ZMod p] B) (r : ℕ)
    {ω : deRhamModule (ZMod p) A r} (h : ω = 0) :
    deRhamMap f r ω = 0 := by
  rw [h, map_zero]

private theorem zmod_smul_congr {p : ℕ} {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    (c : ZMod p) {x y : M} (h : x = y) : c • x = c • y :=
  congrArg (c • ·) h

private def fermatPullCycle {p : ℕ} [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (f : A →ₐ[ZMod p] B) (r : ℕ)
    (ω : (deRhamFrobComplex (ZMod p) p A).cycles (Int.ofNat r)) :
    (deRhamFrobComplex (ZMod p) p B).cycles (Int.ofNat r) :=
  ⟨deRhamMap f r ω.val,
    (deRhamMap_diff f r ω.val).symm.trans
      ((congrArg (deRhamMap f (r + 1)) ω.property).trans (map_zero _))⟩

private theorem etaleCartier_natural_pullCycle {p : ℕ} [Fact p.Prime] {A B : Type}
    [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (n : ℕ) (φ : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] A)
    (hφ : HasEtaleFrobSquare (ZMod p) p φ)
    (k : ℕ) (ψ : MvPolynomial (Fin k) (ZMod p) →ₐ[ZMod p] B)
    (hψ : HasEtaleFrobSquare (ZMod p) p ψ)
    (f : A →ₐ[ZMod p] B) (r : ℕ)
    (ω : (deRhamFrobComplex (ZMod p) p A).cycles (Int.ofNat r)) :
    letI := hψ
    letI := hφ
    etaleCartier (ZMod p) p k ψ r (fermatPullCycle f r ω) =
      deRhamMap (FrobTwist.map (p := p) f) r (etaleCartier (ZMod p) p n φ r ω) :=
  letI := hψ
  letI := hφ
  etaleCartier_natural (ZMod p) p n φ k ψ f r ω

private theorem fermatPullCycle_sub_eq_sub {p : ℕ} [Fact p.Prime] {A₁ A₂ A₃ A₄ B : Type}
    [CommRing A₁] [CommRing A₂] [CommRing A₃] [CommRing A₄] [CommRing B]
    [Algebra (ZMod p) A₁] [Algebra (ZMod p) A₂] [Algebra (ZMod p) A₃] [Algebra (ZMod p) A₄]
    [Algebra (ZMod p) B]
    (r : ℕ)
    (f₁ : A₁ →ₐ[ZMod p] B) (f₂ : A₂ →ₐ[ZMod p] B) (f₃ : A₃ →ₐ[ZMod p] B) (f₄ : A₄ →ₐ[ZMod p] B)
    (ω₁ : (deRhamFrobComplex (ZMod p) p A₁).cycles (Int.ofNat r))
    (ω₂ : (deRhamFrobComplex (ZMod p) p A₂).cycles (Int.ofNat r))
    (ω₃ : (deRhamFrobComplex (ZMod p) p A₃).cycles (Int.ofNat r))
    (ω₄ : (deRhamFrobComplex (ZMod p) p A₄).cycles (Int.ofNat r))
    (h : deRhamMap f₁ r ω₁.val - deRhamMap f₂ r ω₂.val =
      deRhamMap f₃ r ω₃.val - deRhamMap f₄ r ω₄.val) :
    fermatPullCycle f₁ r ω₁ - fermatPullCycle f₂ r ω₂ =
      fermatPullCycle f₃ r ω₃ - fermatPullCycle f₄ r ω₄ :=
  Subtype.ext h

private theorem etaleCartier_eq_of_sub_eq_sub_zero {p : ℕ} [Fact p.Prime] {B : Type}
    [CommRing B] [Algebra (ZMod p) B]
    (k : ℕ) (ψ : MvPolynomial (Fin k) (ZMod p) →ₐ[ZMod p] B)
    (hψ : HasEtaleFrobSquare (ZMod p) p ψ) (r : ℕ)
    (a b c d : (deRhamFrobComplex (ZMod p) p B).cycles (Int.ofNat r))
    (heq : a - b = c - d)
    (hc : letI := hψ; etaleCartier (ZMod p) p k ψ r c = 0)
    (hd : letI := hψ; etaleCartier (ZMod p) p k ψ r d = 0) :
    letI := hψ
    etaleCartier (ZMod p) p k ψ r a = etaleCartier (ZMod p) p k ψ r b :=
  letI := hψ
  linearMap_eq_of_sub_eq_sub_zero (etaleCartier (ZMod p) p k ψ r) a b c d heq hc hd

private theorem fermatOverlap_resRight_comp {p : ℕ}
    {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (ia jb : FermatChartIndex) (f : fermatOverlapRing p ia jb →ₐ[ZMod p] A)
    (g : fermatChartRing p jb →ₐ[ZMod p] A)
    (h : ∀ r : Fin 6, g (fermatChartVariable p jb r) *
      f (fermatOverlapVar p ia jb jb.val.2) = f (fermatOverlapVar p ia jb r)) :
    f.comp (fermatOverlapResRight p ia jb) = g := by
  apply fermatChartHom_ext
  intro r
  change f (fermatOverlapResRight p ia jb (fermatChartVariable p jb r)) = _
  rw [fermatOverlapResRight_variable, map_mul, ← h r, mul_assoc, ← map_mul,
    isRingUnit_mul_inv (fermatOverlapVar_isUnit_b p ia jb), map_one, mul_one]

/-- **Global 30-Open Fermat Cartier Identity `(*)`**: for every prime `p = 6 * q + 1`,
every sextic exponent `e` with `∑ e_k = 6` and `∀ k, e_k ≤ 4`, and EVERY pairwise overlap
`(ia, jb)` of the 30 standard Fermat charts, the étale Cartier operator acts on the closed
3-form lift `fermatBetaClosed` by the exact nonzero scalar `-(fermatMultinomial p e : ZMod p)`. -/
theorem fermat_global_cartier_exact {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4)
    (ia jb : FermatChartIndex) :
    letI := fermatOverlap_hasEtaleFrobSquare hq ia jb
    etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
      (fermatBetaClosed hq e hsum he ia jb) =
      (-(fermatMultinomial p e : ZMod p)) • fermatGammaTwist p e ia jb := by
  have hsq_ov := fermatOverlap_hasEtaleFrobSquare hq ia jb
  by_cases hij : ia.val.1 = jb.val.1
  · have hgam0 : fermatGammaTwist p e ia jb = 0 :=
      (congrArg (deRhamMap (fermatFrobTwistEquiv p (fermatOverlapRing p ia jb)).toAlgHom 3)
        (fermatGamma_same_i p e hij)).trans (map_zero _)
    exact (fermatBeta_cartier_same_i hq e hsum he hij).trans
      ((smul_zero (-(fermatMultinomial p e : ZMod p))).symm.trans (congrArg _ hgam0.symm))
  · by_cases hab : ia.val.2 = jb.val.2
    · exact fermatBeta_cartier_same_a hq e hsum he hij hab
    · -- Reduce general `(ia, jb)` (`i ≠ j`, `a ≠ b`) to `(ic, jc)` with a common projective coordinate `c ∉ {i, j}`
      let i := ia.val.1
      let j := jb.val.1
      have hne_c : ((Finset.univ.erase i).erase j).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        decide
      obtain ⟨c, hc⟩ := hne_c
      have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
      have hci : c ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      let ic : FermatChartIndex := ⟨(i, c), hci.symm⟩
      let jc : FermatChartIndex := ⟨(j, c), hcj.symm⟩
      let W := fermatTripleRing p ia jb ic
      let loc : fermatOverlapRing p ia jb →ₐ[ZMod p] W := fermatTripleRes01 p ia jb ic
      have hsq_ia := fermatChart_hasEtaleFrobSquare hq ia
      have hloc_coords : loc.comp (fermatOverlapCoordinates p ia jb) =
          (fermatTripleRes0 p ia jb ic).comp (fermatChartCoordinates p ia) := by
        change (fermatTripleRes01 p ia jb ic).comp
          ((fermatOverlapResLeft p ia jb).comp (fermatChartCoordinates p ia)) = _
        rw [← AlgHom.comp_assoc, fermatTripleRes01_resLeft]
      have hsq_W0 : HasEtaleFrobSquare (ZMod p) p
          ((fermatTripleRes0 p ia jb ic).comp (fermatChartCoordinates p ia)) :=
        hasEtaleFrobSquare_away (ZMod p) p (fermatChartCoordinates p ia) _
      have hsq_W : HasEtaleFrobSquare (ZMod p) p (loc.comp (fermatOverlapCoordinates p ia jb)) :=
        hloc_coords.symm ▸ hsq_W0
      have hd2_nzd : algebraMap (fermatChartRing p ia) (fermatOverlapRing p ia jb)
          (fermatChartVariable p ia ic.val.1 * fermatChartVariable p ia ic.val.2) ∈
          nonZeroDivisors (fermatOverlapRing p ia jb) := by
        rw [map_mul]
        exact mul_mem (fermatOverlapVar_isUnit_i p ia jb).mem_nonZeroDivisors
          (fermatOverlapVar_mem_nonZeroDivisors ia jb hci)
      have hFrob_inj : Function.Injective (deRhamMap (FrobTwist.map (p := p) loc) 3) :=
        @deRhamMap_frobTwist_away_mul_injective p _ (fermatChartRing p ia) _ _ 4 3
          (fermatChartCoordinates p ia) hsq_ia _ _ hd2_nzd
      let w : Fin 6 → W := fermatTripleVar p ia jb ic
      have hloc_var (s : Fin 6) : loc (fermatOverlapVar p ia jb s) = w s :=
        AlgHom.congr_fun (fermatTripleRes01_resLeft p ia jb ic) (fermatChartVariable p ia s)
      have hw_sum : ∑ s : Fin 6, w s ^ 6 = 0 := by
        simpa only [w, fermatTripleVar, map_sum, map_pow, map_zero] using
          congrArg (fermatTripleRes0 p ia jb ic) (fermatChart_sum_sixth_powers p ia)
      have hu_i : IsRingUnit (w i) := by
        rw [← hloc_var i]; exact isRingUnit_map loc.toRingHom (fermatOverlapVar_isUnit_i p ia jb)
      have hu_j : IsRingUnit (w j) := by
        rw [← hloc_var j]; exact isRingUnit_map loc.toRingHom (fermatOverlapVar_isUnit_j p ia jb)
      have hu_b : IsRingUnit (w jb.val.2) := by
        rw [← hloc_var jb.val.2]; exact isRingUnit_map loc.toRingHom (fermatOverlapVar_isUnit_b p ia jb)
      have hu_c : IsRingUnit (w c) := by
        have hkc : IsRingUnit (w i * w c) := by
          simpa only [w, fermatTripleVar, map_mul] using fermatTripleVar_isUnit_kc p ia jb ic
        exact isRingUnit_of_mul_right hkc
      let g_ia : fermatChartRing p ia →ₐ[ZMod p] W := fermatTripleRes0 p ia jb ic
      let g_jb : fermatChartRing p jb →ₐ[ZMod p] W := loc.comp (fermatOverlapResRight p ia jb)
      let g_ic : fermatChartRing p ic →ₐ[ZMod p] W := fermatChartRescaledHom ic w hw_sum hu_i hu_c
      let g_jc : fermatChartRing p jc →ₐ[ZMod p] W := fermatChartRescaledHom jc w hw_sum hu_j hu_c
      have hg_ia_var (r : Fin 6) : g_ia (fermatChartVariable p ia r) = w r := rfl
      have hg_jb_var (r : Fin 6) : g_jb (fermatChartVariable p jb r) =
          w r * (@Units.val W (ringMonoid W) hu_b.unit⁻¹) := by
        change loc (fermatOverlapResRight p ia jb (fermatChartVariable p jb r)) = _
        rw [fermatOverlapResRight_variable, map_mul, hloc_var]
        congr 1
        have hm1 : w jb.val.2 * loc (@Units.val _ (ringMonoid _) (fermatOverlapVar_isUnit_b p ia jb).unit⁻¹) = 1 := by
          rw [← hloc_var jb.val.2, ← map_mul, isRingUnit_mul_inv (fermatOverlapVar_isUnit_b p ia jb), map_one]
        exact eq_of_mul_eq_one (isRingUnit_inv_mul hu_b) hm1
      have hg_ic_var (r : Fin 6) : g_ic (fermatChartVariable p ic r) =
          w r * (@Units.val W (ringMonoid W) hu_c.unit⁻¹) :=
        fermatChartRescaledHom_variable ic w hw_sum hu_i hu_c r
      have hg_jc_var (r : Fin 6) : g_jc (fermatChartVariable p jc r) =
          w r * (@Units.val W (ringMonoid W) hu_c.unit⁻¹) :=
        fermatChartRescaledHom_variable jc w hw_sum hu_j hu_c r
      let f_ic_jc : fermatOverlapRing p ic jc →ₐ[ZMod p] W :=
        fermatAwayLift (fermatChartVariable p ic jc.val.1 * fermatChartVariable p ic jc.val.2) g_ic
          (by
            rw [map_mul, hg_ic_var, hg_ic_var]
            exact isRingUnit_mul (isRingUnit_mul hu_j (isRingUnit_inv_val hu_c))
              (isRingUnit_mul hu_c (isRingUnit_inv_val hu_c)))
      let f_ia_ic : fermatOverlapRing p ia ic →ₐ[ZMod p] W :=
        fermatAwayLift (fermatChartVariable p ia ic.val.1 * fermatChartVariable p ia ic.val.2) g_ia
          (by rw [map_mul, hg_ia_var, hg_ia_var]; exact isRingUnit_mul hu_i hu_c)
      let f_jb_jc : fermatOverlapRing p jb jc →ₐ[ZMod p] W :=
        fermatAwayLift (fermatChartVariable p jb jc.val.1 * fermatChartVariable p jb jc.val.2) g_jb
          (by
            rw [map_mul, hg_jb_var, hg_jb_var]
            exact isRingUnit_mul (isRingUnit_mul hu_j (isRingUnit_inv_val hu_b))
              (isRingUnit_mul hu_c (isRingUnit_inv_val hu_b)))
      have h_ic_jc_L : f_ic_jc.comp (fermatOverlapResLeft p ic jc) = g_ic :=
        fermatAwayLift_comp_algHom _ _ _
      have h_ia_ic_L : f_ia_ic.comp (fermatOverlapResLeft p ia ic) = g_ia :=
        fermatAwayLift_comp_algHom _ _ _
      have h_jb_jc_L : f_jb_jc.comp (fermatOverlapResLeft p jb jc) = g_jb :=
        fermatAwayLift_comp_algHom _ _ _
      have h_ic_jc_R : f_ic_jc.comp (fermatOverlapResRight p ic jc) = g_jc := by
        apply fermatOverlap_resRight_comp
        intro r
        have hvar (s : Fin 6) : f_ic_jc (fermatOverlapVar p ic jc s) =
            w s * (@Units.val W (ringMonoid W) hu_c.unit⁻¹) :=
          (AlgHom.congr_fun h_ic_jc_L (fermatChartVariable p ic s)).trans (hg_ic_var s)
        rw [hg_jc_var, hvar, hvar]
        change (w r * (@Units.val W (ringMonoid W) hu_c.unit⁻¹)) *
          (w c * (@Units.val W (ringMonoid W) hu_c.unit⁻¹)) =
          w r * (@Units.val W (ringMonoid W) hu_c.unit⁻¹)
        rw [isRingUnit_mul_inv hu_c, mul_one]
      have h_ia_ic_R : f_ia_ic.comp (fermatOverlapResRight p ia ic) = g_ic := by
        apply fermatOverlap_resRight_comp
        intro r
        have hvar (s : Fin 6) : f_ia_ic (fermatOverlapVar p ia ic s) = w s :=
          (AlgHom.congr_fun h_ia_ic_L (fermatChartVariable p ia s)).trans (hg_ia_var s)
        rw [hg_ic_var, hvar, hvar]
        change (w r * (@Units.val W (ringMonoid W) hu_c.unit⁻¹)) * w c = w r
        calc
          _ = w r * (w c * (@Units.val W (ringMonoid W) hu_c.unit⁻¹)) := by ring
          _ = w r := by rw [isRingUnit_mul_inv hu_c, mul_one]
      have h_jb_jc_R : f_jb_jc.comp (fermatOverlapResRight p jb jc) = g_jc := by
        apply fermatOverlap_resRight_comp
        intro r
        have hvar (s : Fin 6) : f_jb_jc (fermatOverlapVar p jb jc s) =
            w s * (@Units.val W (ringMonoid W) hu_b.unit⁻¹) :=
          (AlgHom.congr_fun h_jb_jc_L (fermatChartVariable p jb s)).trans (hg_jb_var s)
        rw [hg_jc_var, hvar, hvar]
        change (w r * (@Units.val W (ringMonoid W) hu_c.unit⁻¹)) *
          (w c * (@Units.val W (ringMonoid W) hu_b.unit⁻¹)) =
          w r * (@Units.val W (ringMonoid W) hu_b.unit⁻¹)
        calc
          _ = (w r * (@Units.val W (ringMonoid W) hu_b.unit⁻¹)) *
            (w c * (@Units.val W (ringMonoid W) hu_c.unit⁻¹)) := by ring
          _ = _ := by rw [isRingUnit_mul_inv hu_c, mul_one]
      -- Step A: `deRhamMap loc 3 (fermatGamma ia jb) = deRhamMap f_ic_jc 3 (fermatGamma ic jc)`
      have hgam_eq : deRhamMap loc 3 (fermatGamma p e ia jb) =
          deRhamMap f_ic_jc 3 (fermatGamma p e ic jc) := by
        have hL : deRhamMap loc 3 (fermatGamma p e ia jb) =
            fermatGammaExpr p e w i j hu_i hu_j :=
          fermatGammaExpr_map e loc (fermatOverlapVar p ia jb) w hloc_var i j
            (fermatOverlapVar_isUnit_i p ia jb) (fermatOverlapVar_isUnit_j p ia jb) hu_i hu_j
        have hR : deRhamMap f_ic_jc 3 (fermatGamma p e ic jc) =
            fermatGammaExpr p e w i j hu_i hu_j :=
          fermatGammaExpr_map_rescaled e hsum f_ic_jc (fermatOverlapVar p ic jc) w
            (@Units.val W (ringMonoid W) hu_c.unit⁻¹) (isRingUnit_inv_val hu_c)
            (fun r ↦ (AlgHom.congr_fun h_ic_jc_L (fermatChartVariable p ic r)).trans (hg_ic_var r))
            i j (fermatOverlapVar_isUnit_i p ic jc) (fermatOverlapVar_isUnit_j p ic jc) hu_i hu_j
        exact hL.trans hR.symm
      -- Step B: 4-overlap `fermatBeta` relation in `W`
      have hpull_beta : ∀ (a1 a2 : FermatChartIndex) (f : fermatOverlapRing p a1 a2 →ₐ[ZMod p] W)
          (gL : fermatChartRing p a1 →ₐ[ZMod p] W) (gR : fermatChartRing p a2 →ₐ[ZMod p] W),
          f.comp (fermatOverlapResLeft p a1 a2) = gL →
          f.comp (fermatOverlapResRight p a1 a2) = gR →
          deRhamMap f 3 (fermatBeta hq e a1 a2) =
            deRhamMap f 3 (fermatGamma p e a1 a2) -
              (deRhamMap gR 3 (fermatXi hq e a2) - deRhamMap gL 3 (fermatXi hq e a1)) :=
        fun a1 a2 f gL gR hL hR ↦
          linearMap_sub_sub_eq (deRhamMap f 3)
            (deRhamMap_comp_eq 3 f (fermatOverlapResRight p a1 a2) gR hR (fermatXi hq e a2))
            (deRhamMap_comp_eq 3 f (fermatOverlapResLeft p a1 a2) gL hL (fermatXi hq e a1))
      have hW_beta :
          deRhamMap loc 3 (fermatBeta hq e ia jb) - deRhamMap f_ic_jc 3 (fermatBeta hq e ic jc) =
          deRhamMap f_ia_ic 3 (fermatBeta hq e ia ic) - deRhamMap f_jb_jc 3 (fermatBeta hq e jb jc) := by
        have h1 := hpull_beta ia jb loc g_ia g_jb (fermatTripleRes01_resLeft p ia jb ic) rfl
        have h2 := hpull_beta ic jc f_ic_jc g_ic g_jc h_ic_jc_L h_ic_jc_R
        have h3 := hpull_beta ia ic f_ia_ic g_ia g_ic h_ia_ic_L h_ia_ic_R
        have h4 := hpull_beta jb jc f_jb_jc g_jb g_jc h_jb_jc_L h_jb_jc_R
        have hg3 : deRhamMap f_ia_ic 3 (fermatGamma p e ia ic) = 0 :=
          (congrArg (deRhamMap f_ia_ic 3) (fermatGamma_same_i p e rfl)).trans (map_zero _)
        have hg4 : deRhamMap f_jb_jc 3 (fermatGamma p e jb jc) = 0 :=
          (congrArg (deRhamMap f_jb_jc 3) (fermatGamma_same_i p e rfl)).trans (map_zero _)
        exact fermat_four_overlap_beta_rel' h1 h2 h3 h4 hgam_eq hg3 hg4
      -- Step C: Apply `etaleCartier` on `W` + naturality on all 4 maps!
      have hsq_ic_jc := fermatOverlap_hasEtaleFrobSquare hq ic jc
      have hsq_ia_ic := fermatOverlap_hasEtaleFrobSquare hq ia ic
      have hsq_jb_jc := fermatOverlap_hasEtaleFrobSquare hq jb jc
      have hnat1 := etaleCartier_natural_pullCycle 4 (fermatOverlapCoordinates p ia jb) hsq_ov
        4 (loc.comp (fermatOverlapCoordinates p ia jb)) hsq_W loc 3 (fermatBetaClosed hq e hsum he ia jb)
      have hnat2 := etaleCartier_natural_pullCycle 4 (fermatOverlapCoordinates p ic jc) hsq_ic_jc
        4 (loc.comp (fermatOverlapCoordinates p ia jb)) hsq_W f_ic_jc 3 (fermatBetaClosed hq e hsum he ic jc)
      have hnat3 := etaleCartier_natural_pullCycle 4 (fermatOverlapCoordinates p ia ic) hsq_ia_ic
        4 (loc.comp (fermatOverlapCoordinates p ia jb)) hsq_W f_ia_ic 3 (fermatBetaClosed hq e hsum he ia ic)
      have hnat4 := etaleCartier_natural_pullCycle 4 (fermatOverlapCoordinates p jb jc) hsq_jb_jc
        4 (loc.comp (fermatOverlapCoordinates p ia jb)) hsq_W f_jb_jc 3 (fermatBetaClosed hq e hsum he jb jc)
      have hcyc_eq := fermatPullCycle_sub_eq_sub 3 loc f_ic_jc f_ia_ic f_jb_jc
        (fermatBetaClosed hq e hsum he ia jb) (fermatBetaClosed hq e hsum he ic jc)
        (fermatBetaClosed hq e hsum he ia ic) (fermatBetaClosed hq e hsum he jb jc) hW_beta
      have hC3 := hnat3.trans
        (deRhamMap_eq_zero_of_eq_zero (FrobTwist.map (p := p) f_ia_ic) 3
          (fermatBeta_cartier_same_i hq e hsum he rfl))
      have hC4 := hnat4.trans
        (deRhamMap_eq_zero_of_eq_zero (FrobTwist.map (p := p) f_jb_jc) 3
          (fermatBeta_cartier_same_i hq e hsum he rfl))
      have hC12 := etaleCartier_eq_of_sub_eq_sub_zero 4
        (loc.comp (fermatOverlapCoordinates p ia jb)) hsq_W 3 _ _ _ _ hcyc_eq hC3 hC4
      have hgam_tw_eq : deRhamMap (FrobTwist.map (p := p) loc) 3 (fermatGammaTwist p e ia jb) =
          deRhamMap (FrobTwist.map (p := p) f_ic_jc) 3 (fermatGammaTwist p e ic jc) :=
        deRhamMap_frobTwist_eq_of_deRhamMap_eq 3 loc f_ic_jc
          (fermatGamma p e ia jb) (fermatGamma p e ic jc) hgam_eq
      have hfinal :
          deRhamMap (FrobTwist.map (p := p) loc) 3
            (letI := hsq_ov
             etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
               (fermatBetaClosed hq e hsum he ia jb)) =
          deRhamMap (FrobTwist.map (p := p) loc) 3
            ((-(fermatMultinomial p e : ZMod p)) • fermatGammaTwist p e ia jb) := by
        have h1 := hnat1.symm.trans (hC12.trans hnat2)
        have h2 := congrArg (deRhamMap (FrobTwist.map (p := p) f_ic_jc) 3)
          (fermatBeta_cartier_same_a hq e hsum he hij rfl)
        have h3 := deRhamMap_zmod_smul (FrobTwist.map (p := p) f_ic_jc) 3
          (-(fermatMultinomial p e : ZMod p)) (fermatGammaTwist p e ic jc)
        have h4 := deRhamMap_zmod_smul (FrobTwist.map (p := p) loc) 3
          (-(fermatMultinomial p e : ZMod p)) (fermatGammaTwist p e ia jb)
        have h5 := zmod_smul_congr (-(fermatMultinomial p e : ZMod p)) hgam_tw_eq.symm
        exact h1.trans (h2.trans (h3.trans (h5.trans h4.symm)))
      exact hFrob_inj hfinal

/-- **Global 30-Open Fermat Cartier Certificate**: packages the explicit nonzero, `H`-orbit
invariant eigenvalue `λ_e = -(fermatMultinomial p e : ZMod p)` and explicit 0-cochain `h_e = 0`
on all 30 charts satisfying the exact Čech-de Rham Cartier identity on every pairwise overlap. -/
theorem fermat_global_cartier_certificate {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (e : Fin 6 → ℕ) (hsum : ∑ r, e r = 6) (he : ∀ r, e r ≤ 4) :
    ∃ (lam : ZMod p)
      (h : ∀ ia : FermatChartIndex,
        deRhamModule (ZMod p) (FrobTwist (ZMod p) p (fermatChartRing p ia)) 3),
      lam = -(fermatMultinomial p e : ZMod p) ∧
      lam ≠ 0 ∧
      (∀ f ∈ orbitFinset e, -(fermatMultinomial p f : ZMod p) = lam) ∧
      ∀ ia jb : FermatChartIndex,
        letI := fermatOverlap_hasEtaleFrobSquare hq ia jb
        etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
          (fermatBetaClosed hq e hsum he ia jb) =
          lam • fermatGammaTwist p e ia jb +
            (deRhamMap (FrobTwist.map (p := p) (fermatOverlapResRight p ia jb)) 3 (h jb) -
              deRhamMap (FrobTwist.map (p := p) (fermatOverlapResLeft p ia jb)) 3 (h ia)) := by
  refine ⟨-(fermatMultinomial p e : ZMod p), fun _ ↦ 0, rfl,
    neg_ne_zero.mpr (fermatMultinomial_ne_zero hq e hsum he),
    fun f hf ↦ by rw [fermatMultinomial_orbit_invariant p e f hf],
    fun ia jb ↦ ?_⟩
  have h0 : deRhamMap (FrobTwist.map (p := p) (fermatOverlapResRight p ia jb)) 3 (0 : _) -
      deRhamMap (FrobTwist.map (p := p) (fermatOverlapResLeft p ia jb)) 3 (0 : _) = 0 :=
    (congrArg₂ (· - ·) (map_zero _) (map_zero _)).trans (sub_self _)
  exact (fermat_global_cartier_exact hq e hsum he ia jb).trans
    ((add_zero _).symm.trans (congrArg (_ + ·) h0.symm))

/-! ## Section 5: Orbit Cartier Eigenvalue and Diagonal Invertibility Exports -/

theorem orbitFinset_sum {e f : Fin 6 → ℕ} (hsum : ∑ r, e r = 6) (hf : f ∈ orbitFinset e) :
    ∑ r, f r = 6 := by
  have hsw0 : ∀ g : Fin 6 → ℕ, ∑ r, sw0 g r = ∑ r, g r := fun g ↦ by
    have h : sw0 g = fun i ↦ g (Equiv.swap (0 : Fin 6) 3 i) := by
      funext i; fin_cases i <;> simp [sw0, Equiv.swap_apply_def]
    rw [h, Equiv.sum_comp (Equiv.swap (0 : Fin 6) 3) g]
  have hsw1 : ∀ g : Fin 6 → ℕ, ∑ r, sw1 g r = ∑ r, g r := fun g ↦ by
    have h : sw1 g = fun i ↦ g (Equiv.swap (1 : Fin 6) 4 i) := by
      funext i; fin_cases i <;> simp [sw1, Equiv.swap_apply_def]
    rw [h, Equiv.sum_comp (Equiv.swap (1 : Fin 6) 4) g]
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact hsum
  · rw [hsw0, hsum]
  · rw [hsw1, hsum]
  · rw [hsw0, hsw1, hsum]

theorem orbitFinset_le_four {e f : Fin 6 → ℕ} (he : ∀ r, e r ≤ 4) (hf : f ∈ orbitFinset e) :
    ∀ r, f r ≤ 4 := by
  have hsw0 : ∀ g : Fin 6 → ℕ, (∀ r, g r ≤ 4) → ∀ r, sw0 g r ≤ 4 := fun g hg r ↦ by
    fin_cases r <;> simpa [sw0] using hg _
  have hsw1 : ∀ g : Fin 6 → ℕ, (∀ r, g r ≤ 4) → ∀ r, sw1 g r ≤ 4 := fun g hg r ↦ by
    fin_cases r <;> simpa [sw1] using hg _
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact he
  · exact hsw0 e he
  · exact hsw1 e he
  · exact hsw0 (sw1 e) (hsw1 e he)

/-- The `H`-orbit Griffiths 1-cocycle on `V_{ia} ∩ V_{jb}` for basis orbit `a : Fin 33`. -/
def fermatGammaOrbit (p : ℕ) [Fact p.Prime] (a : Fin 33) (ia jb : FermatChartIndex) :
    deRhamModule (ZMod p) (fermatOverlapRing p ia jb) 3 :=
  ∑ e ∈ orbitFinset (B6 a), fermatGamma p e ia jb

/-- The Frobenius-twisted `H`-orbit Griffiths 1-cocycle on `V_{ia} ∩ V_{jb}`. -/
def fermatGammaOrbitTwist (p : ℕ) [Fact p.Prime] (a : Fin 33) (ia jb : FermatChartIndex) :
    deRhamModule (ZMod p) (FrobTwist (ZMod p) p (fermatOverlapRing p ia jb)) 3 :=
  ∑ e ∈ orbitFinset (B6 a), fermatGammaTwist p e ia jb

/-- The `H`-orbit closed 3-form lift `β_a = ∑_{e ∈ orbit(B6 a)} β_e` on `V_{ia} ∩ V_{jb}`. -/
def fermatBetaOrbit {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (a : Fin 33) (ia jb : FermatChartIndex) :
    deRhamModule (ZMod p) (fermatOverlapRing p ia jb) 3 :=
  ∑ e ∈ orbitFinset (B6 a), fermatBeta hq e ia jb

private theorem linearMap_sum_eq_zero {R M N : Type} [Semiring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] {ι : Type*}
    (s : Finset ι) (L : M →ₗ[R] N) (f : ι → M)
    (h0 : ∀ x ∈ s, L (f x) = 0) : L (∑ x ∈ s, f x) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero h0

theorem fermatBetaOrbit_deRham_closed {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (a : Fin 33) (ia jb : FermatChartIndex) :
    deRhamDiff (ZMod p) (fermatOverlapRing p ia jb) 3 (fermatBetaOrbit hq a ia jb) = 0 :=
  linearMap_sum_eq_zero (orbitFinset (B6 a)) (deRhamDiff (ZMod p) (fermatOverlapRing p ia jb) 3)
    (fun e ↦ fermatBeta hq e ia jb)
    (fun e he ↦ fermatBeta_deRham_closed hq e (orbitFinset_sum (B6_sum a) he)
      (orbitFinset_le_four (B6_le_four a) he) ia jb)

/-- The `H`-orbit closed 3-form lift bundled as a 3-cycle in `deRhamFrobComplex`. -/
def fermatBetaOrbitClosed {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (a : Fin 33) (ia jb : FermatChartIndex) :
    (deRhamFrobComplex (ZMod p) p (fermatOverlapRing p ia jb)).cycles (Int.ofNat 3) :=
  ⟨fermatBetaOrbit hq a ia jb, fermatBetaOrbit_deRham_closed hq a ia jb⟩

private theorem linearMap_sum_smul_eq {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N] [Module R N]
    {ι : Type*} (s : Finset ι) (L : M →ₗ[S] N) (f : ι → M) (g : ι → N) (c : R)
    (hfg : ∀ x ∈ s, L (f x) = c • g x) :
    L (∑ x ∈ s, f x) = c • ∑ x ∈ s, g x := by
  rw [map_sum, Finset.sum_congr rfl hfg, ← Finset.smul_sum]

private theorem subtype_val_sum {M : Type} [AddCommMonoid M] {S : Type} [SetLike S M]
    [AddSubmonoidClass S M] (A : S) {ι : Type*} (s : Finset ι) (f : ι → A) :
    (∑ x ∈ s, f x).val = ∑ x ∈ s, (f x).val :=
  map_sum (AddSubmonoidClass.subtype A) f s

/-- **Orbit Cartier Eigenvalue Theorem**: for every prime `p = 6 * q + 1`, every orbit index
`a : Fin 33`, and every pairwise overlap `(ia, jb)` of the 30 Fermat charts, the étale Cartier
operator acts on `fermatBetaOrbitClosed hq a ia jb` by the nonzero scalar
`-(fermatMultinomial p (B6 a) : ZMod p)`. -/
theorem fermat_orbit_cartier_eigenvalue {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (a : Fin 33) (ia jb : FermatChartIndex) :
    letI := fermatOverlap_hasEtaleFrobSquare hq ia jb
    etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3
      (fermatBetaOrbitClosed hq a ia jb) =
      (-(fermatMultinomial p (B6 a) : ZMod p)) • fermatGammaOrbitTwist p a ia jb := by
  have := fermatOverlap_hasEtaleFrobSquare hq ia jb
  let cyc : ↥(orbitFinset (B6 a)) →
      (deRhamFrobComplex (ZMod p) p (fermatOverlapRing p ia jb)).cycles (Int.ofNat 3) := fun e ↦
    fermatBetaClosed hq e.val (orbitFinset_sum (B6_sum a) e.property)
      (orbitFinset_le_four (B6_le_four a) e.property) ia jb
  have hcyc_sum : fermatBetaOrbitClosed hq a ia jb = ∑ e ∈ (orbitFinset (B6 a)).attach, cyc e := by
    apply Subtype.ext
    have hcoe : (∑ e ∈ (orbitFinset (B6 a)).attach, cyc e).val =
        ∑ e ∈ (orbitFinset (B6 a)).attach, fermatBeta hq e.val ia jb :=
      subtype_val_sum _ (orbitFinset (B6 a)).attach cyc
    exact (Finset.sum_attach (orbitFinset (B6 a)) (fun e ↦ fermatBeta hq e ia jb)).symm.trans hcoe.symm
  have hstep := linearMap_sum_smul_eq (orbitFinset (B6 a)).attach
    (etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3)
    cyc (fun e ↦ fermatGammaTwist p e.val ia jb) (-(fermatMultinomial p (B6 a) : ZMod p))
    (fun e _ ↦ (fermat_global_cartier_exact hq e.val (orbitFinset_sum (B6_sum a) e.property)
      (orbitFinset_le_four (B6_le_four a) e.property) ia jb).trans
      (congrArg (· • fermatGammaTwist p e.val ia jb)
        (congrArg (fun n : ℕ ↦ -(n : ZMod p))
          (fermatMultinomial_orbit_invariant p (B6 a) e.val e.property))))
  exact (congrArg (etaleCartier (ZMod p) p 4 (fermatOverlapCoordinates p ia jb) 3) hcyc_sum).trans
    (hstep.trans (congrArg ((-(fermatMultinomial p (B6 a) : ZMod p)) • ·)
      (Finset.sum_attach (orbitFinset (B6 a)) (fun e ↦ fermatGammaTwist p e ia jb))))

/-- Each orbit Cartier eigenvalue `-(fermatMultinomial p (B6 a) : ZMod p)` is nonzero in `ZMod p`. -/
theorem fermat_orbit_cartier_eigenvalue_ne_zero {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1)
    (a : Fin 33) : (-(fermatMultinomial p (B6 a) : ZMod p)) ≠ 0 :=
  neg_ne_zero.mpr (fermatMultinomial_ne_zero hq (B6 a) (B6_sum a) (B6_le_four a))

/-- The `33 × 33` diagonal Fermat Cartier matrix has nonzero determinant in `ZMod p`. -/
theorem fermatCartierMatrix_det_ne_zero {p q : ℕ} [Fact p.Prime] (hq : p = 6 * q + 1) :
    (fermatCartierMatrix p).det ≠ 0 :=
  isUnit_iff_ne_zero.mp (fermat_cartier_diagonal_invertible hq)

end

end QcrFermatWilson
