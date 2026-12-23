import HodgeComputer.Constructions.EllipticPoints.Infinity
import HodgeComputer.Constructions.EllipticPoints.Pencil
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Data.Fin.VecNotation

/-!
# The degree calculation and residue at ξ = ∞

Section 8 of Diamond and Burns. Polynomial variables are in the order
b, c, d, e. We set d = ξ, e = λξ, and ε = 1/ξ. Reversing each polynomial
at its degree bound makes the coefficient of ε⁻¹ accessible by evaluating
a power series at zero.
-/

noncomputable section
namespace EllipticPoints.Expansion

open Polynomial
open scoped PowerSeries LaurentSeries

variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-- Substitution (22) leaves a polynomial in ξ. -/
def fibre (b c l : E) (S : MvPolynomial (Fin 4) F) : E[X] :=
  MvPolynomial.eval₂Hom (C.comp (algebraMap F E)) ![C b, C c, X, C l * X] S

theorem fibre_sum (b c l : E) (S : MvPolynomial (Fin 4) F) :
    fibre b c l S = ∑ m ∈ S.support,
      C (algebraMap F E (S.coeff m) * b ^ m 0 * c ^ m 1 * l ^ m 3) * X ^ (m 2 + m 3) := by
  unfold fibre
  conv_lhs => rw [S.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
  simp [pow_add]
  ring

private theorem mono_bound {S : MvPolynomial (Fin 4) F} {n : ℕ} (hs : S.totalDegree ≤ n)
    {m : Fin 4 →₀ ℕ} (hm : m ∈ S.support) :
    m 0 + m 1 + m 2 + m 3 ≤ n := by
  have h := (MvPolynomial.le_totalDegree hm).trans hs
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four] at h
  exact h

theorem fibre_degree (b c l : E) (S : MvPolynomial (Fin 4) F) {n : ℕ} (hs : S.totalDegree ≤ n) :
    (fibre b c l S).natDegree ≤ n := by
  rw [fibre_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  have h := mono_bound hs hm
  omega

/-- Only powers of λ and constants from F can occur at the top degree. -/
theorem fibre_top (b c l : E) (S : MvPolynomial (Fin 4) F) {n : ℕ} (hs : S.totalDegree ≤ n) :
    (fibre b c l S).coeff n =
      ∑ m ∈ S.support, if n = m 2 + m 3 then algebraMap F E (S.coeff m) * l ^ m 3 else 0 := by
  rw [fibre_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [coeff_C_mul_X_pow]
  split
  · have h := mono_bound hs hm
    simp [show m 0 = 0 by omega, show m 1 = 0 by omega]
  · rfl

theorem top_constant [CharZero E] (d : Derivation ℚ E E) (hd : ∀ a, d (algebraMap F E a) = 0)
    (b c l : E) (hl : d l = 0) (S : MvPolynomial (Fin 4) F) {n : ℕ} (hs : S.totalDegree ≤ n) :
    d ((fibre b c l S).coeff n) = 0 := by
  rw [fibre_top _ _ _ _ hs, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  split <;> simp [Derivation.leibniz, Derivation.leibniz_pow, hd, hl]

/-- Leading coefficient of u divided by ξ³. -/
def uInf (b c l : E) (U S : MvPolynomial (Fin 4) F) (n : ℕ) : E :=
  (fibre b c l U).coeff (2 * n + 3) / (fibre b c l S).coeff n ^ 2

theorem uInf_constant [CharZero E] (d : Derivation ℚ E E) (hd : ∀ a, d (algebraMap F E a) = 0)
    (b c l : E) (hl : d l = 0) (U S : MvPolynomial (Fin 4) F) {n : ℕ}
    (hu : U.totalDegree ≤ 2 * n + 3) (hs : S.totalDegree ≤ n) :
    d (uInf b c l U S n) = 0 := by
  simp [uInf, Derivation.leibniz_div, Derivation.leibniz_pow,
    top_constant d hd b c l hl U hu, top_constant d hd b c l hl S hs]

section Series

local notation "red" => PowerSeries.constantCoeff (R := E)
local notation "ι" => HahnSeries.ofPowerSeries ℤ E
local notation "ε" => (HahnSeries.single (1 : ℤ) (1 : E))
local notation "ξ" => (HahnSeries.single (-1 : ℤ) (1 : E))
local notation "κ" => (HahnSeries.C : E →+* E⸨X⸩)

/-- Reversing at the specified bound handles zero and lower-degree numerators. -/
def rev (n : ℕ) (p : E[X]) : E⟦X⟧ := (reflect n p : E⟦X⟧)

theorem rev_zero (n : ℕ) (p : E[X]) : red (rev n p) = p.coeff n := by
  rw [rev, constantCoeff_coe, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]

private theorem eval_eps (p : E[X]) : p.eval₂ κ ε = ι (p : E⟦X⟧) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, coe_add, map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, coe_mul, coe_C, coe_pow, coe_X,
      map_mul, map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C,
      eval₂_mul, eval₂_C, eval₂_X_pow]

/-- Expansion of p(1/ε) as the product of ε⁻ⁿ and a regular series. -/
theorem rev_eval (p : E[X]) {n : ℕ} (h : p.natDegree ≤ n) :
    p.eval₂ κ ξ = ι (rev n p) * ξ ^ n := by
  let := invertibleOfNonzero (HahnSeries.single_ne_zero (a := (-1 : ℤ)) (one_ne_zero : (1 : E) ≠ 0))
  have hi : ⅟ξ = ε := by rw [invOf_eq_inv, HahnSeries.inv_single, neg_neg, inv_one]
  rw [← eval₂_reflect_mul_pow κ ξ n p h, hi, eval_eps]
  rfl

private theorem inv_expand (p : E⟦X⟧) (hp : red p ≠ 0) : ι (p⁻¹) = (ι p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, PowerSeries.mul_inv_cancel _ hp, map_one]

/-- The factor multiplying the leading power of ε after substitution. -/
def regularPart (n k : ℕ) (p S : E[X]) (z : E⟦X⟧) : E⟦X⟧ :=
  rev (2 * n + k) p * (rev n S)⁻¹ ^ 2 * z⁻¹ ^ 5

theorem regularPart_zero (n k : ℕ) (p S : E[X]) (z : E⟦X⟧) :
    red (regularPart n k p S z) =
      p.coeff (2 * n + k) / (S.coeff n) ^ 2 / (red z) ^ 5 := by
  simp only [regularPart, map_mul, map_pow, PowerSeries.constantCoeff_inv, rev_zero,
    div_eq_mul_inv, inv_pow]

private theorem cancel_power (X a b z : E⸨X⸩) (hX : X ≠ 0) (n k : ℕ) :
    (a * X ^ (2 * n + k)) / (b * X ^ n) ^ 2 / z ^ 5 =
      X ^ k * (a * b⁻¹ ^ 2 * z⁻¹ ^ 5) := by
  have hx := pow_ne_zero 2 (pow_ne_zero n hX)
  rw [pow_add, mul_comm 2 n, pow_mul, mul_pow, mul_comm ((X ^ n) ^ 2), ← mul_assoc,
    mul_div_mul_right _ _ hx]
  simp only [div_eq_mul_inv, inv_pow]
  ring

theorem expand_fraction (n k : ℕ) (p S : E[X]) (z : E⟦X⟧)
    (hp : p.natDegree ≤ 2 * n + k) (hs : S.natDegree = n)
    (hs0 : S ≠ 0) (hz : red z ≠ 0) :
    p.eval₂ κ ξ / (S.eval₂ κ ξ) ^ 2 / (ι z) ^ 5 =
      ξ ^ k * ι (regularPart n k p S z) := by
  have hr : red (rev n S) ≠ 0 := by
    rw [rev_zero, ← hs, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hs0
  rw [rev_eval p hp, rev_eval S hs.le, regularPart, map_mul, map_mul, map_pow, map_pow,
    inv_expand _ hr, inv_expand _ hz]
  exact cancel_power _ _ _ _ (HahnSeries.single_ne_zero one_ne_zero) n k

/-- After moving dξ to the front and substituting dξ = −ε⁻²dε, the first
coefficient is ε² u z⁻⁵. The second is its negative with v replacing u. -/
def weight (p S : E[X]) (z : E⟦X⟧) : E⸨X⸩ :=
  ε ^ 2 * (p.eval₂ κ ξ / (S.eval₂ κ ξ) ^ 2 / (ι z) ^ 5)

private theorem reciprocal : ε * ξ = 1 := by
  rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul]
  rfl

private theorem weight_u (n : ℕ) (U S : E[X]) (z : E⟦X⟧)
    (hu : U.natDegree ≤ 2 * n + 3) (hs : S.natDegree = n)
    (hs0 : S ≠ 0) (hz : red z ≠ 0) :
    weight U S z = ξ * ι (regularPart n 3 U S z) := by
  rw [weight, expand_fraction n 3 U S z hu hs hs0 hz, ← mul_assoc, pow_succ ξ 2,
    ← mul_assoc, ← mul_pow, reciprocal, one_pow, one_mul]

private theorem weight_v (n : ℕ) (V S : E[X]) (z : E⟦X⟧)
    (hv : V.natDegree ≤ 2 * n + 2) (hs : S.natDegree = n)
    (hs0 : S ≠ 0) (hz : red z ≠ 0) :
    weight V S z = ι (regularPart n 2 V S z) := by
  rw [weight, expand_fraction n 2 V S z hv hs hs0 hz, ← mul_assoc,
    ← mul_pow, reciprocal, one_pow, one_mul]

/-- The three coefficients of the residue on the ordered base forms
dc ∧ dλ, db ∧ dλ, db ∧ dc. The pure base term is omitted. -/
def residue (b l : E) (U V S : E[X]) (z : E⟦X⟧) : E × E × E :=
  ((weight U S z).coeff (-1), (-weight V S z).coeff (-1),
    ((1 - κ (b * l) * ε) * weight V S z).coeff (-1))

theorem residue_polynomial (n : ℕ) (b l : E) (U V S : E[X]) (z : E⟦X⟧)
    (hu : U.natDegree ≤ 2 * n + 3) (hv : V.natDegree ≤ 2 * n + 2)
    (hs : S.natDegree = n) (hs0 : S ≠ 0) (hz : red z ≠ 0) :
    residue b l U V S z =
      (U.coeff (2 * n + 3) / (S.coeff n) ^ 2 / (red z) ^ 5, 0, 0) := by
  have hzero (p : E⟦X⟧) : (ι p).coeff (-1) = 0 := by
    rw [PowerSeries.coeff_coe, ite_eq_left (by decide)]
  have hfac : (1 - κ (b * l) * ε) = ι (1 - PowerSeries.C (b * l) * PowerSeries.X) := by
    rw [map_sub (ι), map_one (ι), map_mul (ι), HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X]
  rw [residue, weight_u n U S z hu hs hs0 hz, weight_v n V S z hv hs hs0 hz,
    hfac, ← map_neg, ← map_mul, hzero, hzero, HahnSeries.coeff_single_mul, sub_self, one_mul]
  rw [PowerSeries.coeff_coe, ite_eq_right (lt_irrefl _), Int.natAbs_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, regularPart_zero]

/-- Hensel lifting of any nonzero sixth root of the constant coefficient. -/
theorem branch_exists [CharZero E] (p : E⟦X⟧) {a : E} (ha : a ≠ 0) (h : a ^ 6 = red p) :
    ∃ z : E⟦X⟧, red z = a ∧ z ^ 6 = p := by
  let f : Polynomial (PowerSeries E) := X ^ 6 - C p
  let I : Ideal E⟦X⟧ := Ideal.span {PowerSeries.X}
  have hm : f.Monic := monic_X_pow_sub_C p (by decide)
  have h0 : f.eval (PowerSeries.C a) ∈ I := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [f, h]
  have h1 : IsUnit (Ideal.Quotient.mk I (f.derivative.eval (PowerSeries.C a))) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simp [f, ha, map_ofNat]
    norm_num
  obtain ⟨z, hz, hr⟩ := HenselianRing.is_henselian f hm _ h0 h1
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hr
  refine ⟨z, ?_, ?_⟩
  · simpa [sub_eq_zero] using hr
  · simpa [IsRoot, f, sub_eq_zero] using hz

variable [CharZero E]

/-- The local equation is z⁶ = P(ε²). -/
def localP (b c l : E) : E⟦X⟧ :=
  (Pencil.pencil b c l).toPoly.eval₂ PowerSeries.C (PowerSeries.X ^ 2)

omit [CharZero E] in
theorem localP_zero (b c l : E) : red (localP b c l) = 1 + l ^ 6 := by
  simp only [localP, Cubic.toPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
  simp [Pencil.pencil]

/-- Each choice of z∞ lifts to a power series of the cover. -/
theorem skew_branch (b c l a : E) (hd : 1 + l ^ 6 ≠ 0) (ha : a ^ 6 = 1 + l ^ 6) :
    ∃ z : E⟦X⟧, red z = a ∧ z ^ 6 = localP b c l := by
  have ha0 : a ≠ 0 := by
    intro he
    exact hd (by simpa [he] using ha.symm)
  exact branch_exists _ ha0 (ha.trans (localP_zero _ _ _).symm)

/-- Full fibre degree. The residue is the first coordinate only, and it
is killed by every base derivative fixing constants and λ. This supplies
the coefficient used in `Infinity.correction_div`. -/
theorem full_degree_residue (b c l : E) (hd : 1 + l ^ 6 ≠ 0)
    (U V S : MvPolynomial (Fin 4) F) {n : ℕ} (hn : 0 < n)
    (hu : U.totalDegree ≤ 2 * n + 3) (hv : V.totalDegree ≤ 2 * n + 2)
    (hs : S.totalDegree = n) (hm : (fibre b c l S).natDegree = n)
    (z : E⟦X⟧) (hz : z ^ 6 = localP b c l) :
    let H := uInf b c l U S n / (red z) ^ 5
    residue b l (fibre b c l U) (fibre b c l V) (fibre b c l S) z = (H, 0, 0) ∧
      ∀ d : Derivation ℚ E E, (∀ a, d (algebraMap F E a) = 0) → d l = 0 → d H = 0 := by
  have hz6 : (red z) ^ 6 = 1 + l ^ 6 := by rw [← map_pow, hz, localP_zero]
  have hz0 : red z ≠ 0 := by
    intro h
    exact hd (by simpa [h] using hz6.symm)
  have hs0 : fibre b c l S ≠ 0 := by
    intro h
    exact hn.ne (by simpa [h] using hm)
  refine ⟨residue_polynomial n b l _ _ _ z (fibre_degree b c l U hu) (fibre_degree b c l V hv)
    hm hs0 hz0, ?_⟩
  intro d h hl
  exact Infinity.branch_constant d (uInf_constant d h b c l hl U S hu hs.le) hz6 hl

end Series
end EllipticPoints.Expansion
