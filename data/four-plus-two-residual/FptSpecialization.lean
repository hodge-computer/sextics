import Proposal.FptSuspension
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus
import HodgeComputer.Constructions.TwistedDeRham.Specialization
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-!
# Unconditional Pole-Removal Specialization and Algebraic Homogenization

Given a generic four-variable rational core primitive solving
`∑ i, D_i (W i) - (5 / (3 * H_t)) * ∑ i, W i * D_i H_t = A_fpt`
over the fraction field `K = Frac(ℂ[t_e : e ∈ E])` of a polynomial family `H_t` specializing
to `H_fpt` at a point `t0 : E → ℂ`, this module:
1. Clears spatial and parameter denominators to a cleared polynomial PDE over `ℂ[t_e][z]`;
2. Specializes unconditionally to `H_fpt` by delegating to
   `TwistedDeRham.Specialization.specialize` at twist `α = 5 / 3`;
3. Algebraically homogenizes the specialized rational solution to degree 7 via the exact
   polynomial recursion `P_{k+1} = G_tilde * P_k' - (k + 1) * P_k * G_tilde'` and a
   skew-homogeneity invariant;
4. Applies `FptSuspension.hasCertificate_of_core_certificate` to produce
   `HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`.
-/

set_option autoImplicit false

noncomputable section

namespace FptSpecialization

open MvPolynomial ResidueCalculus FptSuspension
open scoped BigOperators

abbrev CoreRat := FractionRing CorePoly
abbrev PolyS := Polynomial CorePoly
abbrev RatS := FractionRing PolyS

/-- Build a `ℤ`-derivation for any `Algebra ℤ R` instance from an additive map with Leibniz rule. -/
private def mkIntDeriv {R : Type*} [CommRing R] [Algebra ℤ R]
    (f : R →+ R) (h1 : f 1 = 0) (hleib : ∀ a b, f (a * b) = a • f b + b • f a) :
    Derivation ℤ R R where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun n x => by
    rw [Algebra.smul_def, eq_intCast, ← zsmul_eq_mul, map_zsmul, RingHom.id_apply]
  map_one_eq_zero' := h1
  leibniz' := hleib

/-- Re-tag a `ℤ`-derivation between any two `Algebra ℤ R` instances. -/
private def retagIntDeriv {R : Type*} [CommRing R] {i1 i2 : Algebra ℤ R}
    (D : @Derivation ℤ R R _ _ _ i1 _ _) : @Derivation ℤ R R _ _ _ i2 _ _ :=
  let _ : Algebra ℤ R := i1
  @mkIntDeriv R _ i2
    { toFun := D, map_zero' := D.map_zero, map_add' := D.map_add }
    D.map_one_eq_zero D.leibniz

/-- Partial derivative `∂_{z_i}` on `CorePoly` packaged with `Ring.toIntAlgebra CorePoly`. -/
private def corePartialDeriv (i : Fin 4) :
    @Derivation ℤ CorePoly CorePoly _ _ _ (Ring.toIntAlgebra CorePoly) _ _ :=
  @retagIntDeriv CorePoly _ _ (Ring.toIntAlgebra CorePoly) (integerPartial (R := ℂ) i)

private theorem corePartialDeriv_apply (i : Fin 4) (p : CorePoly) :
    corePartialDeriv i p = pderiv i p := rfl

/-- Spatial partial derivation `∂_{z_i}` extended coefficientwise to `(ℂ[z])[s]`,
packaged with `Ring.toIntAlgebra PolyS`. -/
def polySpatialDeriv (i : Fin 4) :
    @Derivation ℤ PolyS PolyS _ _ _ (Ring.toIntAlgebra PolyS) _ _ :=
  @retagIntDeriv PolyS _ _ (Ring.toIntAlgebra PolyS)
    (coefficientPolynomialDerivation (integerPartial (R := ℂ) i))

private theorem polySpatialDeriv_coeff (i : Fin 4) (p : PolyS) (n : ℕ) :
    (polySpatialDeriv i p).coeff n = pderiv i (p.coeff n) := rfl

private theorem polySpatialDeriv_C (i : Fin 4) (a : CorePoly) :
    polySpatialDeriv i (Polynomial.C a) = Polynomial.C (pderiv i a) :=
  coefficientPolynomialDerivation_C (integerPartial (R := ℂ) i) a

private theorem polySpatialDeriv_X (i : Fin 4) :
    polySpatialDeriv i (Polynomial.X : PolyS) = 0 :=
  coefficientPolynomialDerivation_X (integerPartial (R := ℂ) i)

/-- Parameter derivation `∂_s` on `(ℂ[z])[s]`, packaged with `Ring.toIntAlgebra PolyS`. -/
private def polyTimeDeriv :
    @Derivation ℤ PolyS PolyS _ _ _ (Ring.toIntAlgebra PolyS) _ _ :=
  @retagIntDeriv PolyS _ _ (Ring.toIntAlgebra PolyS) (timePolynomialDerivation (E := CorePoly))

private theorem polyTimeDeriv_apply (p : PolyS) : polyTimeDeriv p = p.derivative := rfl

private theorem polyTime_spatial_commute (i : Fin 4) :
    Function.Commute polyTimeDeriv (polySpatialDeriv i) :=
  time_coefficientPolynomialDerivation_commute (integerPartial (R := ℂ) i)

/-- Spatial partial derivation `∂_{z_i}` on `Frac((ℂ[z])[s])` (`Ring.toIntAlgebra RatS`). -/
def ratSpatialDeriv (i : Fin 4) :
    @Derivation ℤ RatS RatS _ _ _ (Ring.toIntAlgebra RatS) _ _ :=
  extendRingDerivation (P := PolyS) (L := RatS) (polySpatialDeriv i)

/-- Parameter derivation `∂_s` on `Frac((ℂ[z])[s])` (`Ring.toIntAlgebra RatS`). -/
def ratTimeDeriv :
    @Derivation ℤ RatS RatS _ _ _ (Ring.toIntAlgebra RatS) _ _ :=
  extendRingDerivation (P := PolyS) (L := RatS) polyTimeDeriv

/-- Spatial partial derivation `∂_{z_i}` on `ℂ(z) = Frac(ℂ[z])` (`Ring.toIntAlgebra CoreRat`). -/
def coreRatDeriv (i : Fin 4) :
    @Derivation ℤ CoreRat CoreRat _ _ _ (Ring.toIntAlgebra CoreRat) _ _ :=
  extendRingDerivation (P := CorePoly) (L := CoreRat) (corePartialDeriv i)

theorem ratTimeDeriv_commute_spatial (i : Fin 4) (x : RatS) :
    ratTimeDeriv (ratSpatialDeriv i x) = ratSpatialDeriv i (ratTimeDeriv x) :=
  extendRingDerivation_commute (P := PolyS) (L := RatS) polyTimeDeriv (polySpatialDeriv i)
    (polyTime_spatial_commute i) x

theorem ratSpatialDeriv_algebraMap (i : Fin 4) (p : PolyS) :
    ratSpatialDeriv i (algebraMap PolyS RatS p) = algebraMap PolyS RatS (polySpatialDeriv i p) :=
  extendRingDerivation_apply (P := PolyS) (L := RatS) (polySpatialDeriv i) p

theorem ratTimeDeriv_algebraMap (p : PolyS) :
    ratTimeDeriv (algebraMap PolyS RatS p) = algebraMap PolyS RatS p.derivative :=
  extendRingDerivation_apply (P := PolyS) (L := RatS) polyTimeDeriv p

theorem coreRatDeriv_algebraMap (i : Fin 4) (p : CorePoly) :
    coreRatDeriv i (algebraMap CorePoly CoreRat p) = algebraMap CorePoly CoreRat (pderiv i p) :=
  extendRingDerivation_apply (P := CorePoly) (L := CoreRat) (corePartialDeriv i) p

/-- Quotient rule for any `ℤ`-derivation on a field `F`. -/
private theorem fieldDeriv_div {F : Type*} [Field F] {instA : Algebra ℤ F}
    (D : @Derivation ℤ F F _ _ _ instA _ _) (x y : F) (hy : y ≠ 0) :
    D (x / y) = (D x * y - x * D y) / y ^ 2 := by
  have h1 := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy] at h1
  simp only [smul_eq_mul] at h1
  have h2 : D x * y = x * D y + y ^ 2 * D (x / y) := by
    have hmul := congrArg (y * ·) h1
    rw [mul_add, show y * (x / y * D y) = (y * (x / y)) * D y by ring,
      mul_div_cancel₀ x hy] at hmul
    linear_combination hmul
  rw [eq_div_iff (pow_ne_zero 2 hy)]
  linear_combination -h2

/-- Bridge between the shared `TwistedDeRham.op (5 / 3)` sum and the explicit formula. -/
private theorem sum_op_five_thirds {F : Type*} [Field F]
    (D : Fin 4 → Derivation ℤ F F) (H : F) (W : Fin 4 → F) :
    (∑ i : Fin 4, TwistedDeRham.op (5 / 3 : ℚ) H (D i) (W i)) =
      (∑ i : Fin 4, D i (W i)) - ((5 : F) / 3) * (∑ i : Fin 4, W i * D i H) / H := by
  have h53 : ((5 / 3 : ℚ) : F) = (5 : F) / 3 := by rw [Rat.cast_def]; norm_num
  simp only [TwistedDeRham.op_apply, h53, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Twisted divergence operator `D_H(W) = ∑ ∂_i W_i - (5/3) * (∑ W_i ∂_i H) / H` on `Frac((ℂ[z])[s])`. -/
def twistedDivS (H : RatS) (W : Fin 4 → RatS) : RatS :=
  ∑ i : Fin 4, TwistedDeRham.op (5 / 3 : ℚ) H (ratSpatialDeriv i) (W i)

/-- Twisted divergence operator `D_{H0}(W)` on `ℂ(z)`. -/
def twistedDivCore (H0 : CoreRat) (W : Fin 4 → CoreRat) : CoreRat :=
  ∑ i : Fin 4, TwistedDeRham.op (5 / 3 : ℚ) H0 (coreRatDeriv i) (W i)

private theorem polySpatialDeriv_X_pow (i : Fin 4) (m : ℕ) :
    polySpatialDeriv i (Polynomial.X ^ m : PolyS) = 0 := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact (polySpatialDeriv i).map_one_eq_zero
  | succ m ih =>
    rw [pow_succ, (polySpatialDeriv i).leibniz, ih, polySpatialDeriv_X]
    simp only [smul_eq_mul, mul_zero, add_zero]

private theorem deriv_natCast_zero {R : Type*} [CommRing R] {instA : Algebra ℤ R}
    (D : @Derivation ℤ R R _ _ _ instA _ _) (n : ℕ) : D (n : R) = 0 := by
  have h : (n : R) = n • (1 : R) := by rw [nsmul_eq_mul, mul_one]
  rw [h, map_nsmul, D.map_one_eq_zero, smul_zero]

private theorem frac4_0 {F : Type*} [Field F] (a b0 b1 b2 b3 : F)
    (h0 : b0 ≠ 0) (h1 : b1 ≠ 0) (h2 : b2 ≠ 0) (h3 : b3 ≠ 0) :
    a / b0 = a * (b1 * b2 * b3) / (b0 * b1 * b2 * b3) := by
  field_simp [h0, h1, h2, h3]

private theorem frac4_1 {F : Type*} [Field F] (a b0 b1 b2 b3 : F)
    (h0 : b0 ≠ 0) (h1 : b1 ≠ 0) (h2 : b2 ≠ 0) (h3 : b3 ≠ 0) :
    a / b1 = a * (b0 * b2 * b3) / (b0 * b1 * b2 * b3) := by
  field_simp [h0, h1, h2, h3]

private theorem frac4_2 {F : Type*} [Field F] (a b0 b1 b2 b3 : F)
    (h0 : b0 ≠ 0) (h1 : b1 ≠ 0) (h2 : b2 ≠ 0) (h3 : b3 ≠ 0) :
    a / b2 = a * (b0 * b1 * b3) / (b0 * b1 * b2 * b3) := by
  field_simp [h0, h1, h2, h3]

private theorem frac4_3 {F : Type*} [Field F] (a b0 b1 b2 b3 : F)
    (h0 : b0 ≠ 0) (h1 : b1 ≠ 0) (h2 : b2 ≠ 0) (h3 : b3 ≠ 0) :
    a / b3 = a * (b0 * b1 * b2) / (b0 * b1 * b2 * b3) := by
  field_simp [h0, h1, h2, h3]

private theorem clear_twisted_div_field {F : Type*} [Field F]
    (H G d e A : F) (hH : H ≠ 0) (hG : G ≠ 0) (h3 : (3 : F) ≠ 0)
    (h : d / G ^ 2 - (5 : F) / 3 * (e / G) / H = A) :
    3 * H * d - 5 * G * e = 3 * H * G ^ 2 * A := by
  field_simp [hH, hG, h3] at h
  linear_combination h

private theorem twisted_div_of_cleared_field {F : Type*} [Field F]
    (H G d e A : F) (hH : H ≠ 0) (hG : G ≠ 0) (h3 : (3 : F) ≠ 0)
    (h : 3 * H * d - 5 * G * e = 3 * H * G ^ 2 * A) :
    d / G ^ 2 - (5 : F) / 3 * (e / G) / H = A := by
  field_simp [hH, hG, h3]
  linear_combination h

private theorem clear_generic_twisted_div_field {F : Type*} [Field F]
    (H G d e A : F) (hH : H ≠ 0) (hG : G ≠ 0) (h3 : (3 : F) ≠ 0)
    (h : d / G ^ 2 - (5 : F) / (3 * H) * (e / G) = A) :
    3 * H * d - 5 * G * e = 3 * H * G ^ 2 * A := by
  field_simp [hH, hG, h3] at h
  linear_combination h

private theorem homogRec_step_field {F : Type*} [Field F]
    (G G' P P' : F) (k : ℕ) (hG : G ≠ 0) :
    (P' * G ^ (k + 1) - P * (((k + 1 : ℕ) : F) * G ^ k * G')) / (G ^ (k + 1)) ^ 2 =
      (G * P' - ((k + 1 : ℕ) : F) * P * G') / G ^ (k + 1 + 1) := by
  have h1 : G ^ (k + 1) = G ^ k * G := pow_succ G k
  have h2 : G ^ (k + 1 + 1) = G ^ k * G ^ 2 := by rw [pow_succ, pow_succ]; ring
  rw [h1, h2]
  field_simp [hG, pow_ne_zero k hG]

private theorem mul_prod_div_field {F : Type*} [Field F] (a b c : F) (ha : a ≠ 0) :
    a * b * (c / a) = c * b := by
  field_simp [ha]

private theorem algebraMap_polyS_ne_zero {b : PolyS} (hb : b.coeff 0 ≠ 0) :
    algebraMap PolyS RatS b ≠ 0 := by
  intro h
  have hb0 : b = 0 := IsFractionRing.injective PolyS RatS (by simpa using h)
  exact hb (by simp [hb0])

private theorem algebraMap_core_ne_zero {c : CorePoly} (hc : c ≠ 0) :
    algebraMap CorePoly CoreRat c ≠ 0 := by
  intro h
  exact hc (IsFractionRing.injective CorePoly CoreRat (by simpa using h))

private theorem three_ne_zero_corePoly : (3 : CorePoly) ≠ 0 := by
  rw [show (3 : CorePoly) = C (3 : ℂ) from (map_ofNat C 3).symm]
  exact C_ne_zero.mpr (by norm_num)

private theorem three_ne_zero_coreRat : (3 : CoreRat) ≠ 0 := by
  rw [show (3 : CoreRat) = algebraMap CorePoly CoreRat 3 from (map_ofNat _ 3).symm]
  exact algebraMap_core_ne_zero three_ne_zero_corePoly

private theorem three_ne_zero_ratS : (3 : RatS) ≠ 0 := by
  rw [show (3 : RatS) = algebraMap PolyS RatS (Polynomial.C 3) by
    rw [show (Polynomial.C (3 : CorePoly) : PolyS) = 3 from map_ofNat Polynomial.C 3, map_ofNat]]
  exact algebraMap_polyS_ne_zero (by rw [Polynomial.coeff_C_zero]; exact three_ne_zero_corePoly)

private theorem twistedDivS_iterate_ratTimeDeriv_C (H0 : CorePoly) (k : ℕ) (W : Fin 4 → RatS) :
    twistedDivS (algebraMap PolyS RatS (Polynomial.C H0)) (fun i => ratTimeDeriv^[k] (W i)) =
      ratTimeDeriv^[k] (twistedDivS (algebraMap PolyS RatS (Polynomial.C H0)) W) := by
  have hnab (x : RatS) :
      TwistedDeRham.op (5 / 3 : ℚ) (algebraMap PolyS RatS (Polynomial.C H0)) ratTimeDeriv x =
        ratTimeDeriv x := by
    rw [TwistedDeRham.op_apply, ratTimeDeriv_algebraMap, Polynomial.derivative_C, map_zero]
    simp
  have hstep (V : Fin 4 → RatS) :
      twistedDivS (algebraMap PolyS RatS (Polynomial.C H0)) (fun i => ratTimeDeriv (V i)) =
        ratTimeDeriv (twistedDivS (algebraMap PolyS RatS (Polynomial.C H0)) V) := by
    unfold twistedDivS
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc := TwistedDeRham.commute (5 / 3 : ℚ) (algebraMap PolyS RatS (Polynomial.C H0))
      ratTimeDeriv (ratSpatialDeriv i) (ratTimeDeriv_commute_spatial i) (V i)
    rw [hnab (V i), hnab _] at hc
    exact hc.symm
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih (fun i => ratTimeDeriv (W i)), hstep W]

/-- Embedding `(ℂ[z])[s] →+* (ℂ(z))[s]` used to invoke `TwistedDeRham.Specialization.specialize`. -/
private def toCoreRatPoly : PolyS →+* Polynomial CoreRat :=
  Polynomial.mapRingHom (algebraMap CorePoly CoreRat)

private theorem toCoreRatPoly_injective : Function.Injective toCoreRatPoly :=
  Polynomial.map_injective (algebraMap CorePoly CoreRat) (IsFractionRing.injective CorePoly CoreRat)

private theorem toCoreRatPoly_spatial (i : Fin 4) (p : PolyS) :
    coefficientPolynomialDerivation (coreRatDeriv i) (toCoreRatPoly p) =
      toCoreRatPoly (polySpatialDeriv i p) := by
  ext n
  rw [toCoreRatPoly, Polynomial.coe_mapRingHom, Polynomial.coeff_map, polySpatialDeriv_coeff,
    ← coreRatDeriv_algebraMap]
  change coreRatDeriv i ((Polynomial.map (algebraMap CorePoly CoreRat) p).coeff n) = _
  rw [Polynomial.coeff_map]

/-! ### Part 2: Clearing a rational core solution & unconditional specialization to `H_0` -/

/-- Clear a common denominator in `CorePoly` from a solution `W : Fin 4 → CoreRat` of
`twistedDivCore (algebraMap H0) W = algebraMap A`. -/
theorem clear_coreRat_solution {H0 A : CorePoly} (hH0 : H0 ≠ 0)
    (W : Fin 4 → CoreRat)
    (hW : twistedDivCore (algebraMap CorePoly CoreRat H0) W = algebraMap CorePoly CoreRat A) :
    ∃ (G0 : CorePoly) (M0 : Fin 4 → CorePoly), G0 ≠ 0 ∧
      3 * H0 * (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) -
        5 * G0 * HodgeTestbed.directional H0 M0 = 3 * H0 * G0 ^ 2 * A := by
  have hrep (i : Fin 4) : ∃ a b : CorePoly, b ≠ 0 ∧
      W i = algebraMap CorePoly CoreRat a / algebraMap CorePoly CoreRat b := by
    obtain ⟨a, b, hb, heq⟩ := IsFractionRing.div_surjective CorePoly (W i)
    exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, heq.symm⟩
  choose a b hb hWeq using hrep
  let G0 : CorePoly := b 0 * b 1 * b 2 * b 3
  have hG0_ne : G0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hb 0) (hb 1)) (hb 2)) (hb 3)
  let M0 : Fin 4 → CorePoly := fun i =>
    match i with
    | 0 => a 0 * (b 1 * b 2 * b 3)
    | 1 => a 1 * (b 0 * b 2 * b 3)
    | 2 => a 2 * (b 0 * b 1 * b 3)
    | 3 => a 3 * (b 0 * b 1 * b 2)
  have hW_common (i : Fin 4) : W i =
      algebraMap CorePoly CoreRat (M0 i) / algebraMap CorePoly CoreRat G0 := by
    have hb_map (j : Fin 4) : algebraMap CorePoly CoreRat (b j) ≠ 0 := algebraMap_core_ne_zero (hb j)
    match i with
    | 0 =>
      rw [hWeq 0]
      change _ = algebraMap CorePoly CoreRat (a 0 * (b 1 * b 2 * b 3)) /
        algebraMap CorePoly CoreRat (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_0 (algebraMap CorePoly CoreRat (a 0))
        (algebraMap CorePoly CoreRat (b 0)) (algebraMap CorePoly CoreRat (b 1))
        (algebraMap CorePoly CoreRat (b 2)) (algebraMap CorePoly CoreRat (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
    | 1 =>
      rw [hWeq 1]
      change _ = algebraMap CorePoly CoreRat (a 1 * (b 0 * b 2 * b 3)) /
        algebraMap CorePoly CoreRat (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_1 (algebraMap CorePoly CoreRat (a 1))
        (algebraMap CorePoly CoreRat (b 0)) (algebraMap CorePoly CoreRat (b 1))
        (algebraMap CorePoly CoreRat (b 2)) (algebraMap CorePoly CoreRat (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
    | 2 =>
      rw [hWeq 2]
      change _ = algebraMap CorePoly CoreRat (a 2 * (b 0 * b 1 * b 3)) /
        algebraMap CorePoly CoreRat (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_2 (algebraMap CorePoly CoreRat (a 2))
        (algebraMap CorePoly CoreRat (b 0)) (algebraMap CorePoly CoreRat (b 1))
        (algebraMap CorePoly CoreRat (b 2)) (algebraMap CorePoly CoreRat (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
    | 3 =>
      rw [hWeq 3]
      change _ = algebraMap CorePoly CoreRat (a 3 * (b 0 * b 1 * b 2)) /
        algebraMap CorePoly CoreRat (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_3 (algebraMap CorePoly CoreRat (a 3))
        (algebraMap CorePoly CoreRat (b 0)) (algebraMap CorePoly CoreRat (b 1))
        (algebraMap CorePoly CoreRat (b 2)) (algebraMap CorePoly CoreRat (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
  refine ⟨G0, M0, hG0_ne, ?_⟩
  apply IsFractionRing.injective CorePoly CoreRat
  have hG0_rat := algebraMap_core_ne_zero hG0_ne
  have hH0_rat := algebraMap_core_ne_zero hH0
  have hdiv_i (i : Fin 4) : coreRatDeriv i (W i) =
      (algebraMap CorePoly CoreRat (pderiv i (M0 i)) * algebraMap CorePoly CoreRat G0 -
        algebraMap CorePoly CoreRat (M0 i) * algebraMap CorePoly CoreRat (pderiv i G0)) /
        algebraMap CorePoly CoreRat G0 ^ 2 := by
    rw [hW_common i, fieldDeriv_div (coreRatDeriv i) _ _ hG0_rat,
      coreRatDeriv_algebraMap, coreRatDeriv_algebraMap]
  unfold twistedDivCore at hW
  rw [sum_op_five_thirds] at hW
  simp only [hdiv_i] at hW
  simp only [hW_common, coreRatDeriv_algebraMap] at hW
  have hsum_div :
      (∑ i : Fin 4, (algebraMap CorePoly CoreRat (pderiv i (M0 i)) * algebraMap CorePoly CoreRat G0 -
          algebraMap CorePoly CoreRat (M0 i) * algebraMap CorePoly CoreRat (pderiv i G0)) /
          algebraMap CorePoly CoreRat G0 ^ 2) =
      algebraMap CorePoly CoreRat (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) /
        algebraMap CorePoly CoreRat G0 ^ 2 := by
    rw [← Finset.sum_div]
    congr 1
    simp only [HodgeTestbed.divergence, HodgeTestbed.directional, map_sub, map_mul, map_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsum_dir :
      (∑ i : Fin 4, algebraMap CorePoly CoreRat (M0 i) / algebraMap CorePoly CoreRat G0 *
          algebraMap CorePoly CoreRat (pderiv i H0)) =
      algebraMap CorePoly CoreRat (HodgeTestbed.directional H0 M0) /
        algebraMap CorePoly CoreRat G0 := by
    have hterm (i : Fin 4) : algebraMap CorePoly CoreRat (M0 i) / algebraMap CorePoly CoreRat G0 *
        algebraMap CorePoly CoreRat (pderiv i H0) =
        algebraMap CorePoly CoreRat (pderiv i H0 * M0 i) / algebraMap CorePoly CoreRat G0 := by
      rw [div_mul_eq_mul_div, ← map_mul, mul_comm (M0 i)]
    simp only [hterm, ← Finset.sum_div, HodgeTestbed.directional, map_sum]
  rw [hsum_div, hsum_dir] at hW
  have hgoal := clear_twisted_div_field _ _ _ _ _ hH0_rat hG0_rat three_ne_zero_coreRat hW
  simpa only [map_sub, map_mul, map_pow, map_ofNat] using hgoal

/-- Switch ring map from `MvPolynomial (Fin 4) (Polynomial ℂ)` to `Polynomial (MvPolynomial (Fin 4) ℂ)`. -/
private def polySwitch : MvPolynomial (Fin 4) (Polynomial ℂ) →+* PolyS :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i))

private theorem polySwitch_C (q : Polynomial ℂ) :
    polySwitch (MvPolynomial.C q) = q.map MvPolynomial.C := by
  simp [polySwitch]

private theorem polySwitch_X (i : Fin 4) :
    polySwitch (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X i) := by
  simp [polySwitch]

private theorem polySwitch_eval (a : ℂ) (p : MvPolynomial (Fin 4) (Polynomial ℂ)) :
    (polySwitch p).eval (MvPolynomial.C a) = MvPolynomial.map (Polynomial.evalRingHom a) p := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    rw [polySwitch_C, MvPolynomial.map_C]
    change (q.map MvPolynomial.C).eval (MvPolynomial.C a) = MvPolynomial.C (q.eval a)
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [Polynomial.map_add, Polynomial.eval_add, map_add, h₁, h₂]
    | monomial n r =>
      simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow]
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, polySwitch_X, Polynomial.eval_mul, Polynomial.eval_C, hp,
      MvPolynomial.map_X]

private theorem polySwitch_pderiv (i : Fin 4) (p : MvPolynomial (Fin 4) (Polynomial ℂ)) :
    polySpatialDeriv i (polySwitch p) = polySwitch (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    rw [polySwitch_C, pderiv_C, map_zero]
    ext n
    rw [polySpatialDeriv_coeff, Polynomial.coeff_map, pderiv_C, Polynomial.coeff_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, polySwitch_X, (polySpatialDeriv i).leibniz, hp, pderiv_mul, map_add, map_mul,
      map_mul, polySwitch_X]
    simp only [smul_eq_mul]
    have hX : polySpatialDeriv i (Polynomial.C (MvPolynomial.X j : CorePoly)) =
        polySwitch (pderiv i (MvPolynomial.X j : MvPolynomial (Fin 4) (Polynomial ℂ))) := by
      rw [polySpatialDeriv_C]
      by_cases h : j = i
      · subst h
        simp [polySwitch]
      · simp [pderiv_X_of_ne h]
    rw [hX]
    ring

/-- Unconditional pole-removal specialization of a cleared polynomial core PDE over `ℂ[t_e][z]`
to any target parameter `t0` with `H_param(t0) ≠ 0`. -/
theorem specialize_cleared_pde {E : Type*} [Fintype E]
    (H_param : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (t0 : E → ℂ) (H0 A : CorePoly)
    (hH0_eq : MvPolynomial.map (MvPolynomial.eval t0) H_param = H0)
    (hH0_ne : H0 ≠ 0)
    (G : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (M : Fin 4 → MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (hG_ne : G ≠ 0)
    (hPDE : 3 * H_param * (G * HodgeTestbed.divergence M - HodgeTestbed.directional G M) -
            5 * G * HodgeTestbed.directional H_param M =
            3 * H_param * G ^ 2 * MvPolynomial.map MvPolynomial.C A) :
    ∃ (G0 : CorePoly) (M0 : Fin 4 → CorePoly), G0 ≠ 0 ∧
      3 * H0 * (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) -
        5 * G0 * HodgeTestbed.directional H0 M0 = 3 * H0 * G0 ^ 2 * A := by
  -- Step 1: Pick a nonzero spatial coefficient of G and a complex point t1 where it is nonzero.
  have hex_α : ∃ α : Fin 4 →₀ ℕ, G.coeff α ≠ 0 := by
    by_contra h
    push Not at h
    exact hG_ne (MvPolynomial.ext G 0 fun α => by simpa using h α)
  obtain ⟨α, hα⟩ := hex_α
  have hex_t1 : ∃ t1 : E → ℂ, MvPolynomial.eval t1 (G.coeff α) ≠ 0 := by
    by_contra h
    push Not at h
    have hz : G.coeff α = 0 := MvPolynomial.funext fun x => by simpa using h x
    exact hα hz
  obtain ⟨t1, ht1⟩ := hex_t1
  -- Step 2: Restrict along the affine line t(s) = t0 + s * (t1 - t0) into PolyS = (ℂ[z])[s].
  let lineHom : MvPolynomial E ℂ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun e => Polynomial.C (t0 e) + Polynomial.C (t1 e - t0 e) * Polynomial.X)
  have hline_eval0 (q : MvPolynomial E ℂ) :
      (lineHom q).eval 0 = MvPolynomial.eval t0 q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [lineHom]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p e hp =>
      rw [map_mul, map_mul, Polynomial.eval_mul, hp]
      simp [lineHom]
  have hline_eval1 (q : MvPolynomial E ℂ) :
      (lineHom q).eval 1 = MvPolynomial.eval t1 q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [lineHom]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p e hp =>
      rw [map_mul, map_mul, Polynomial.eval_mul, hp]
      simp [lineHom]
  let φ : MvPolynomial (Fin 4) (MvPolynomial E ℂ) →+* PolyS :=
    polySwitch.comp (MvPolynomial.map lineHom)
  have hφ_eval0 (p : MvPolynomial (Fin 4) (MvPolynomial E ℂ)) :
      (φ p).coeff 0 = MvPolynomial.map (MvPolynomial.eval t0) p := by
    have h0 : (φ p).coeff 0 = (φ p).eval (MvPolynomial.C 0) := by
      rw [MvPolynomial.C_0, Polynomial.coeff_zero_eq_eval_zero]
    have hcomp0 : (Polynomial.evalRingHom 0).comp lineHom = MvPolynomial.eval t0 := by
      apply RingHom.ext; intro q; exact hline_eval0 q
    rw [h0]
    change (polySwitch (MvPolynomial.map lineHom p)).eval (MvPolynomial.C 0) = _
    rw [polySwitch_eval 0, MvPolynomial.map_map, hcomp0]
  have hφ_eval1 (p : MvPolynomial (Fin 4) (MvPolynomial E ℂ)) :
      (φ p).eval (MvPolynomial.C 1) = MvPolynomial.map (MvPolynomial.eval t1) p := by
    have hcomp1 : (Polynomial.evalRingHom 1).comp lineHom = MvPolynomial.eval t1 := by
      apply RingHom.ext; intro q; exact hline_eval1 q
    change (polySwitch (MvPolynomial.map lineHom p)).eval (MvPolynomial.C 1) = _
    rw [polySwitch_eval 1, MvPolynomial.map_map, hcomp1]
  have hφ_pderiv (i : Fin 4) (p : MvPolynomial (Fin 4) (MvPolynomial E ℂ)) :
      polySpatialDeriv i (φ p) = φ (pderiv i p) := by
    change polySpatialDeriv i (polySwitch (MvPolynomial.map lineHom p)) =
      polySwitch (MvPolynomial.map lineHom (pderiv i p))
    rw [polySwitch_pderiv, MvPolynomial.pderiv_map]
  have hφ_const (P : CorePoly) : φ (MvPolynomial.map MvPolynomial.C P) = Polynomial.C P := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.map_C]
      change polySwitch (MvPolynomial.map lineHom (MvPolynomial.C (MvPolynomial.C c))) = _
      rw [MvPolynomial.map_C, polySwitch_C]
      simp [lineHom]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, hp, MvPolynomial.map_X]
      have hX : φ (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j) := by
        change polySwitch (MvPolynomial.map lineHom (MvPolynomial.X j)) = _
        rw [MvPolynomial.map_X, polySwitch_X]
      rw [hX, map_mul]
  -- Step 3: Transport the cleared PDE on the line into `L = FractionRing CoreRat[X]`
  -- and delegate pole-removal specialization to `TwistedDeRham.Specialization.specialize`.
  let H_s : PolyS := φ H_param
  let G_s : PolyS := φ G
  let M_s : Fin 4 → PolyS := fun i => φ (M i)
  have hHs0 : H_s.coeff 0 = H0 := by rw [hφ_eval0, hH0_eq]
  have hHs0_ne : H_s.coeff 0 ≠ 0 := hHs0 ▸ hH0_ne
  have hHs_ne : H_s ≠ 0 := fun h => hHs0_ne (by simp [h])
  have hGs_ne : G_s ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q : PolyS => (q.eval (MvPolynomial.C 1)).coeff α) h0
    rw [Polynomial.eval_zero, show (0 : CorePoly).coeff α = 0 from rfl,
      hφ_eval1, MvPolynomial.coeff_map] at h1
    exact ht1 h1
  have hPDE_s : 3 * H_s * (G_s * (∑ i : Fin 4, polySpatialDeriv i (M_s i)) -
        (∑ i : Fin 4, polySpatialDeriv i G_s * M_s i)) -
      5 * G_s * (∑ i : Fin 4, polySpatialDeriv i H_s * M_s i) =
      3 * H_s * G_s ^ 2 * Polynomial.C A := by
    have h := congrArg φ hPDE
    simp only [HodgeTestbed.divergence, HodgeTestbed.directional, map_sub, map_mul, map_pow,
      map_sum, map_ofNat, ← hφ_pderiv, hφ_const] at h
    exact h
  let L := FractionRing (Polynomial CoreRat)
  let ψ : PolyS →+* L := (algebraMap (Polynomial CoreRat) L).comp toCoreRatPoly
  have hψ_inj : Function.Injective ψ :=
    (IsFractionRing.injective (Polynomial CoreRat) L).comp toCoreRatPoly_injective
  have hψ_ne {p : PolyS} (hp : p ≠ 0) : ψ p ≠ 0 := fun h => hp (hψ_inj (by simpa using h))
  have hψ_space (i : Fin 4) (p : PolyS) :
      TwistedDeRham.Specialization.space CoreRat L (coreRatDeriv i) (ψ p) =
        ψ (polySpatialDeriv i p) :=
    (extendRingDerivation_apply (P := Polynomial CoreRat) (L := L)
      (coefficientPolynomialDerivation (coreRatDeriv i)) (toCoreRatPoly p)).trans
      (congrArg (algebraMap (Polynomial CoreRat) L) (toCoreRatPoly_spatial i p))
  have : CharZero CoreRat :=
    charZero_of_injective_algebraMap (IsFractionRing.injective CorePoly CoreRat)
  have hH_at : TwistedDeRham.Specialization.At (B := CoreRat) (L := L)
      (ψ H_s) (algebraMap CorePoly CoreRat H0) := by
    have h0 : Polynomial.constantCoeff (toCoreRatPoly H_s) = algebraMap CorePoly CoreRat H0 := by
      rw [Polynomial.constantCoeff_apply, toCoreRatPoly, Polynomial.coe_mapRingHom,
        Polynomial.coeff_map, hHs0]
    rw [← h0]
    exact TwistedDeRham.Specialization.At.polynomial L (toCoreRatPoly H_s)
  have hA_at : TwistedDeRham.Specialization.At (B := CoreRat) (L := L)
      (ψ (Polynomial.C A)) (algebraMap CorePoly CoreRat A) := by
    have h0 : Polynomial.constantCoeff (toCoreRatPoly (Polynomial.C A)) =
        algebraMap CorePoly CoreRat A := by
      rw [Polynomial.constantCoeff_apply, toCoreRatPoly, Polynomial.coe_mapRingHom,
        Polynomial.coeff_map, Polynomial.coeff_C_zero]
    rw [← h0]
    exact TwistedDeRham.Specialization.At.polynomial L (toCoreRatPoly (Polynomial.C A))
  have hExact_s : TwistedDeRham.TwistedExact (5 / 3 : ℚ)
      (fun i => TwistedDeRham.Specialization.space CoreRat L (coreRatDeriv i))
      (ψ H_s) (ψ (Polynomial.C A)) := by
    refine ⟨fun i => ψ (M_s i) / ψ G_s, ?_⟩
    rw [sum_op_five_thirds]
    have hGs_L : ψ G_s ≠ 0 := hψ_ne hGs_ne
    have hHs_L : ψ H_s ≠ 0 := hψ_ne hHs_ne
    have h3_L : (3 : L) ≠ 0 := by
      rw [show (3 : L) = ψ (Polynomial.C 3) by
        rw [show (Polynomial.C (3 : CorePoly) : PolyS) = 3 from map_ofNat Polynomial.C 3, map_ofNat]]
      exact hψ_ne (fun h => three_ne_zero_corePoly (by simpa using congrArg (fun q : PolyS => q.coeff 0) h))
    have hdiv_i (i : Fin 4) :
        TwistedDeRham.Specialization.space CoreRat L (coreRatDeriv i) (ψ (M_s i) / ψ G_s) =
        (ψ (polySpatialDeriv i (M_s i)) * ψ G_s - ψ (M_s i) * ψ (polySpatialDeriv i G_s)) /
          ψ G_s ^ 2 := by
      rw [fieldDeriv_div _ _ _ hGs_L, hψ_space, hψ_space]
    simp only [hdiv_i, hψ_space]
    have hsum1 :
        (∑ i : Fin 4,
          (ψ (polySpatialDeriv i (M_s i)) * ψ G_s - ψ (M_s i) * ψ (polySpatialDeriv i G_s)) /
            ψ G_s ^ 2) =
        ψ (G_s * (∑ i : Fin 4, polySpatialDeriv i (M_s i)) -
            (∑ i : Fin 4, polySpatialDeriv i G_s * M_s i)) / ψ G_s ^ 2 := by
      rw [← Finset.sum_div]
      congr 1
      simp only [map_sub, map_mul, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hsum2 :
        (∑ i : Fin 4, ψ (M_s i) / ψ G_s * ψ (polySpatialDeriv i H_s)) =
        ψ (∑ i : Fin 4, polySpatialDeriv i H_s * M_s i) / ψ G_s := by
      have ht (i : Fin 4) : ψ (M_s i) / ψ G_s * ψ (polySpatialDeriv i H_s) =
          ψ (polySpatialDeriv i H_s * M_s i) / ψ G_s := by
        rw [div_mul_eq_mul_div, ← map_mul, mul_comm (M_s i)]
      simp only [ht, ← Finset.sum_div, map_sum]
    rw [hsum1, hsum2]
    have hc : 3 * ψ H_s *
          ψ (G_s * (∑ i : Fin 4, polySpatialDeriv i (M_s i)) -
            (∑ i : Fin 4, polySpatialDeriv i G_s * M_s i)) -
        5 * ψ G_s * ψ (∑ i : Fin 4, polySpatialDeriv i H_s * M_s i) =
        3 * ψ H_s * ψ G_s ^ 2 * ψ (Polynomial.C A) := by
      have h0 := congrArg ψ hPDE_s
      simpa only [map_sub, map_mul, map_pow, map_ofNat] using h0
    exact twisted_div_of_cleared_field _ _ _ _ _ hHs_L hGs_L h3_L hc
  obtain ⟨W_spec, hW_spec⟩ := TwistedDeRham.Specialization.specialize (B := CoreRat) (L := L)
    (α := 5 / 3) (D := coreRatDeriv) hH_at (algebraMap_core_ne_zero hH0_ne) hA_at hExact_s
  exact clear_coreRat_solution hH0_ne W_spec hW_spec

/-! ### Part 3: Algebraic homogenization to degree 7 via skew-homogeneity -/

/-- A polynomial `q(u) ∈ (ℂ[z])[u]` is skew-homogeneous of weight `w` if its `u^n`-coefficient
is homogeneous of degree `w + n` in `z`. -/
def SkewHomogeneous (q : PolyS) (w : ℕ) : Prop :=
  ∀ n : ℕ, (q.coeff n).IsHomogeneous (w + n)

theorem skewHomogeneous_sub {p q : PolyS} {w : ℕ}
    (hp : SkewHomogeneous p w) (hq : SkewHomogeneous q w) :
    SkewHomogeneous (p - q) w := fun n => by
  rw [Polynomial.coeff_sub]
  exact (hp n).sub (hq n)

theorem skewHomogeneous_natCast_mul {q : PolyS} {w : ℕ} (k : ℕ)
    (hq : SkewHomogeneous q w) : SkewHomogeneous ((k : PolyS) * q) w := fun n => by
  have hk : (k : PolyS) = Polynomial.C (k : CorePoly) := by simp
  rw [hk, Polynomial.coeff_C_mul]
  have hck : (k : CorePoly) = MvPolynomial.C (k : ℂ) := (map_natCast MvPolynomial.C k).symm
  rw [hck]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (k : ℂ)).mul (hq n)

theorem skewHomogeneous_mul {p q : PolyS} {w₁ w₂ : ℕ}
    (hp : SkewHomogeneous p w₁) (hq : SkewHomogeneous q w₂) :
    SkewHomogeneous (p * q) (w₁ + w₂) := fun n => by
  rw [Polynomial.coeff_mul]
  apply MvPolynomial.IsHomogeneous.sum
  intro x hx
  have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
  have hmul := (hp x.1).mul (hq x.2)
  have hdeg : (w₁ + x.1) + (w₂ + x.2) = (w₁ + w₂) + n := by omega
  rwa [hdeg] at hmul

theorem skewHomogeneous_derivative {q : PolyS} {w : ℕ}
    (hq : SkewHomogeneous q w) : SkewHomogeneous q.derivative (w + 1) := fun n => by
  rw [Polynomial.coeff_derivative]
  have hdeg : w + (n + 1) = (w + 1) + n := by omega
  have h1 : (q.coeff (n + 1)).IsHomogeneous ((w + 1) + n) := hdeg ▸ hq (n + 1)
  have hck : ((n : CorePoly) + 1) = MvPolynomial.C ((n : ℂ) + 1) := by
    rw [map_add, map_natCast, map_one]
  rw [mul_comm, hck]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) ((n : ℂ) + 1)).mul h1

/-- Scaling ring homomorphism `z_i ↦ u * z_i` from `CorePoly` to `PolyS = (ℂ[z])[u]`. -/
def scaleMap : CorePoly →+* PolyS :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X)

private theorem scaleMap_eval_one (p : CorePoly) : (scaleMap p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [scaleMap]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, show scaleMap (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j) * Polynomial.X by
      simp [scaleMap], Polynomial.eval_mul, hp]
    simp

theorem scaleMap_coeff (p : CorePoly) (n : ℕ) :
    (scaleMap p).coeff n = MvPolynomial.homogeneousComponent n p := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C c =>
    rw [show scaleMap (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) by simp [scaleMap]]
    by_cases hn : n = 0
    · subst hn
      simp
    · simp only [Polynomial.coeff_C, hn, ↓reduceIte]
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_homogeneousComponent, show (0 : CorePoly).coeff d = 0 from rfl]
      by_cases hd : d.degree = n
      · have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd; exact hn hd.symm
        simp [hd, MvPolynomial.coeff_C, hd0.symm]
      · simp [hd]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, show scaleMap (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X i) * Polynomial.X by
      simp [scaleMap], ← mul_assoc]
    cases n with
    | zero =>
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero]
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_homogeneousComponent, show (0 : CorePoly).coeff d = 0 from rfl]
      by_cases hd : d.degree = 0
      · simp only [hd, ↓reduceIte]
        have hd0 : d = 0 := by
          ext j
          simp only [Finsupp.zero_apply]
          by_cases hj : j ∈ d.support
          · have hsum : ∑ i ∈ d.support, d i = 0 := hd
            have hle : d j ≤ ∑ i ∈ d.support, d i :=
              Finset.single_le_sum (f := fun k => d k) (fun _ _ => Nat.zero_le _) hj
            omega
          · exact Finsupp.notMem_support_iff.mp hj
        subst hd0
        simp [MvPolynomial.coeff_mul_X']
      · simp [hd]
    | succ m =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hp]
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hi : i ∈ d.support
      · have hle : Finsupp.single i 1 ≤ d :=
          Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        have hd_eq : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
        have hdeg : ((d - Finsupp.single i 1) + Finsupp.single i 1).degree =
            (d - Finsupp.single i 1).degree + 1 := by
          change ((d - Finsupp.single i 1) + Finsupp.single i 1).sum (fun _ k => k) =
            (d - Finsupp.single i 1).sum (fun _ k => k) + 1
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        rw [hd_eq, MvPolynomial.coeff_mul_X, MvPolynomial.coeff_mul_X,
          MvPolynomial.coeff_homogeneousComponent]
        simp only [hdeg, Nat.add_right_cancel_iff]
      · have h0 : d i = 0 := Finsupp.notMem_support_iff.mp hi
        have hmul0 (q : CorePoly) : (q * MvPolynomial.X i).coeff d = 0 := by
          rw [MvPolynomial.coeff_mul_X']
          simp [h0]
        rw [hmul0, hmul0]
        split_ifs <;> rfl

theorem skewHomogeneous_scaleMap (p : CorePoly) : SkewHomogeneous (scaleMap p) 0 := fun n => by
  rw [scaleMap_coeff, zero_add]
  exact MvPolynomial.homogeneousComponent_isHomogeneous n p

theorem scaleMap_of_isHomogeneous {p : CorePoly} {k : ℕ} (hp : p.IsHomogeneous k) :
    scaleMap p = Polynomial.X ^ k * Polynomial.C p := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext; intro n
  change (scaleMap p).coeff n = (Polynomial.X ^ k * Polynomial.C p).coeff n
  rw [scaleMap_coeff, Polynomial.coeff_X_pow_mul']
  by_cases hn : k ≤ n
  · simp only [hn, ↓reduceIte, Polynomial.coeff_C]
    by_cases heq : n - k = 0
    · have hnk : n = k := by omega
      subst hnk
      simp [MvPolynomial.homogeneousComponent_eq_self hp]
    · simp only [heq, ↓reduceIte]
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_homogeneousComponent, show (0 : CorePoly).coeff d = 0 from rfl]
      split_ifs with hd
      · by_contra hne
        have hdk := hp hne
        rw [Finsupp.degree_eq_weight_one] at hd
        have : n = k := hd.symm.trans hdk
        exact heq (by omega)
      · rfl
  · simp only [hn, ↓reduceIte]
    apply MvPolynomial.ext; intro d
    rw [MvPolynomial.coeff_homogeneousComponent, show (0 : CorePoly).coeff d = 0 from rfl]
    split_ifs with hd
    · by_contra hne
      have hdk := hp hne
      rw [Finsupp.degree_eq_weight_one] at hd
      have : n = k := hd.symm.trans hdk
      omega
    · rfl

theorem scaleMap_pderiv (i : Fin 4) (p : CorePoly) :
    polySpatialDeriv i (scaleMap p) = Polynomial.X * scaleMap (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : scaleMap (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by simp [scaleMap]
    rw [hC, pderiv_C, map_zero, mul_zero, polySpatialDeriv_C, pderiv_C, map_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add]
  | mul_X p j hp =>
    have hX : scaleMap (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j) * Polynomial.X := by
      simp [scaleMap]
    rw [scaleMap.map_mul, hX, (polySpatialDeriv i).leibniz, hp, pderiv_mul, map_add,
      scaleMap.map_mul, scaleMap.map_mul, hX]
    simp only [smul_eq_mul]
    have hdpX : polySpatialDeriv i (Polynomial.C (MvPolynomial.X j : CorePoly) * Polynomial.X) =
        Polynomial.X * scaleMap (pderiv i (MvPolynomial.X j : CorePoly)) := by
      rw [(polySpatialDeriv i).leibniz, polySpatialDeriv_X, polySpatialDeriv_C]
      simp only [smul_eq_mul, mul_zero, zero_add]
      by_cases h : j = i
      · subst h
        simp only [pderiv_X_self, map_one, mul_comm]
      · simp [pderiv_X_of_ne h]
    rw [hdpX]
    ring

/-- Polynomial numerator recursion for `∂_u^k(M / G_tilde) = P_k / G_tilde^(k + 1)`. -/
def homogRec (G_tilde M_u : PolyS) : ℕ → PolyS
  | 0 => M_u
  | k + 1 => G_tilde * (homogRec G_tilde M_u k).derivative -
      ((k + 1 : ℕ) : PolyS) * homogRec G_tilde M_u k * G_tilde.derivative

theorem skewHomogeneous_homogRec {G_tilde M_u : PolyS} {d : ℕ}
    (hG : SkewHomogeneous G_tilde d) (hM : SkewHomogeneous M_u 0) (k : ℕ) :
    SkewHomogeneous (homogRec G_tilde M_u k) (k * (d + 1)) := by
  induction k with
  | zero => simpa [homogRec] using hM
  | succ k ih =>
    unfold homogRec
    have h1 : SkewHomogeneous (G_tilde * (homogRec G_tilde M_u k).derivative) ((k + 1) * (d + 1)) := by
      have hm := skewHomogeneous_mul hG (skewHomogeneous_derivative ih)
      have hdeg : d + (k * (d + 1) + 1) = (k + 1) * (d + 1) := by ring
      rwa [hdeg] at hm
    have h2 : SkewHomogeneous (((k + 1 : ℕ) : PolyS) * homogRec G_tilde M_u k * G_tilde.derivative)
        ((k + 1) * (d + 1)) := by
      have hm := skewHomogeneous_mul (skewHomogeneous_natCast_mul (k + 1) ih)
        (skewHomogeneous_derivative hG)
      have hdeg : k * (d + 1) + (d + 1) = (k + 1) * (d + 1) := by ring
      rwa [hdeg] at hm
    exact skewHomogeneous_sub h1 h2

theorem iterate_ratTimeDeriv_div (G_tilde M_u : PolyS) (hGt_ne : G_tilde ≠ 0) (k : ℕ) :
    ratTimeDeriv^[k] (algebraMap PolyS RatS M_u / algebraMap PolyS RatS G_tilde) =
      algebraMap PolyS RatS (homogRec G_tilde M_u k) / algebraMap PolyS RatS (G_tilde ^ (k + 1)) := by
  have hGt_rat : algebraMap PolyS RatS G_tilde ≠ 0 := fun h =>
    hGt_ne (IsFractionRing.injective PolyS RatS (by simpa using h))
  induction k with
  | zero => simp [homogRec]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      fieldDeriv_div ratTimeDeriv _ _ (by rw [map_pow]; exact pow_ne_zero (k + 1) hGt_rat),
      ratTimeDeriv_algebraMap, ratTimeDeriv_algebraMap]
    simp only [Polynomial.derivative_pow, homogRec, map_sub, map_mul, map_pow, map_natCast]
    exact homogRec_step_field (algebraMap PolyS RatS G_tilde)
      (algebraMap PolyS RatS G_tilde.derivative)
      (algebraMap PolyS RatS (homogRec G_tilde M_u k))
      (algebraMap PolyS RatS (homogRec G_tilde M_u k).derivative) k hGt_rat

/-- Algebraic homogenization of any rational core solution for `(H0, A)` (both homogeneous of
degree 6, `H0 ≠ 0`) to a homogeneous degree-7 polynomial core certificate `(G_hom, M_hom)`. -/
theorem homogenize_core_pde {H0 A : CorePoly}
    (hH0_ne : H0 ≠ 0) (hH0_hom : H0.IsHomogeneous 6) (hA_hom : A.IsHomogeneous 6)
    {G0 : CorePoly} {M0 : Fin 4 → CorePoly} (hG0_ne : G0 ≠ 0)
    (hPDE : 3 * H0 * (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) -
            5 * G0 * HodgeTestbed.directional H0 M0 = 3 * H0 * G0 ^ 2 * A) :
    ∃ (k : ℕ) (G_hom : CorePoly) (M_hom : Fin 4 → CorePoly),
      G_hom ≠ 0 ∧ G_hom.IsHomogeneous k ∧ (∀ r, (M_hom r).IsHomogeneous (k + 7)) ∧
      3 * H0 * (G_hom * HodgeTestbed.divergence M_hom - HodgeTestbed.directional G_hom M_hom) -
        5 * G_hom * HodgeTestbed.directional H0 M_hom = 3 * H0 * G_hom ^ 2 * A := by
  let G_u : PolyS := scaleMap G0
  let M_u : Fin 4 → PolyS := fun i => scaleMap (M0 i)
  have hGu_ne : G_u ≠ 0 := by
    intro h0
    have hev := scaleMap_eval_one G0
    rw [show scaleMap G0 = G_u from rfl, h0, Polynomial.eval_zero] at hev
    exact hG0_ne hev.symm
  let d : ℕ := G_u.natTrailingDegree
  have hdvd : Polynomial.X ^ d ∣ G_u :=
    Polynomial.X_pow_dvd_iff.mpr fun j hj => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj
  obtain ⟨G_tilde, hGu_eq⟩ := hdvd
  have hGt0_ne : G_tilde.coeff 0 ≠ 0 := by
    have hm : G_u.coeff d ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hGu_ne
    have hc : (Polynomial.X ^ d * G_tilde).coeff d = G_tilde.coeff 0 := by
      simpa using Polynomial.coeff_X_pow_mul G_tilde d 0
    rwa [hGu_eq, hc] at hm
  have hGt_ne : G_tilde ≠ 0 := fun h => hGt0_ne (by simp [h])
  have hGt_skew : SkewHomogeneous G_tilde d := fun n => by
    have hc : G_tilde.coeff n = G_u.coeff (d + n) := by
      rw [hGu_eq, add_comm d n, Polynomial.coeff_X_pow_mul]
    rw [hc]
    simpa [G_u] using skewHomogeneous_scaleMap G0 (d + n)
  -- Apply scaleMap to hPDE and cancel u^(d + 6) after multiplying by u.
  have hPDE_u : 3 * Polynomial.C H0 * (G_tilde * (∑ i : Fin 4, polySpatialDeriv i (M_u i)) -
        (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_u i)) -
      5 * G_tilde * (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * M_u i) =
      3 * Polynomial.C H0 * G_tilde ^ 2 * (Polynomial.X ^ (d + 7) * Polynomial.C A) := by
    have hs := congrArg scaleMap hPDE
    simp only [HodgeTestbed.divergence, HodgeTestbed.directional, map_sub, map_mul, map_pow,
      map_sum, map_ofNat] at hs
    have hscH : scaleMap H0 = Polynomial.X ^ 6 * Polynomial.C H0 := scaleMap_of_isHomogeneous hH0_hom
    have hscA : scaleMap A = Polynomial.X ^ 6 * Polynomial.C A := scaleMap_of_isHomogeneous hA_hom
    have hdp_H (i : Fin 4) :
        Polynomial.X ^ 6 * polySpatialDeriv i (Polynomial.C H0) =
          Polynomial.X * scaleMap (pderiv i H0) := by
      rw [← scaleMap_pderiv i H0, hscH, (polySpatialDeriv i).leibniz, polySpatialDeriv_X_pow i 6]
      simp only [smul_eq_mul, mul_zero, add_zero]
    have hdp_Gt (i : Fin 4) :
        Polynomial.X ^ d * polySpatialDeriv i G_tilde = Polynomial.X * scaleMap (pderiv i G0) := by
      rw [← scaleMap_pderiv i G0, show scaleMap G0 = G_u from rfl, hGu_eq,
        (polySpatialDeriv i).leibniz, polySpatialDeriv_X_pow i d]
      simp only [smul_eq_mul, mul_zero, add_zero]
    have hdp_M (i : Fin 4) :
        polySpatialDeriv i (M_u i) = Polynomial.X * scaleMap (pderiv i (M0 i)) :=
      scaleMap_pderiv i (M0 i)
    have hsX : Polynomial.X * (3 * scaleMap H0 * (G_u * (∑ i : Fin 4, scaleMap (pderiv i (M0 i))) -
          (∑ i : Fin 4, scaleMap (pderiv i G0) * M_u i)) -
        5 * G_u * (∑ i : Fin 4, scaleMap (pderiv i H0) * M_u i)) =
        Polynomial.X * (3 * scaleMap H0 * G_u ^ 2 * scaleMap A) := congrArg (Polynomial.X * ·) hs
    have hsum1 : Polynomial.X * (∑ i : Fin 4, scaleMap (pderiv i (M0 i))) =
        ∑ i : Fin 4, polySpatialDeriv i (M_u i) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; exact (hdp_M i).symm
    have hsum2 : Polynomial.X * (∑ i : Fin 4, scaleMap (pderiv i G0) * M_u i) =
        Polynomial.X ^ d * (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_u i) := by
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [← mul_assoc, ← hdp_Gt i]; ring
    have hsum3 : Polynomial.X * (∑ i : Fin 4, scaleMap (pderiv i H0) * M_u i) =
        Polynomial.X ^ 6 * (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * M_u i) := by
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [← mul_assoc, ← hdp_H i]; ring
    apply mul_left_cancel₀ (pow_ne_zero (d + 6) (Polynomial.X_ne_zero : (Polynomial.X : PolyS) ≠ 0))
    have hrew_lhs : Polynomial.X * (3 * scaleMap H0 * (G_u * (∑ i : Fin 4, scaleMap (pderiv i (M0 i))) -
          (∑ i : Fin 4, scaleMap (pderiv i G0) * M_u i)) -
        5 * G_u * (∑ i : Fin 4, scaleMap (pderiv i H0) * M_u i)) =
        Polynomial.X ^ (d + 6) * (3 * Polynomial.C H0 * (G_tilde * (∑ i : Fin 4, polySpatialDeriv i (M_u i)) -
          (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_u i)) -
        5 * G_tilde * (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * M_u i)) := by
      have hsub2 : Polynomial.X * (3 * scaleMap H0 * (G_u * (∑ i : Fin 4, scaleMap (pderiv i (M0 i))) -
            (∑ i : Fin 4, scaleMap (pderiv i G0) * M_u i)) -
          5 * G_u * (∑ i : Fin 4, scaleMap (pderiv i H0) * M_u i)) =
          3 * scaleMap H0 * (G_u * (Polynomial.X * (∑ i : Fin 4, scaleMap (pderiv i (M0 i)))) -
            Polynomial.X * (∑ i : Fin 4, scaleMap (pderiv i G0) * M_u i)) -
          5 * G_u * (Polynomial.X * (∑ i : Fin 4, scaleMap (pderiv i H0) * M_u i)) := by ring
      rw [hsub2, hsum1, hsum2, hsum3, hscH, hGu_eq, pow_add]
      ring
    have hrew_rhs : Polynomial.X * (3 * scaleMap H0 * G_u ^ 2 * scaleMap A) =
        Polynomial.X ^ (d + 6) * (3 * Polynomial.C H0 * G_tilde ^ 2 *
          (Polynomial.X ^ (d + 7) * Polynomial.C A)) := by
      rw [hscH, hscA, hGu_eq]
      have hexp : (Polynomial.X : PolyS) * Polynomial.X ^ 6 * (Polynomial.X ^ d) ^ 2 * Polynomial.X ^ 6 =
          Polynomial.X ^ (d + 6) * Polynomial.X ^ (d + 7) := by
        rw [← pow_mul, ← pow_succ', ← pow_add, ← pow_add, ← pow_add]
        congr 1; omega
      linear_combination (3 * Polynomial.C H0 * G_tilde ^ 2 * Polynomial.C A) * hexp
    rw [← hrew_lhs, ← hrew_rhs]
    exact hsX
  have hH0_rat : algebraMap PolyS RatS (Polynomial.C H0) ≠ 0 := fun h =>
    hH0_ne (Polynomial.C_injective (IsFractionRing.injective PolyS RatS (by simpa using h)))
  have hGt_rat := algebraMap_polyS_ne_zero hGt0_ne
  let W_u : Fin 4 → RatS := fun i => algebraMap PolyS RatS (M_u i) / algebraMap PolyS RatS G_tilde
  have hDH_Wu : twistedDivS (algebraMap PolyS RatS (Polynomial.C H0)) W_u =
      algebraMap PolyS RatS (Polynomial.X ^ (d + 7) * Polynomial.C A) := by
    unfold twistedDivS
    rw [sum_op_five_thirds]
    have hdiv_i (i : Fin 4) : ratSpatialDeriv i (W_u i) =
        (algebraMap PolyS RatS (polySpatialDeriv i (M_u i)) * algebraMap PolyS RatS G_tilde -
          algebraMap PolyS RatS (M_u i) * algebraMap PolyS RatS (polySpatialDeriv i G_tilde)) /
          algebraMap PolyS RatS G_tilde ^ 2 := by
      rw [fieldDeriv_div (ratSpatialDeriv i) _ _ hGt_rat,
        ratSpatialDeriv_algebraMap, ratSpatialDeriv_algebraMap]
    simp only [hdiv_i]
    simp only [ratSpatialDeriv_algebraMap, W_u]
    have hsum1 :
        (∑ i : Fin 4,
          (algebraMap PolyS RatS (polySpatialDeriv i (M_u i)) * algebraMap PolyS RatS G_tilde -
            algebraMap PolyS RatS (M_u i) * algebraMap PolyS RatS (polySpatialDeriv i G_tilde)) /
            algebraMap PolyS RatS G_tilde ^ 2) =
        algebraMap PolyS RatS (G_tilde * (∑ i : Fin 4, polySpatialDeriv i (M_u i)) -
            (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_u i)) /
          algebraMap PolyS RatS G_tilde ^ 2 := by
      rw [← Finset.sum_div]; congr 1
      simp only [map_sub, map_mul, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hsum2 :
        (∑ i : Fin 4, algebraMap PolyS RatS (M_u i) / algebraMap PolyS RatS G_tilde *
            algebraMap PolyS RatS (polySpatialDeriv i (Polynomial.C H0))) =
        algebraMap PolyS RatS (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * M_u i) /
          algebraMap PolyS RatS G_tilde := by
      have ht (i : Fin 4) : algebraMap PolyS RatS (M_u i) / algebraMap PolyS RatS G_tilde *
          algebraMap PolyS RatS (polySpatialDeriv i (Polynomial.C H0)) =
          algebraMap PolyS RatS (polySpatialDeriv i (Polynomial.C H0) * M_u i) /
            algebraMap PolyS RatS G_tilde := by
        rw [div_mul_eq_mul_div, ← map_mul, mul_comm (M_u i)]
      simp only [ht, ← Finset.sum_div, map_sum]
    rw [hsum1, hsum2]
    have hc : 3 * algebraMap PolyS RatS (Polynomial.C H0) *
          algebraMap PolyS RatS (G_tilde * (∑ i : Fin 4, polySpatialDeriv i (M_u i)) -
            (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_u i)) -
        5 * algebraMap PolyS RatS G_tilde *
          algebraMap PolyS RatS (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * M_u i) =
        3 * algebraMap PolyS RatS (Polynomial.C H0) * algebraMap PolyS RatS G_tilde ^ 2 *
          algebraMap PolyS RatS (Polynomial.X ^ (d + 7) * Polynomial.C A) := by
      have h0 := congrArg (algebraMap PolyS RatS) hPDE_u
      simpa only [map_sub, map_mul, map_pow, map_ofNat] using h0
    exact twisted_div_of_cleared_field _ _ _ _ _ hH0_rat hGt_rat three_ne_zero_ratS hc
  have hiter_rhs (n : ℕ) :
      ratTimeDeriv^[n] (algebraMap PolyS RatS (Polynomial.X ^ n * Polynomial.C A)) =
        (n.factorial : RatS) * algebraMap PolyS RatS (Polynomial.C A) := by
    have hgen : ∀ k ≤ n,
        ratTimeDeriv^[k] (algebraMap PolyS RatS (Polynomial.X ^ n * Polynomial.C A)) =
          (n.descFactorial k : RatS) * algebraMap PolyS RatS (Polynomial.X ^ (n - k) * Polynomial.C A) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk),
          @Derivation.leibniz ℤ RatS RatS _ _ _ (Ring.toIntAlgebra RatS) _ _ ratTimeDeriv]
        have hd_const : ratTimeDeriv (n.descFactorial k : RatS) = 0 :=
          deriv_natCast_zero ratTimeDeriv (n.descFactorial k)
        rw [hd_const, ratTimeDeriv_algebraMap, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
          Polynomial.derivative_C, mul_zero, add_zero]
        simp only [smul_eq_mul, mul_zero, add_zero, map_mul, map_natCast, map_pow]
        have hsub : n - k - 1 = n - (k + 1) := by omega
        have hdesc : (n.descFactorial (k + 1) : RatS) =
            (n.descFactorial k : RatS) * ((n - k : ℕ) : RatS) := by
          rw [Nat.descFactorial_succ]; push_cast; ring
        rw [hsub, hdesc]; ring
    simpa [Nat.descFactorial_self] using hgen n (le_refl n)
  let N_rec : Fin 4 → PolyS := fun i => homogRec G_tilde (M_u i) (d + 7)
  let G_pow : PolyS := G_tilde ^ (d + 8)
  have hGpow_ne : G_pow ≠ 0 := pow_ne_zero (d + 8) hGt_ne
  have hDH_rec : twistedDivS (algebraMap PolyS RatS (Polynomial.C H0))
      (fun i => algebraMap PolyS RatS (N_rec i) / algebraMap PolyS RatS G_pow) =
      (((d + 7).factorial : ℕ) : RatS) * algebraMap PolyS RatS (Polynomial.C A) := by
    have hcomm := twistedDivS_iterate_ratTimeDeriv_C H0 (d + 7) W_u
    rw [hDH_Wu, hiter_rhs (d + 7)] at hcomm
    rw [← hcomm]
    congr 1
    funext i
    exact (iterate_ratTimeDeriv_div G_tilde (M_u i) hGt_ne (d + 7)).symm
  have hPDE_rec :
      3 * Polynomial.C H0 * (G_pow * (∑ i : Fin 4, polySpatialDeriv i (N_rec i)) -
        (∑ i : Fin 4, polySpatialDeriv i G_pow * N_rec i)) -
      5 * G_pow * (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * N_rec i) =
      3 * Polynomial.C H0 * G_pow ^ 2 * (((d + 7).factorial : PolyS) * Polynomial.C A) := by
    apply IsFractionRing.injective PolyS RatS
    have hGp_rat : algebraMap PolyS RatS G_pow ≠ 0 := fun h =>
      hGpow_ne (IsFractionRing.injective PolyS RatS (by simpa using h))
    unfold twistedDivS at hDH_rec
    rw [sum_op_five_thirds] at hDH_rec
    have hdiv_i (i : Fin 4) :
        ratSpatialDeriv i (algebraMap PolyS RatS (N_rec i) / algebraMap PolyS RatS G_pow) =
        (algebraMap PolyS RatS (polySpatialDeriv i (N_rec i)) * algebraMap PolyS RatS G_pow -
          algebraMap PolyS RatS (N_rec i) * algebraMap PolyS RatS (polySpatialDeriv i G_pow)) /
          algebraMap PolyS RatS G_pow ^ 2 := by
      rw [fieldDeriv_div (ratSpatialDeriv i) _ _ hGp_rat,
        ratSpatialDeriv_algebraMap, ratSpatialDeriv_algebraMap]
    simp only [hdiv_i] at hDH_rec
    simp only [ratSpatialDeriv_algebraMap] at hDH_rec
    have hsum1 :
        (∑ i : Fin 4,
          (algebraMap PolyS RatS (polySpatialDeriv i (N_rec i)) * algebraMap PolyS RatS G_pow -
            algebraMap PolyS RatS (N_rec i) * algebraMap PolyS RatS (polySpatialDeriv i G_pow)) /
            algebraMap PolyS RatS G_pow ^ 2) =
        algebraMap PolyS RatS (G_pow * (∑ i : Fin 4, polySpatialDeriv i (N_rec i)) -
            (∑ i : Fin 4, polySpatialDeriv i G_pow * N_rec i)) /
          algebraMap PolyS RatS G_pow ^ 2 := by
      rw [← Finset.sum_div]; congr 1
      simp only [map_sub, map_mul, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hsum2 :
        (∑ i : Fin 4, algebraMap PolyS RatS (N_rec i) / algebraMap PolyS RatS G_pow *
            algebraMap PolyS RatS (polySpatialDeriv i (Polynomial.C H0))) =
        algebraMap PolyS RatS (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * N_rec i) /
          algebraMap PolyS RatS G_pow := by
      have ht (i : Fin 4) : algebraMap PolyS RatS (N_rec i) / algebraMap PolyS RatS G_pow *
          algebraMap PolyS RatS (polySpatialDeriv i (Polynomial.C H0)) =
          algebraMap PolyS RatS (polySpatialDeriv i (Polynomial.C H0) * N_rec i) /
            algebraMap PolyS RatS G_pow := by
        rw [div_mul_eq_mul_div, ← map_mul, mul_comm (N_rec i)]
      simp only [ht, ← Finset.sum_div, map_sum]
    rw [hsum1, hsum2] at hDH_rec
    have hgoal := clear_twisted_div_field _ _ _ _ _ hH0_rat hGp_rat three_ne_zero_ratS hDH_rec
    simpa only [map_sub, map_mul, map_pow, map_ofNat, map_natCast] using hgoal
  let fac : ℂ := ((d + 7).factorial : ℂ)
  have hfac_ne : fac ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 7))
  let G_hom : CorePoly := G_tilde.coeff 0 ^ (d + 8)
  let M_hom : Fin 4 → CorePoly := fun i => MvPolynomial.C fac⁻¹ * (N_rec i).coeff 0
  refine ⟨d * (d + 8), G_hom, M_hom, pow_ne_zero (d + 8) hGt0_ne, ?_, ?_, ?_⟩
  · have hGt0_hom : (G_tilde.coeff 0).IsHomogeneous d := by simpa using hGt_skew 0
    simpa [G_hom, Nat.mul_comm] using hGt0_hom.pow (d + 8)
  · intro r
    have hNr : ((N_rec r).coeff 0).IsHomogeneous ((d + 7) * (d + 1)) := by
      simpa using skewHomogeneous_homogRec hGt_skew (skewHomogeneous_scaleMap (M0 r)) (d + 7) 0
    have hdeg : (d + 7) * (d + 1) = d * (d + 8) + 7 := by ring
    rw [hdeg] at hNr
    simpa [M_hom] using (MvPolynomial.isHomogeneous_C (Fin 4) fac⁻¹).mul hNr
  · have h0 := congrArg (Polynomial.constantCoeff (R := CorePoly)) hPDE_rec
    simp only [map_sub, map_mul, map_pow, map_sum, map_ofNat, map_natCast,
      Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero, polySpatialDeriv_coeff] at h0
    have hGpow0 : G_pow.coeff 0 = G_hom := by
      change (Polynomial.constantCoeff (R := CorePoly)) (G_tilde ^ (d + 8)) = _
      rw [map_pow, Polynomial.constantCoeff_apply]
    have hscale_div : HodgeTestbed.divergence M_hom =
        MvPolynomial.C fac⁻¹ * (∑ i : Fin 4, pderiv i ((N_rec i).coeff 0)) := by
      simp only [HodgeTestbed.divergence, M_hom, pderiv_C_mul, Finset.mul_sum]
    have hscale_dirG : HodgeTestbed.directional G_hom M_hom =
        MvPolynomial.C fac⁻¹ * (∑ i : Fin 4, pderiv i G_hom * (N_rec i).coeff 0) := by
      simp only [HodgeTestbed.directional, M_hom, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have hscale_dirH : HodgeTestbed.directional H0 M_hom =
        MvPolynomial.C fac⁻¹ * (∑ i : Fin 4, pderiv i H0 * (N_rec i).coeff 0) := by
      simp only [HodgeTestbed.directional, M_hom, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hscale_div, hscale_dirG, hscale_dirH]
    rw [hGpow0] at h0
    have hfac_inv : MvPolynomial.C fac⁻¹ * (((d + 7).factorial : ℕ) : CorePoly) = 1 := by
      rw [show (((d + 7).factorial : ℕ) : CorePoly) = MvPolynomial.C fac from
        (map_natCast MvPolynomial.C (d + 7).factorial).symm, ← map_mul,
        inv_mul_cancel₀ hfac_ne, map_one]
    have hmul0 := congrArg (MvPolynomial.C fac⁻¹ * ·) h0
    linear_combination hmul0 + 3 * H0 * G_hom ^ 2 * A * hfac_inv

/-! ### Part 4: Clearing a generic fraction-field solution over `Frac(ℂ[t_e])(z)` -/

/-- Clear both spatial (`MvPolynomial (Fin 4) K`) and parameter (`MvPolynomial E ℂ`) denominators
from a generic rational solution `W` over `Frac(MvPolynomial (Fin 4) (Frac(MvPolynomial E ℂ)))`,
for any spatial derivations `D` extending `pderiv i` (matching `FptSymbols.spatialPartial`). -/
theorem clear_generic_solution {E : Type*} [Fintype E]
    (H_param : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (hH_ne : H_param ≠ 0)
    (A : CorePoly)
    {instA : Algebra ℤ (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))}
    (D : Fin 4 →
      @Derivation ℤ (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))
        (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ)))) _ _ _ instA _ _)
    (hD : ∀ (i : Fin 4) (P : MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))),
      D i (algebraMap _ _ P) = algebraMap _ _ (pderiv i P))
    (W : Fin 4 → FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))
    (hW :
      let K := FractionRing (MvPolynomial E ℂ)
      let P_K := MvPolynomial (Fin 4) K
      let F_K := FractionRing P_K
      let H_K : P_K := MvPolynomial.map (algebraMap (MvPolynomial E ℂ) K) H_param
      let A_K : P_K := MvPolynomial.map ((algebraMap (MvPolynomial E ℂ) K).comp MvPolynomial.C) A
      (∑ i : Fin 4, D i (W i)) -
        ((5 : F_K) / (3 * algebraMap P_K F_K H_K)) *
          (∑ i : Fin 4, W i * algebraMap P_K F_K (pderiv i H_K)) =
        algebraMap P_K F_K A_K) :
    ∃ (G : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
      (M : Fin 4 → MvPolynomial (Fin 4) (MvPolynomial E ℂ)), G ≠ 0 ∧
      3 * H_param * (G * HodgeTestbed.divergence M - HodgeTestbed.directional G M) -
        5 * G * HodgeTestbed.directional H_param M =
        3 * H_param * G ^ 2 * MvPolynomial.map MvPolynomial.C A := by
  let R := MvPolynomial E ℂ
  let K := FractionRing R
  let P_K := MvPolynomial (Fin 4) K
  let F_K := FractionRing P_K
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  have hmap_inj : Function.Injective (MvPolynomial.map ι : MvPolynomial (Fin 4) R →+* P_K) :=
    MvPolynomial.map_injective ι hι_inj
  let H_K : P_K := MvPolynomial.map ι H_param
  let A_K : P_K := MvPolynomial.map (ι.comp MvPolynomial.C) A
  have hHK_ne : H_K ≠ 0 := fun h => hH_ne (hmap_inj (by simpa [H_K] using h))
  -- Step 1: Clear spatial denominators into P_K.
  have hrep (i : Fin 4) : ∃ a b : P_K, b ≠ 0 ∧
      W i = algebraMap P_K F_K a / algebraMap P_K F_K b := by
    obtain ⟨a, b, hb, heq⟩ := IsFractionRing.div_surjective P_K (W i)
    exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, heq.symm⟩
  choose a b hb hWeq using hrep
  let G_K : P_K := b 0 * b 1 * b 2 * b 3
  have hGK_ne : G_K ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hb 0) (hb 1)) (hb 2)) (hb 3)
  let M_K : Fin 4 → P_K := fun i =>
    match i with
    | 0 => a 0 * (b 1 * b 2 * b 3)
    | 1 => a 1 * (b 0 * b 2 * b 3)
    | 2 => a 2 * (b 0 * b 1 * b 3)
    | 3 => a 3 * (b 0 * b 1 * b 2)
  have hW_common (i : Fin 4) : W i = algebraMap P_K F_K (M_K i) / algebraMap P_K F_K G_K := by
    have hb_map (j : Fin 4) : algebraMap P_K F_K (b j) ≠ 0 := fun h =>
      hb j (IsFractionRing.injective P_K F_K (by simpa using h))
    match i with
    | 0 =>
      rw [hWeq 0]
      change _ = algebraMap P_K F_K (a 0 * (b 1 * b 2 * b 3)) /
        algebraMap P_K F_K (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_0 (algebraMap P_K F_K (a 0))
        (algebraMap P_K F_K (b 0)) (algebraMap P_K F_K (b 1))
        (algebraMap P_K F_K (b 2)) (algebraMap P_K F_K (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
    | 1 =>
      rw [hWeq 1]
      change _ = algebraMap P_K F_K (a 1 * (b 0 * b 2 * b 3)) /
        algebraMap P_K F_K (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_1 (algebraMap P_K F_K (a 1))
        (algebraMap P_K F_K (b 0)) (algebraMap P_K F_K (b 1))
        (algebraMap P_K F_K (b 2)) (algebraMap P_K F_K (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
    | 2 =>
      rw [hWeq 2]
      change _ = algebraMap P_K F_K (a 2 * (b 0 * b 1 * b 3)) /
        algebraMap P_K F_K (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_2 (algebraMap P_K F_K (a 2))
        (algebraMap P_K F_K (b 0)) (algebraMap P_K F_K (b 1))
        (algebraMap P_K F_K (b 2)) (algebraMap P_K F_K (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
    | 3 =>
      rw [hWeq 3]
      change _ = algebraMap P_K F_K (a 3 * (b 0 * b 1 * b 2)) /
        algebraMap P_K F_K (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_3 (algebraMap P_K F_K (a 3))
        (algebraMap P_K F_K (b 0)) (algebraMap P_K F_K (b 1))
        (algebraMap P_K F_K (b 2)) (algebraMap P_K F_K (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
  have hPDE_K : 3 * H_K * (G_K * HodgeTestbed.divergence M_K - HodgeTestbed.directional G_K M_K) -
      5 * G_K * HodgeTestbed.directional H_K M_K = 3 * H_K * G_K ^ 2 * A_K := by
    apply IsFractionRing.injective P_K F_K
    have hGK_rat : algebraMap P_K F_K G_K ≠ 0 := fun h =>
      hGK_ne (IsFractionRing.injective P_K F_K (by simpa using h))
    have hHK_rat : algebraMap P_K F_K H_K ≠ 0 := fun h =>
      hHK_ne (IsFractionRing.injective P_K F_K (by simpa using h))
    have h3_FK : (3 : F_K) ≠ 0 := by
      have h3R : (3 : R) ≠ 0 := by
        rw [show (3 : R) = MvPolynomial.C (3 : ℂ) from (map_ofNat MvPolynomial.C 3).symm]
        exact MvPolynomial.C_ne_zero.mpr (by norm_num)
      have h3K : (3 : K) ≠ 0 := by
        rw [show (3 : K) = ι 3 from (map_ofNat ι 3).symm]
        exact fun h => h3R (hι_inj (by simpa using h))
      have h3P : (3 : P_K) ≠ 0 := by
        rw [show (3 : P_K) = MvPolynomial.C (3 : K) from (map_ofNat MvPolynomial.C 3).symm]
        exact MvPolynomial.C_ne_zero.mpr h3K
      rw [show (3 : F_K) = algebraMap P_K F_K 3 from (map_ofNat _ 3).symm]
      exact fun h => h3P (IsFractionRing.injective P_K F_K (by simp [h]))
    dsimp only at hW
    have hdiv_i (i : Fin 4) : D i (W i) =
        (algebraMap P_K F_K (pderiv i (M_K i)) * algebraMap P_K F_K G_K -
          algebraMap P_K F_K (M_K i) * algebraMap P_K F_K (pderiv i G_K)) /
          algebraMap P_K F_K G_K ^ 2 := by
      rw [hW_common i, fieldDeriv_div (D i) _ _ hGK_rat, hD i (M_K i), hD i G_K]
    simp only [hdiv_i] at hW
    simp only [hW_common] at hW
    have hsum1 :
        (∑ i : Fin 4, (algebraMap P_K F_K (pderiv i (M_K i)) * algebraMap P_K F_K G_K -
            algebraMap P_K F_K (M_K i) * algebraMap P_K F_K (pderiv i G_K)) /
            algebraMap P_K F_K G_K ^ 2) =
        algebraMap P_K F_K (G_K * HodgeTestbed.divergence M_K - HodgeTestbed.directional G_K M_K) /
          algebraMap P_K F_K G_K ^ 2 := by
      rw [← Finset.sum_div]; congr 1
      simp only [HodgeTestbed.divergence, HodgeTestbed.directional, map_sub, map_mul, map_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hsum2 :
        (∑ i : Fin 4, algebraMap P_K F_K (M_K i) / algebraMap P_K F_K G_K *
            algebraMap P_K F_K (pderiv i H_K)) =
        algebraMap P_K F_K (HodgeTestbed.directional H_K M_K) / algebraMap P_K F_K G_K := by
      have ht (i : Fin 4) : algebraMap P_K F_K (M_K i) / algebraMap P_K F_K G_K *
          algebraMap P_K F_K (pderiv i H_K) =
          algebraMap P_K F_K (pderiv i H_K * M_K i) / algebraMap P_K F_K G_K := by
        rw [div_mul_eq_mul_div, ← map_mul, mul_comm (M_K i)]
      simp only [ht, ← Finset.sum_div, HodgeTestbed.directional, map_sum]
    rw [hsum1, hsum2] at hW
    have hgoal := clear_generic_twisted_div_field _ _ _ _ _ hHK_rat hGK_rat h3_FK hW
    simpa only [map_sub, map_mul, map_pow, map_ofNat] using hgoal
  -- Step 2: Clear parameter denominators from G_K and M_K 0..3 into MvPolynomial (Fin 4) R.
  have hclear_poly (q : P_K) : ∃ (c : R) (q₀ : MvPolynomial (Fin 4) R),
      c ≠ 0 ∧ MvPolynomial.map ι q₀ = MvPolynomial.C (ι c) * q := by
    have hsupp : ∀ m ∈ q.support, ∃ num den : R, den ≠ 0 ∧ q.coeff m = ι num / ι den := by
      intro m _
      obtain ⟨num, den, hden, heq⟩ := IsFractionRing.div_surjective R (q.coeff m)
      exact ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, heq.symm⟩
    choose num den hden hcoeff using hsupp
    let c : R := ∏ m ∈ q.support.attach, den m.1 m.2
    have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hden m.1 m.2
    let q₀ : MvPolynomial (Fin 4) R :=
      ∑ m ∈ q.support.attach,
        MvPolynomial.monomial m.1 (num m.1 m.2 * ∏ m' ∈ q.support.attach.erase m, den m'.1 m'.2)
    refine ⟨c, q₀, hc_ne, ?_⟩
    apply MvPolynomial.ext; intro d
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    simp only [q₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ q.support
    · let m₀ : {m // m ∈ q.support} := ⟨d, hd⟩
      rw [Finset.sum_eq_single m₀]
      · simp only [m₀, ↓reduceIte, map_mul, map_prod]
        rw [hcoeff d hd]
        have hprod : ι c = ι (den d hd) * ∏ x ∈ q.support.attach.erase m₀, ι (den x.1 x.2) := by
          simp only [c, map_prod]
          exact (Finset.mul_prod_erase _ (fun x => ι (den x.1 x.2)) (Finset.mem_attach _ m₀)).symm
        have hd_ne : ι (den d hd) ≠ 0 := fun h => hden d hd (hι_inj (by simpa using h))
        rw [hprod]
        exact (mul_prod_div_field _ _ _ hd_ne).symm
      · intro x _ hne
        have : x.1 ≠ d := fun h => hne (Subtype.ext h)
        simp [this]
      · intro hnot
        exact False.elim (hnot (Finset.mem_attach _ m₀))
    · have hq0 : q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      have hsum0 : (∑ x ∈ q.support.attach,
          if x.1 = d then num x.1 x.2 * ∏ m' ∈ q.support.attach.erase x, den m'.1 m'.2 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have : x.1 ≠ d := fun h => hd (h ▸ x.2)
        simp [this]
      rw [hq0, mul_zero, hsum0, map_zero]
  obtain ⟨cG, G₀, hcG, hG₀⟩ := hclear_poly G_K
  have hclear_M (i : Fin 4) : ∃ (c : R) (m₀ : MvPolynomial (Fin 4) R),
      c ≠ 0 ∧ MvPolynomial.map ι m₀ = MvPolynomial.C (ι c) * M_K i := hclear_poly (M_K i)
  choose cM M₀ hcM hM₀ using hclear_M
  let c : R := cG * cM 0 * cM 1 * cM 2 * cM 3
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcG (hcM 0)) (hcM 1)) (hcM 2)) (hcM 3)
  let G : MvPolynomial (Fin 4) R := MvPolynomial.C (cM 0 * cM 1 * cM 2 * cM 3) * G₀
  let M : Fin 4 → MvPolynomial (Fin 4) R := fun i =>
    match i with
    | 0 => MvPolynomial.C (cG * cM 1 * cM 2 * cM 3) * M₀ 0
    | 1 => MvPolynomial.C (cG * cM 0 * cM 2 * cM 3) * M₀ 1
    | 2 => MvPolynomial.C (cG * cM 0 * cM 1 * cM 3) * M₀ 2
    | 3 => MvPolynomial.C (cG * cM 0 * cM 1 * cM 2) * M₀ 3
  have hG_map : MvPolynomial.map ι G = MvPolynomial.C (ι c) * G_K := by
    simp only [G, c, map_mul, MvPolynomial.map_C, hG₀]
    ring
  have hM_map (i : Fin 4) : MvPolynomial.map ι (M i) = MvPolynomial.C (ι c) * M_K i := by
    match i with
    | 0 =>
      change MvPolynomial.map ι (MvPolynomial.C (cG * cM 1 * cM 2 * cM 3) * M₀ 0) = _
      simp only [c, map_mul, MvPolynomial.map_C, hM₀ 0]; ring
    | 1 =>
      change MvPolynomial.map ι (MvPolynomial.C (cG * cM 0 * cM 2 * cM 3) * M₀ 1) = _
      simp only [c, map_mul, MvPolynomial.map_C, hM₀ 1]; ring
    | 2 =>
      change MvPolynomial.map ι (MvPolynomial.C (cG * cM 0 * cM 1 * cM 3) * M₀ 2) = _
      simp only [c, map_mul, MvPolynomial.map_C, hM₀ 2]; ring
    | 3 =>
      change MvPolynomial.map ι (MvPolynomial.C (cG * cM 0 * cM 1 * cM 2) * M₀ 3) = _
      simp only [c, map_mul, MvPolynomial.map_C, hM₀ 3]; ring
  have hG_ne : G ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.map ι) h0
    rw [map_zero, hG_map] at h1
    have hcK : MvPolynomial.C (ι c) ≠ (0 : P_K) :=
      MvPolynomial.C_ne_zero.mpr (fun h => hc_ne (hι_inj (by simpa using h)))
    exact (mul_ne_zero hcK hGK_ne) h1
  refine ⟨G, M, hG_ne, ?_⟩
  apply hmap_inj
  simp only [HodgeTestbed.divergence, HodgeTestbed.directional, map_sub, map_mul, map_pow,
    map_sum, map_ofNat, ← MvPolynomial.pderiv_map, hG_map, hM_map]
  have hpC (i : Fin 4) (q : P_K) :
      pderiv i (MvPolynomial.C (ι c) * q) = MvPolynomial.C (ι c) * pderiv i q := by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C]
    simp
  simp only [hpC]
  have hdiv_eq : (∑ i : Fin 4, MvPolynomial.C (ι c) * pderiv i (M_K i)) =
      MvPolynomial.C (ι c) * HodgeTestbed.divergence M_K := by
    rw [HodgeTestbed.divergence, Finset.mul_sum]
  have hdirG_eq : (∑ i : Fin 4, MvPolynomial.C (ι c) * pderiv i G_K * (MvPolynomial.C (ι c) * M_K i)) =
      MvPolynomial.C (ι c) ^ 2 * HodgeTestbed.directional G_K M_K := by
    rw [HodgeTestbed.directional, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have hdirH_eq : (∑ i : Fin 4, pderiv i H_K * (MvPolynomial.C (ι c) * M_K i)) =
      MvPolynomial.C (ι c) * HodgeTestbed.directional H_K M_K := by
    rw [HodgeTestbed.directional, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have hA_eq : MvPolynomial.map ι (MvPolynomial.map MvPolynomial.C A) = A_K := by
    rw [MvPolynomial.map_map]
  rw [hdiv_eq, hdirG_eq, hdirH_eq, hA_eq]
  change 3 * H_K * (MvPolynomial.C (ι c) * G_K * (MvPolynomial.C (ι c) * HodgeTestbed.divergence M_K) -
        MvPolynomial.C (ι c) ^ 2 * HodgeTestbed.directional G_K M_K) -
      5 * (MvPolynomial.C (ι c) * G_K) * (MvPolynomial.C (ι c) * HodgeTestbed.directional H_K M_K) =
      3 * H_K * (MvPolynomial.C (ι c) * G_K) ^ 2 * A_K
  linear_combination MvPolynomial.C (ι c) ^ 2 * hPDE_K

/-! ### Part 5: End-to-End Specialization + Homogenization + §2.8 Suspension Theorem -/

/-- Complete endpoint bridge from a generic rational solution of `D_{H_param}(W) = A_fpt`
over `Frac(ℂ[t_e])(z)` directly to `HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`. -/
theorem hasCertificate_of_generic_solution {E : Type*} [Fintype E]
    (H_param : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (t0 : E → ℂ)
    (hH0_eq : MvPolynomial.map (MvPolynomial.eval t0) H_param = H_fpt)
    {instA : Algebra ℤ (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))}
    (D : Fin 4 →
      @Derivation ℤ (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))
        (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ)))) _ _ _ instA _ _)
    (hD : ∀ (i : Fin 4) (P : MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))),
      D i (algebraMap _ _ P) = algebraMap _ _ (pderiv i P))
    (W : Fin 4 → FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))
    (hW :
      let K := FractionRing (MvPolynomial E ℂ)
      let P_K := MvPolynomial (Fin 4) K
      let F_K := FractionRing P_K
      let H_K : P_K := MvPolynomial.map (algebraMap (MvPolynomial E ℂ) K) H_param
      let A_K : P_K := MvPolynomial.map ((algebraMap (MvPolynomial E ℂ) K).comp MvPolynomial.C) A_fpt
      (∑ i : Fin 4, D i (W i)) -
        ((5 : F_K) / (3 * algebraMap P_K F_K H_K)) *
          (∑ i : Fin 4, W i * algebraMap P_K F_K (pderiv i H_K)) =
        algebraMap P_K F_K A_K) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  have hH_ne : H_param ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.map (MvPolynomial.eval t0)) h0
    rw [map_zero, hH0_eq] at h1
    exact H_fpt_ne_zero h1
  obtain ⟨G, M, hG_ne, hPDE⟩ := clear_generic_solution H_param hH_ne A_fpt D hD W hW
  obtain ⟨G0, M0, hG0_ne, hPDE0⟩ :=
    specialize_cleared_pde H_param t0 H_fpt A_fpt hH0_eq H_fpt_ne_zero G M hG_ne hPDE
  obtain ⟨k, G_hom, M_hom, hGhom_ne, hGhom_hom, hMhom_hom, hPDE_hom⟩ :=
    homogenize_core_pde H_fpt_ne_zero H_fpt_isHomogeneous A_fpt_isHomogeneous hG0_ne hPDE0
  exact hasCertificate_of_core_certificate hGhom_ne hGhom_hom hMhom_hom hPDE_hom

end FptSpecialization

end
