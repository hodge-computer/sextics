import HodgeComputer.Constructions.Cartier.PowerHasse
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Nat.Choose.Basic

/-!
# Reduction of two formal Taylor variables

The two partial derivatives on the iterated series ring have seventh power
zero. A Cartier identity in this ring detects nonvanishing on a sequence of
diagonal coefficients of unbounded order.
-/

namespace Power.Hasse
open PowerSeries
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra

variable {R : Type*} [CommRing R]

/-- Differentiate the coefficients of a formal series. -/
def onCoeffs (d : Derivation ℤ R R) : Derivation ℤ (PowerSeries R) (PowerSeries R) where
  toFun x := PowerSeries.mk fun n => d (coeff n x)
  map_add' x y := by ext n; simp [map_add]
  map_smul' c x := by
    ext n
    simp
  map_one_eq_zero' := by
    ext n
    simp [coeff_one, apply_ite d]
  leibniz' x y := by
    ext n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_mul, map_sum,
      Derivation.leibniz, smul_eq_mul, map_add, Finset.sum_add_distrib]
    rw [← Finset.Nat.sum_antidiagonal_swap
      (f := fun ij => coeff ij.1 y * d (coeff ij.2 x))]
    rfl

@[simp] theorem coeff_onCoeffs (d : Derivation ℤ R R) (n : ℕ) (x : PowerSeries R) :
    coeff n (onCoeffs d x) = d (coeff n x) :=
  coeff_mk n (fun i => d (coeff i x))

def outer (R : Type*) [CommRing R] :
    Derivation ℤ (PowerSeries R) (PowerSeries R) :=
  (derivative (R := R)).restrictScalars ℤ

theorem coeff_outer (n : ℕ) (x : PowerSeries R) :
    coeff n (outer R x) = coeff (n + 1) x * (n + 1) :=
  coeff_derivative _ _

theorem commute_onCoeffs (d : Derivation ℤ R R) : Function.Commute (outer R) (onCoeffs d) := by
  intro x
  apply PowerSeries.ext
  intro n
  rw [coeff_outer, coeff_onCoeffs, coeff_onCoeffs, coeff_outer, d.leibniz]
  simp [mul_comm]

theorem onCoeffs_iter (d : Derivation ℤ R R) (i n : ℕ) (x : PowerSeries R) :
    coeff i ((onCoeffs d)^[n] x) = d^[n] (coeff i x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', coeff_onCoeffs, ih, Function.iterate_succ_apply']

theorem outer_iter (i n : ℕ) (x : PowerSeries R) :
    coeff i ((outer R)^[n] x) = ((i + 1).ascFactorial n : R) * coeff (i + n) x :=
  coeff_iterate_derivative _ _ _

section Residue
variable [CharP R 7]

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem outer_nil (x : PowerSeries R) : (outer R)^[7] x = 0 := by
  apply PowerSeries.ext
  intro n
  rw [outer_iter, map_zero]
  apply mul_eq_zero_of_left
  exact (CharP.cast_eq_zero_iff R 7 _).mpr
    (dvd_trans (show 7 ∣ Nat.factorial 7 by decide) (Nat.factorial_dvd_ascFactorial _ _))

theorem onCoeffs_nil (x : PowerSeries (PowerSeries R)) : (onCoeffs (outer R))^[7] x = 0 := by
  apply PowerSeries.ext
  intro n
  rw [onCoeffs_iter, outer_nil, map_zero]

theorem coeff_seven (n : ℕ) (x : PowerSeries R) :
    coeff (7 * n) (x ^ 7) = coeff n x ^ 7 := by
  rw [← map_frobenius_expand 7 (by decide), coeff_map, coeff_expand_mul]
  rfl

theorem series_char (R : Type*) [CommRing R] [CharP R 7] : CharP (PowerSeries R) 7 :=
  charP_of_injective_ringHom PowerSeries.C_injective 7

attribute [local instance] series_char

theorem recurrence [IsReduced R] (x : PowerSeries (PowerSeries R))
    (hx : (outer (PowerSeries R))^[6] ((onCoeffs (outer R))^[6] x) = -x ^ 7)
    (hz : coeff 0 (coeff 0 x) ≠ 0) (n : ℕ) :
    coeff (7 ^ n - 1) (coeff (7 ^ n - 1) x) ≠ 0 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    let i := 7 ^ n - 1
    have e : 7 ^ (n + 1) - 1 = 7 * i + 6 := by
      have : 0 < (7 : ℕ) ^ n := Nat.pow_pos (by decide)
      dsimp [i]
      rw [pow_succ]
      omega
    rw [e]
    intro h
    have h' := congrArg (fun y => coeff (7 * i) (coeff (7 * i) y)) hx
    have hh : coeff i (coeff i x) ≠ 0 := ih
    simp only [outer_iter, onCoeffs_iter, map_neg, coeff_natCast_mul, h, mul_zero,
      eq_neg_iff_add_eq_zero, zero_add] at h'
    rw [coeff_seven, coeff_seven] at h'
    exact pow_ne_zero 7 hh h'

end Residue

section Taylor
variable {L : Type*} [Field L] [CharZero L]
variable {A : Subring L} {d e : Derivation ℤ L L}
variable (hd : Stable d A) (he : Stable e A) (π : A →+* R)

/-- Coefficients before reduction at the given place. -/
def pair (x : A) (i j : ℕ) : A :=
  coeff j (taylor he (coeff i (taylor hd x)))

theorem pair_val (x : A) (i j : ℕ) :
    (pair hd he x i j).val = h e j (h d i x) := by
  simp only [pair, sub_coeff]

def two : A →+* PowerSeries (PowerSeries R) :=
  (PowerSeries.map ((PowerSeries.map π).comp (taylor he))).comp (taylor hd)

theorem two_coeff (x : A) (i j : ℕ) :
    coeff j (coeff i (two hd he π x)) = π (pair hd he x i j) := by
  simp only [two, pair, RingHom.comp_apply, coeff_map]

theorem at_origin (x : A) :
    coeff 0 (coeff 0 (two hd he π x)) = π x := by
  rw [two_coeff]
  exact congrArg π (Subtype.ext (pair_val hd he x 0 0))

theorem two_outer {x y : A} (hy : y.val = d x.val) :
    two hd he π y = outer (PowerSeries R) (two hd he π x) := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  rw [two_coeff, coeff_outer, mul_add, mul_one, map_add, coeff_mul_natCast, two_coeff,
    ← map_natCast π, ← map_mul, ← map_add]
  apply congrArg π
  apply Subtype.ext
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_natCast, pair_val, hy, h_diff]
  rw [h_const_mul e (by simp)]
  ring

theorem two_inner (hc : Function.Commute d e) {x y : A} (hy : y.val = e x.val) :
    two hd he π y = onCoeffs (outer R) (two hd he π x) := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  rw [two_coeff, coeff_onCoeffs, coeff_outer, two_coeff, ← map_natCast π,
    ← map_one π, ← map_add, ← map_mul]
  apply congrArg π
  apply Subtype.ext
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_natCast, Subring.coe_one,
    pair_val, hy, h_comm d hc.symm, h_diff]
  ring

theorem two_const {x : A} (hx : d x.val = 0) (hy : e x.val = 0) :
    two hd he π x = C (C (π x)) := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  cases i with
  | succ i =>
    rw [two_coeff, coeff_C, ite_eq_right (Nat.succ_ne_zero i), map_zero]
    have hn : pair hd he x (i + 1) j = 0 := by
      apply Subtype.ext
      rw [pair_val, h_const d hx, h_zero]
      rfl
    rw [hn, map_zero]
  | zero =>
    rw [coeff_C, ite_eq_left rfl]
    cases j with
    | zero => rw [at_origin, coeff_C, ite_eq_left rfl]
    | succ j =>
      rw [two_coeff, coeff_C, ite_eq_right (Nat.succ_ne_zero j)]
      have hn : pair hd he x 0 (j + 1) = 0 :=
        Subtype.ext ((pair_val hd he x 0 (j + 1)).trans (h_const e hy j))
      rw [hn, map_zero]

end Taylor

section Bounded
variable {L : Type*} [Field L] [CharZero L]
variable {A B : Subring L} {d e : Derivation ℤ L L}

omit [CharZero L] in
theorem common_bound (hb : ∀ x : L, ∃ k : ℕ, (7 : L)^k * x ∈ B) (x y : L) :
    ∃ k : ℕ, (7 : L)^k * x ∈ B ∧ (7 : L)^k * y ∈ B := by
  obtain ⟨i, hi⟩ := hb x
  obtain ⟨j, hj⟩ := hb y
  have hseven : (7 : L) ∈ B := by
    rw [← map_ofNat B.subtype 7]
    exact (7 : B).property
  refine ⟨i + j, ?_, ?_⟩
  · rw [add_comm, pow_add, mul_assoc]
    exact B.mul_mem (B.pow_mem hseven j) hi
  · rw [pow_add, mul_assoc]
    exact B.mul_mem (B.pow_mem hseven i) hj

theorem diagonal_diff (hc : Function.Commute d e) (x y : L) (i : ℕ) :
    h e i (h d i (d x + e y)) =
      ((i : L) + 1) * (h e i (h d (i + 1) x) + h e (i + 1) (h d i y)) := by
  rw [h_add, h_comm d hc.symm, h_diff, h_add, h_diff, h_const_mul e (by simp), mul_add]

/-- A rational divergence has divisible diagonal coefficients arbitrarily far
out in its Taylor expansion, even if both primitives have poles at the centre. -/
theorem diagonal_divisible (hc : Function.Commute d e) (hd : Stable d B) (he : Stable e B)
    (hb : ∀ x : L, ∃ k : ℕ, (7 : L)^k * x ∈ B) (x y : L) :
    ∃ k : ℕ, ∃ z ∈ B, h e (7^k - 1) (h d (7^k - 1) (d x + e y)) = 7 * z := by
  obtain ⟨k, hx, hy⟩ := common_bound hb x y
  let i := 7 ^ (k + 1) - 1
  have hp : 0 < (7 : ℕ) ^ (k + 1) := Nat.pow_pos (by decide)
  have hi : (i : L) + 1 = 7 * (7 : L)^k := by
    rw [← Nat.cast_add_one, show i + 1 = 7 ^ (k + 1) from Nat.sub_add_cancel hp,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ']
  refine ⟨k + 1, _, B.add_mem (he i _ (hd (i + 1) _ hx)) (he (i + 1) _ (hd i _ hy)), ?_⟩
  have co (δ : Derivation ℤ L L) : δ ((7 : L)^k) = 0 := by
    rw [← Nat.cast_ofNat (n := 7), ← Nat.cast_pow, δ.map_natCast]
  rw [diagonal_diff hc]
  simp only [h_const_mul d (co d), h_const_mul e (co e), ← mul_add, ← mul_assoc]
  exact congrArg (· * _) hi

variable [CharP R 7] [IsReduced R]

/-- The obstruction needs only bounded denominators for the two primitives in
the larger ring B and detection of divisibility on the smaller ring A. -/
theorem obstruct (hc : Function.Commute d e)
    (ha : Stable d A) (ha' : Stable e A) (π : A →+* R)
    (hd : Stable d B) (he : Stable e B)
    (hb : ∀ x : L, ∃ k : ℕ, (7 : L)^k * x ∈ B)
    (hv : ∀ u : A, ∀ z ∈ B, u.val = 7 * z → π u = 0)
    (w : PowerSeries (PowerSeries R))
    (hw : (outer (PowerSeries R))^[6] ((onCoeffs (outer R))^[6] w) = -w ^ 7)
    (hz : coeff 0 (coeff 0 w) ≠ 0) (u : A) (hu : two ha ha' π u = w)
    (x y : L) : u.val ≠ d x + e y := by
  intro huv
  obtain ⟨k, z, hz', heq⟩ := diagonal_divisible hc hd he hb x y
  apply recurrence w hw hz k
  rw [← hu, two_coeff]
  apply hv _ z hz'
  rw [pair_val, huv, heq]

end Bounded
end
end Power.Hasse
