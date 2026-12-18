import Proposal.Lattice
import HodgeComputer.Constructions.TwistedDeRham.Connection

/-!
# Normalized Laurent symbols at every integral pole

The signed rising factorial is also defined at negative indices.
This lets the elimination argument shift both ways without a boundary
at pole zero. Every coefficient derivative shifts the exponent by the
corresponding column with multiplier one.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Symbol

open TwistedDeRham

def pole (a : Lat) := wt a / 12

theorem pole_shift (a : Lat) (j : Col) : pole (a + col j) = pole a + 1 := by
  unfold pole
  rw [wt_add, (col_props j).1]
  omega

def factor : ℤ → ℚ
  | .ofNat n => (-1)^n * rise ℚ (1 / 2 : ℚ) n
  | .negSucc n => (rise ℚ (1 / 2 : ℚ) (n+1))⁻¹

theorem factor_ne (j : ℤ) : factor j ≠ 0 := by
  have h (n : ℕ) : rise ℚ (1 / 2 : ℚ) n ≠ 0 := rise_ne (by norm_num) n
  cases j with
  | ofNat n => simp only [factor]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (h n)
  | negSucc n => simp only [factor]; exact inv_ne_zero (h (n+1))

theorem factor_succ (j : ℤ) : factor (j+1) = -((j : ℚ)+1/2)*factor j := by
  cases j with
  | ofNat n =>
    change factor (Int.ofNat (n+1)) = -(((n : ℤ) : ℚ)+1/2)*factor (Int.ofNat n)
    simp only [factor, Int.cast_natCast, rise, pow_succ, Rat.cast_id]
    ring
  | negSucc n =>
    cases n with
    | zero => norm_num [factor, rise]
    | succ n =>
      change (rise ℚ (1 / 2 : ℚ) (n+1))⁻¹ = -(((Int.negSucc (n+1) : ℤ) : ℚ)+1/2) *
        (rise ℚ (1 / 2 : ℚ) (n+1+1))⁻¹
      have h := rise_ne (F := ℚ) (by norm_num : (0 : ℚ) < 1 / 2) (n+1)
      have h' : ((n+1 : ℕ) : ℚ) + 1/2 ≠ 0 := by positivity
      rw [show rise ℚ (1 / 2 : ℚ) (n+1+1) = rise ℚ (1 / 2 : ℚ) (n+1) * (((n+1:ℕ):ℚ)+1/2) by
        simp [rise]]
      field_simp
      push_cast
      ring

variable {F : Type*} [Field F]

def mon (x : Fin 4 → F) (a : Lat) := ∏ i, x i ^ a i

/-- Ordinary differential volume uses one fewer copy of each coordinate. -/
def value (x : Fin 4 → F) (H : F) (a : Lat) :=
  (factor (pole a) : F) * mon x (a - 1) * H ^ (-pole a)

theorem mon_add {x : Fin 4 → F} (hx : ∀ i, x i ≠ 0) (a b : Lat) :
    mon x (a+b) = mon x a * mon x b := by
  simp only [mon,Pi.add_apply,zpow_add₀ (hx _),Finset.prod_mul_distrib]

theorem mon_neg {x : Fin 4 → F} (a : Lat) : mon x (-a) = (mon x a)⁻¹ := by
  simp [mon,zpow_neg]

theorem mon_one (x : Fin 4 → F) : mon x 1 = ∏ i, x i := by simp [mon]

theorem mon_sub {x : Fin 4 → F} (hx : ∀ i, x i ≠ 0) (a b : Lat) :
    mon x (a-b) = mon x a / mon x b := by
  rw [sub_eq_add_neg, mon_add hx, mon_neg, div_eq_mul_inv]

theorem value_shift [CharZero F] {x : Fin 4 → F} (hx : ∀ i, x i ≠ 0) {H : F} (hh : H ≠ 0)
    (a : Lat) (j : Col) :
    value x H (a + col j) =
      -((pole a : F)+1/2) * mon x (col j) * value x H a / H := by
  rw [value,value,pole_shift, factor_succ, show a + col j - 1 = a - 1 + col j by abel,
    mon_add hx,neg_add (pole a),zpow_add₀ hh, zpow_neg_one]
  push_cast
  ring

section Differentiation

variable {x : Fin 4 → F} (d : Derivation ℤ F F) {c : Fin 4 → F}

private theorem power (v r : F) (hv : v ≠ 0) (hd : d v = r*v) (m : ℤ) :
    d (v^m) = (m : F)*r*v^m := by
  rw [Derivation.leibniz_zpow,smul_eq_mul,zsmul_eq_mul,hd,zpow_sub₀ hv,zpow_one]
  field_simp

theorem eigen (hx : ∀ i, x i ≠ 0) (hd : ∀ i, d (x i) = c i * x i) (a : Lat) :
    d (mon x a) = (∑ i, (a i : F)*c i) * mon x a := by
  unfold mon
  generalize (Finset.univ : Finset (Fin 4)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Derivation.leibniz,smul_eq_mul,
      smul_eq_mul,ih,power d _ _ (hx i) (hd i)]
    ring

theorem differentiate [CharZero F] (hx : ∀ i, x i ≠ 0) (hd : ∀ i, d (x i) = c i * x i)
    {H : F} (hh : H ≠ 0) (a : Lat) :
    op (1 / 2 : ℚ) H d (value x H a) =
      (∑ i, ((a i : F)-1)*c i)*value x H a -
      ((pole a : F)+1/2)*d H*value x H a / H := by
  have hq : d (factor (pole a) : F) = 0 := map_ratCast_eq_zero d _
  have hhalf : ((1 / 2 : ℚ) : F) = 1 / 2 := by rw [Rat.cast_def]; norm_num
  rw [op_apply, hhalf, value, Derivation.leibniz, Derivation.leibniz, hq,
    power d H (d H / H) hh (div_mul_cancel₀ _ hh).symm, eigen d hx hd]
  simp only [Pi.sub_apply, Pi.one_apply, Int.cast_sub, Int.cast_one,
    Int.cast_neg, smul_eq_mul]
  ring

theorem parameter [CharZero F] (hx : ∀ i, x i ≠ 0) (hd : ∀ i, d (x i) = 0)
    {H : F} (hh : H ≠ 0) (j : Col) (hj : d H = mon x (col j)) (a : Lat) :
    op (1 / 2 : ℚ) H d (value x H a) = value x H (a+col j) := by
  rw [differentiate d (c := 0) hx (by simp [hd]) hh, value_shift hx hh, hj]
  simp
  ring

theorem spatial [CharZero F] (hx : ∀ i, x i ≠ 0) (i : Fin 4)
    (hd : ∀ j, d (x j) = if j=i then 1 else 0)
    {H : F} (hh : H ≠ 0) (a : Lat) :
    op (1 / 2 : ℚ) H d (x i * value x H a) =
      (a i : F)*value x H a - ((pole a : F)+1/2)*(x i*d H)*value x H a/H := by
  let D := x i • d
  have he (j : Fin 4) : D (x j) = (Pi.single i 1 : Fin 4 → F) j * x j := by
    simp only [D, smul_apply, smul_eq_mul, hd, Pi.single_apply]
    by_cases hj : j=i
    · simp [hj]
    · simp [hj]
  have hz := differentiate D hx he hh a
  simp only [Pi.single_apply, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hz
  have ha : op (1 / 2 : ℚ) H d (x i * value x H a) = value x H a + op (1 / 2 : ℚ) H D (value x H a) := by
    rw [op_mul, hd, ite_eq_left rfl, one_mul]
    simp only [op_apply, D, smul_apply, smul_eq_mul]
    ring
  rw [ha, hz]
  simp only [D, smul_apply, smul_eq_mul]
  ring

end Differentiation
end OffPaired.Symbol
