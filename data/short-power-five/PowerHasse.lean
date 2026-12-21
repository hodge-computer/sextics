import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Divided derivatives in two commuting coordinates

For a derivation on a field of characteristic zero, the divided derivatives
form a Taylor homomorphism on every subring stable under all of them. This
allows reduction at a place even when the factorials are nonunits.
-/

namespace Power.Hasse
open Finset
noncomputable section

variable {L : Type*} [Field L] (d : Derivation ℤ L L)

/-- The divided iterate of an ordinary derivation. -/
def h : ℕ → L → L
  | 0, x => x
  | n + 1, x => h n (d x) / (n + 1)

@[simp] theorem h_origin (x : L) : h d 0 x = x := rfl

@[simp] theorem h_one (x : L) : h d 1 x = d x := by simp [h]

@[simp] theorem h_zero (n : ℕ) : h d n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [h, ih]

theorem h_const {x : L} (hx : d x = 0) (n : ℕ) : h d (n + 1) x = 0 := by
  simp [h, hx]

theorem h_add (n : ℕ) (x y : L) : h d n (x + y) = h d n x + h d n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [h, map_add, ih, add_div]; rfl

theorem h_succ (n : ℕ) (x : L) : h d (n + 1) x = h d n (d x) / (n + 1) := rfl

variable [CharZero L]

theorem h_diff (n : ℕ) (x : L) : h d n (d x) = (n + 1) * h d (n + 1) x := by
  rw [h_succ]
  have hn : (n : L) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [mul_div_cancel₀ _ hn]

omit [CharZero L] in
theorem h_comm {e : Derivation ℤ L L} (hc : Function.Commute e d)
    (n : ℕ) (x : L) : h d n (e x) = e (h d n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [h_succ, h_succ, ← hc x, ih, e.leibniz_div_const _ _ (by simp)]
    rw [smul_eq_mul, div_eq_inv_mul]

theorem h_mul (n : ℕ) (x y : L) :
    h d n (x * y) = ∑ ij ∈ antidiagonal n, h d ij.1 x * h d ij.2 y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [h, div_eq_iff (Nat.cast_add_one_ne_zero n), d.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm y (d x), h_add, ih, ih]
    let t (ij : ℕ × ℕ) := h d ij.1 x * h d ij.2 y
    have w : (∑ ij ∈ antidiagonal (n + 1), t ij) * ((n : L) + 1) =
        (∑ ij ∈ antidiagonal (n + 1), t ij * ij.2) +
          ∑ ij ∈ antidiagonal (n + 1), t ij * ij.1 := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun ij hij => ?_
      have he : (ij.1 : L) + ij.2 = n + 1 := by
        exact_mod_cast mem_antidiagonal.mp hij
      rw [← he, mul_add, add_comm]
    rw [w, Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ (f := fun ij => t ij * (ij.1 : L))]
    simp only [t, Nat.cast_zero, mul_zero, zero_add, Nat.cast_add, Nat.cast_one]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun ij _ => ?_
      rw [h_diff]
      ring
    · refine sum_congr rfl fun ij _ => ?_
      rw [h_diff]
      ring

omit [CharZero L] in
theorem h_const_mul {a : L} (ha : d a = 0) (n : ℕ) (x : L) :
    h d n (a * x) = a * h d n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [h, d.leibniz, ha, smul_zero, add_zero, smul_eq_mul, ih, h_succ, mul_div_assoc]

variable {d} {A : Subring L}

/-- Stability of a ring under every divided iterate. -/
def Stable (d : Derivation ℤ L L) (A : Subring L) : Prop :=
  ∀ n, ∀ x ∈ A, h d n x ∈ A

def taylor (hd : Stable d A) : A →+* PowerSeries A where
  toFun x := PowerSeries.mk fun i => ⟨h d i x, hd i x x.property⟩
  map_one' := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp; rfl
    | succ n =>
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero _)]
      exact Subtype.ext (h_const d (x := 1) (by simp) _)
  map_zero' := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, map_zero]
    exact Subtype.ext (h_zero d _)
  map_add' x y := by
    apply PowerSeries.ext
    intro n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact Subtype.ext (h_add d _ _ _)
  map_mul' x y := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    apply (show Function.Injective A.subtype from fun _ _ he => Subtype.ext he)
    rw [map_sum]
    simp only [PowerSeries.coeff_mk, map_mul, Subring.subtype_apply, Subring.coe_mul]
    exact h_mul d n x y

@[simp] theorem sub_coeff (hd : Stable d A) (x : A) (n : ℕ) :
    (PowerSeries.coeff n (taylor hd x)).val = h d n x :=
  by
    change (PowerSeries.coeff n (PowerSeries.mk fun i => (⟨h d i x, hd i x x.property⟩ : A))).val = _
    rw [PowerSeries.coeff_mk]

end
end Power.Hasse
