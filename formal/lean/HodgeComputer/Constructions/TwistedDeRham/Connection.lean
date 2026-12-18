import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-!
# Kummer-twisted de Rham connection and algebraic coniveau exactness

Defines the rank-one Kummer connection `∇_{H, α, d}(x) = d x - α * d H * x / H`
for an arbitrary rational twist parameter `α : ℚ`, its rising-factorial pole
symbols `symb α H j P = (α)_j * P / H^j`, and the algebraic coniveau exactness
predicate `TwistedExact α D H y` (membership in the image of the twisted
divergence `∑ i, ∇_{H, α, D i}`).
-/

set_option autoImplicit false

namespace TwistedDeRham

noncomputable section

variable {F : Type*} [Field F]

/-- Every `ℤ`-derivation on a field kills rational casts. -/
theorem map_ratCast_eq_zero (d : Derivation ℤ F F) (α : ℚ) : d (α : F) = 0 := by
  rw [Rat.cast_def, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv,
    Derivation.map_intCast, Derivation.map_natCast, smul_zero, smul_zero, smul_zero, add_zero]

/-- The rank-one Kummer connection `d x - α * d H * x / H` for twist `α : ℚ`. -/
def op (α : ℚ) (H : F) (d : Derivation ℤ F F) : F →+ F where
  toFun x := d x - (α : F) * d H * x / H
  map_zero' := by simp
  map_add' x y := by
    rw [map_add, mul_add, add_div]
    abel

theorem op_apply (α : ℚ) (H : F) (d : Derivation ℤ F F) (x : F) :
    op α H d x = d x - (α : F) * d H * x / H := rfl

theorem op_mul (α : ℚ) (H : F) (d : Derivation ℤ F F) (a x : F) :
    op α H d (a * x) = d a * x + a * op α H d x := by
  rw [op_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, op_apply]
  ring

/-- Commuting derivations induce commuting Kummer-twisted operators for any `α : ℚ`. -/
theorem commute (α : ℚ) (H : F) (d e : Derivation ℤ F F) (h : Function.Commute d e) :
    Function.Commute (op α H d) (op α H e) := by
  intro x
  simp only [op_apply, map_sub, div_eq_mul_inv, Derivation.leibniz_inv, Derivation.leibniz,
    smul_eq_mul, map_ratCast_eq_zero, h H, h x]
  ring

/-- Rising factorial `(α)_j = ∏_{k < j} (α + k)` in `F`. -/
def rise (F : Type*) [Field F] (α : ℚ) : ℕ → F
  | 0 => 1
  | n + 1 => rise F α n * ((n : F) + (α : F))

theorem rise_ne [CharZero F] {α : ℚ} (hα : 0 < α) (j : ℕ) : rise F α j ≠ 0 := by
  induction j with
  | zero => exact one_ne_zero
  | succ j ih =>
    apply mul_ne_zero ih
    have hq : ((j : ℚ) + α) ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hα)
    have hcast : ((j : F) + (α : F)) = (((j : ℚ) + α : ℚ) : F) := by push_cast; rfl
    rw [hcast]
    exact Rat.cast_ne_zero.mpr hq

theorem d_rise (d : Derivation ℤ F F) (α : ℚ) (j : ℕ) : d (rise F α j) = 0 := by
  induction j with
  | zero => exact d.map_one_eq_zero
  | succ j ih =>
    simp [rise, Derivation.leibniz, ih, Derivation.map_natCast, map_ratCast_eq_zero]

/-- Normalized representative `(α)_j * P / H^j` of a pole of order `j`. -/
def symb (α : ℚ) (H : F) (j : ℕ) (P : F) : F := rise F α j * P / H ^ j

/-- Griffiths–Dwork differentiation law for normalized twisted pole symbols. -/
theorem op_symb {α : ℚ} {H : F} (hH : H ≠ 0) (d : Derivation ℤ F F) (j : ℕ) (P : F) :
    op α H d (symb α H j P) = symb α H j (d P) - symb α H (j + 1) (P * d H) := by
  have he : H ^ j * d H * (j : F) = H * d (H ^ j) := by
    rcases j with _ | j
    · simp
    · rw [Derivation.leibniz_pow, Nat.succ_sub_one, smul_eq_mul, nsmul_eq_mul, pow_succ]
      ring
  rw [op_apply, symb, Derivation.leibniz_div, Derivation.leibniz, d_rise,
    symb, symb, rise, pow_succ]
  simp only [smul_eq_mul, mul_zero, add_zero]
  field_simp
  linear_combination (rise F α j * P * H * H ^ j) * he

/-- Membership in the image of the twisted divergence `∑ i, ∇_{H, α, D i}`. -/
def TwistedExact {ι : Type*} [Fintype ι] (α : ℚ)
    (D : ι → Derivation ℤ F F) (H y : F) : Prop :=
  ∃ w : ι → F, ∑ i, op α H (D i) (w i) = y

section ExactProps

variable {ι : Type*} [Fintype ι] {α : ℚ} {D : ι → Derivation ℤ F F} {H x y : F}

theorem twistedExact_zero : TwistedExact α D H 0 :=
  ⟨0, by simp⟩

theorem TwistedExact.add (hx : TwistedExact α D H x) (hy : TwistedExact α D H y) :
    TwistedExact α D H (x + y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u + v, by simp [Finset.sum_add_distrib]⟩

theorem TwistedExact.neg (hx : TwistedExact α D H x) : TwistedExact α D H (-x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨-u, by simp⟩

theorem TwistedExact.sub (hx : TwistedExact α D H x) (hy : TwistedExact α D H y) :
    TwistedExact α D H (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem twistedExact_sum {κ : Type*} (s : Finset κ) {f : κ → F}
    (h : ∀ k ∈ s, TwistedExact α D H (f k)) : TwistedExact α D H (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact twistedExact_zero
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem twistedExact_one (i : ι) (x : F) : TwistedExact α D H (op α H (D i) x) := by
  classical
  refine ⟨Pi.single i x, ?_⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Pi.single_eq_same]
  intro j _ hn
  rw [Pi.single_eq_of_ne hn, map_zero]

/-- `𝒟`-module invariance: any commuting derivation preserves twisted exactness. -/
theorem TwistedExact.apply (hx : TwistedExact α D H x) (d : Derivation ℤ F F)
    (h : ∀ i, Function.Commute d (D i)) : TwistedExact α D H (op α H d x) := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨fun i => op α H d (w i), ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (commute α H d (D i) (h i) _).symm

theorem TwistedExact.scale (hx : TwistedExact α D H x) (c : F) (hc : ∀ i, D i c = 0) :
    TwistedExact α D H (c * x) := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨fun i => c * w i, ?_⟩
  simp only [op_mul, hc, zero_mul, zero_add, Finset.mul_sum]

theorem TwistedExact.cancel_nat [CharZero F] {n : ℕ} (hn : n ≠ 0)
    (hs : TwistedExact α D H ((n : F) * y)) : TwistedExact α D H y := by
  obtain ⟨w, hw⟩ := hs
  refine ⟨fun i => (n : F)⁻¹ * w i, ?_⟩
  have hd (i : ι) : D i (n : F)⁻¹ = 0 := by
    rw [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
  simp only [op_mul, hd, zero_mul, zero_add, ← Finset.mul_sum, hw]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn) _

end ExactProps

end

end TwistedDeRham
