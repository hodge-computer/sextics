import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Transport of a top form across the elliptic change of coordinate

Write ν for the parameter volume. Pullback replaces the volume dx/(2y) ∧ ν by
(dt x)/(2y) times the old volume. The mixed terms in the differential of x
change the vertical component of a primitive. The formulas below include
these terms, allowing the marking to vary with the parameters.
-/

noncomputable section
namespace EllipticPoints

variable {Ω : Type} [Field Ω] [CharZero Ω] {I : Type} [Fintype I]

/-- Exactness of a top form in coordinates with one distinguished direction. -/
def DivExact (dt : Derivation ℚ Ω Ω) (B : I → Derivation ℚ Ω Ω) (f : Ω) : Prop :=
  ∃ (H : Ω) (s : I → Ω), f = dt H + ∑ i, B i (s i)

namespace DivExact

variable {dt : Derivation ℚ Ω Ω} {B : I → Derivation ℚ Ω Ω} {f g : Ω}

theorem zero (dt : Derivation ℚ Ω Ω) (B : I → Derivation ℚ Ω Ω) : DivExact dt B 0 :=
  ⟨0, fun _ => 0, by simp⟩

theorem vertical (dt : Derivation ℚ Ω Ω) (B : I → Derivation ℚ Ω Ω) (H : Ω) :
    DivExact dt B (dt H) :=
  ⟨H, fun _ => 0, by simp⟩

theorem add (hf : DivExact dt B f) (hg : DivExact dt B g) : DivExact dt B (f + g) := by
  obtain ⟨H, s, rfl⟩ := hf
  obtain ⟨J, r, rfl⟩ := hg
  refine ⟨H + J, fun i => s i + r i, ?_⟩
  simp only [map_add, Finset.sum_add_distrib]
  ring

theorem neg (hf : DivExact dt B f) : DivExact dt B (-f) := by
  obtain ⟨H, s, rfl⟩ := hf
  exact ⟨-H, fun i => -s i, by simp [Finset.sum_neg_distrib, add_comm]⟩

theorem sub (hf : DivExact dt B f) (hg : DivExact dt B g) : DivExact dt B (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem const_mul (hf : DivExact dt B f) (c : Ω) (hc : dt c = 0) (hc' : ∀ i, B i c = 0) :
    DivExact dt B (c * f) := by
  obtain ⟨H, s, rfl⟩ := hf
  refine ⟨c * H, fun i => c * s i, ?_⟩
  simp only [Derivation.leibniz, smul_eq_mul, hc, hc', mul_zero, add_zero,
    mul_add, Finset.mul_sum]

theorem const_mul_iff (dt : Derivation ℚ Ω Ω) (B : I → Derivation ℚ Ω Ω)
    (c : Ω) (hne : c ≠ 0) (hc : dt c = 0) (hc' : ∀ i, B i c = 0) (f : Ω) :
    DivExact dt B (c * f) ↔ DivExact dt B f := by
  refine ⟨fun h => ?_, fun h => h.const_mul c hc hc'⟩
  simpa [hne] using h.const_mul c⁻¹ (by simp [Derivation.leibniz_inv, hc]) (by simp [Derivation.leibniz_inv, hc'])

theorem rat_mul (hf : DivExact dt B f) (q : ℚ) : DivExact dt B ((q : Ω) * f) :=
  hf.const_mul q (dt.map_algebraMap q) (fun i => (B i).map_algebraMap q)

theorem rat_mul_iff (dt : Derivation ℚ Ω Ω) (B : I → Derivation ℚ Ω Ω)
    (q : ℚ) (hq : q ≠ 0) (f : Ω) :
    DivExact dt B ((q : Ω) * f) ↔ DivExact dt B f :=
  const_mul_iff dt B q (Rat.cast_ne_zero.mpr hq) (dt.map_algebraMap q)
    (fun i => (B i).map_algebraMap q) f

theorem sum {J : Type*} (s : Finset J) (F : J → Ω)
    (h : ∀ j ∈ s, DivExact dt B (F j)) : DivExact dt B (∑ j ∈ s, F j) :=
  Finset.sum_induction F _ (fun _ _ => add) (zero dt B) h

end DivExact

variable (dt : Derivation ℚ Ω Ω) (B : I → Derivation ℚ Ω Ω)

/-- Vertical derivative dual to the elliptic differential. -/
def verticalChange (x y : Ω) : Derivation ℚ Ω Ω := (2 * y / dt x) • dt

/-- Differentiate the parameters at fixed elliptic coordinate. -/
def horizontalChange (x : Ω) (i : I) : Derivation ℚ Ω Ω := B i - (B i x / dt x) • dt

private theorem dy (D : Derivation ℚ Ω Ω) (x y : Ω)
    (he : y^2 = x^3 + 1) (hy : y ≠ 0) :
    D y = 3 * x^2 * D x / (2 * y) := by
  have h := congrArg D he
  simp only [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero,
    add_zero, nsmul_eq_mul, smul_eq_mul] at h
  norm_num at h
  field_simp
  linear_combination h

theorem verticalChange_x (x y : Ω) (hx : dt x ≠ 0) :
    verticalChange dt x y x = 2 * y := by
  simp [verticalChange, smul_eq_mul, hx]

theorem verticalChange_y (x y : Ω) (he : y^2 = x^3 + 1) (hy : y ≠ 0) (hx : dt x ≠ 0) :
    verticalChange dt x y y = 3 * x^2 := by
  rw [verticalChange, smul_apply, smul_eq_mul, dy dt x y he hy]
  field_simp

omit [Fintype I] in
theorem horizontalChange_x (x : Ω) (hx : dt x ≠ 0) (i : I) :
    horizontalChange dt B x i x = 0 := by
  simp [horizontalChange, smul_eq_mul, hx]

omit [Fintype I] in
theorem horizontalChange_y (x y : Ω) (he : y^2 = x^3 + 1) (hy : y ≠ 0) (hx : dt x ≠ 0)
    (i : I) : horizontalChange dt B x i y = 0 := by
  rw [dy (horizontalChange dt B x i) x y he hy, horizontalChange_x dt B x hx i]
  simp

variable (comm : ∀ i, Function.Commute (B i) dt) (x y : Ω)
  (he : y^2 = x^3 + 1) (hy : y ≠ 0) (hx : dt x ≠ 0)

include comm he hy

omit [Fintype I] in
/-- Closedness of the elliptic differential in pairs of coordinate directions. -/
theorem elliptic_mixed (i : I) :
    B i (dt x / (2 * y)) = dt (B i x / (2 * y)) := by
  have zero2 (D : Derivation ℚ Ω Ω) : D 2 = 0 := by simpa using D.map_natCast 2
  simp only [Derivation.leibniz_div, Derivation.leibniz, smul_eq_mul, zero2, comm i x,
    dy dt x y he hy, dy (B i) x y he hy]
  ring

include hx

/-- Explicit Piola correction. The mixed derivatives cancel in each summand. -/
theorem elliptic_divergence (H : Ω) (s : I → Ω) :
    dt x / (2*y) * (verticalChange dt x y H + ∑ i, horizontalChange dt B x i (s i)) =
      dt (H - ∑ i, B i x / (2*y) * s i) + ∑ i, B i (dt x / (2*y) * s i) := by
  have hv : dt x / (2*y) * verticalChange dt x y H = dt H := by
    rw [verticalChange, smul_apply, smul_eq_mul]
    field_simp
  have hh (i : I) :
      dt x / (2*y) * horizontalChange dt B x i (s i) =
        B i (dt x / (2*y) * s i) - dt (B i x / (2*y) * s i) := by
    rw [horizontalChange, sub_apply, smul_apply, Derivation.leibniz, Derivation.leibniz,
      elliptic_mixed dt B comm x y he hy i]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [mul_add, hv, Finset.mul_sum, map_sub, map_sum]
  simp only [hh, Finset.sum_sub_distrib]
  ring

/-- The pullback test for the elliptic change of coordinate in (13). -/
theorem divExact_change (f : Ω) :
    DivExact (verticalChange dt x y) (horizontalChange dt B x) f ↔
      DivExact dt B (dt x / (2 * y) * f) := by
  constructor
  · rintro ⟨H, s, rfl⟩
    exact ⟨_, _, elliptic_divergence dt B comm x y he hy hx H s⟩
  · rintro ⟨H, s, h⟩
    have hj : dt x / (2*y) ≠ 0 := div_ne_zero hx (mul_ne_zero (by norm_num) hy)
    let r (i : I) := (dt x / (2*y))⁻¹ * s i
    have hr (i : I) : dt x / (2*y) * r i = s i := mul_inv_cancel_left₀ hj _
    refine ⟨H + ∑ i, B i x / (2*y) * r i, r, ?_⟩
    apply mul_left_cancel₀ hj
    rw [h, elliptic_divergence dt B comm x y he hy hx, add_sub_cancel_right]
    simp only [hr]

end EllipticPoints
