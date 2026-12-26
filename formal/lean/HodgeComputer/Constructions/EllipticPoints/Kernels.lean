import HodgeComputer.Constructions.EllipticPoints.Statements

/-!
# Moving poles on the fixed elliptic curve

This is the even projection of (18)–(20) of Diamond and Burns. Taking the
even part replaces (y + Y)/(x - X) by Y/(x - X). The missing odd part has
no effect on the target. Both the affine and the simple-pole coefficients
are kept until the divergence has been taken.
-/

noncomputable section
namespace EllipticPoints
open RatFunc
variable {K : Type} [Field K] [CharZero K] {I : Type}
  {d : I → Derivation ℚ K K} {dx : Derivation ℚ (RatFunc K) (RatFunc K)}
  {B : I → Derivation ℚ (RatFunc K) (RatFunc K)}

theorem op_sum {J : Type} (dx : Derivation ℚ (RatFunc K) (RatFunc K))
    (s : Finset J) (h : J → RatFunc K) :
    op dx (∑ j ∈ s, h j) = ∑ j ∈ s, op dx (h j) := by
  simp only [op, map_sum, Finset.mul_sum, Finset.sum_add_distrib]

theorem op_add (dx : Derivation ℚ (RatFunc K) (RatFunc K)) (u v : RatFunc K) :
    op dx (u + v) = op dx u + op dx v := by
  simp only [op, map_add]
  ring

variable (F : Frame d dx B)
include F

theorem Frame.base_op (i : I) (u : RatFunc K) : B i (op dx u) = op dx (B i u) := by
  simp only [op, map_add, Derivation.leibniz, smul_eq_mul, Derivation.leibniz_pow, F.bx,
    (F.comm i) u, Derivation.map_one_eq_zero, mul_zero, smul_zero, add_zero]
  have h2 : B i 2 = 0 := by rw [show (2 : RatFunc K) = 1+1 by norm_num, map_add]; simp
  have h3 : B i 3 = 0 := by rw [show (3 : RatFunc K) = 2+1 by norm_num, map_add, h2]; simp
  simp [h2, h3]

private theorem kernel_derivative (i : I) (a y w : K)
    (hy : y ^ 2 = a ^ 3 + 1) (h : y ≠ 0) :
    B i (C (y * w) / (X - C a)) =
      op dx (-C (w * d i a / (2*y)) / (X - C a)) +
      (X - C a) * C (w * d i a / (2*y)) + C (y * d i w) / (X - C a) := by
  have rel := congrArg (fun z => d i z) hy
  simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_add,
    Derivation.map_one_eq_zero, add_zero] at rel
  have dy : d i y = 3 * a ^ 2 * d i a / (2 * y) := by
    apply (eq_div_iff (by exact mul_ne_zero (by norm_num) h)).mpr
    norm_num at rel
    linear_combination rel
  have den : (X : RatFunc K) - C a ≠ 0 := by
    simpa only [map_sub, algebraMap_X, algebraMap_C] using
      RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)
  have cy : (C y : RatFunc K) ≠ 0 := (map_ne_zero_iff C C_injective).mpr h
  have hy' : (C y : RatFunc K)^2 = C a ^ 3 + 1 := by
    rw [← map_pow, hy, map_add, map_pow, map_one]
  simp only [op, Derivation.leibniz_div, smul_eq_mul, F.bc, F.c, map_neg,
    map_sub, F.bx, F.x, Derivation.leibniz, dy]
  simp only [map_add, map_mul, map_div₀, map_pow, map_ofNat, zero_sub, sub_zero,
    mul_zero, neg_zero]
  field_simp
  linear_combination 2 * C w * C (d i a) * hy'

variable [Fintype I]

omit F in
def pairing (d : I → Derivation ℚ K K) (a y : K) (w : I → K) : K :=
  (∑ i, w i * d i a) / (2 * y)

/-- The even kernel for a point, multiplied by an arbitrary vector field.
The last numerator records precisely the failure of the field to be closed. -/
theorem Frame.kernel_sum (a y : K) (w : I → K) (hy : y ^ 2 = a ^ 3 + 1) (h : y ≠ 0) :
    (∑ i, B i (C (y * w i) / (X - C a))) =
      op dx (-C (pairing d a y w) / (X - C a)) +
      (X - C a) * C (pairing d a y w) + C (y * ∑ i, d i (w i)) / (X - C a) := by
  simp only [kernel_derivative F _ a y _ hy h, Finset.sum_add_distrib, ← op_sum]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, ← map_sum, pairing]

omit F

/-- The right side of the even projection of (16), with arbitrary target. -/
def divergences (dx : Derivation ℚ (RatFunc K) (RatFunc K))
    (B : I → Derivation ℚ (RatFunc K) (RatFunc K)) : AddSubgroup (RatFunc K) where
  carrier := {g | ∃ (h : RatFunc K) (s : I → RatFunc K), g = op dx h + ∑ i, B i (s i)}
  zero_mem' := ⟨0, fun _ => 0, by simp [op]⟩
  add_mem' := by
    rintro _ _ ⟨h, s, rfl⟩ ⟨k, t, rfl⟩
    exact ⟨h+k, fun i => s i + t i, by simp only [op_add, map_add, Finset.sum_add_distrib]; ring⟩
  neg_mem' := by
    rintro _ ⟨h, s, rfl⟩
    exact ⟨-h, fun i => -s i, by simp only [op, map_neg, Finset.sum_neg_distrib]; ring⟩

include F

private theorem scale_divergence {g : RatFunc K} (hg : g ∈ divergences dx B)
    (c : K) (hc : ∀ i, d i c = 0) : C c * g ∈ divergences dx B := by
  obtain ⟨h, s, rfl⟩ := hg
  refine ⟨C c * h, fun i => C c * s i, ?_⟩
  simp only [op, Derivation.leibniz, smul_eq_mul, F.c, F.bc, hc, map_zero,
    mul_zero, add_zero, mul_add, Finset.mul_sum]
  ring

private theorem linear_divergence (a y : K) (w : I → K) (hy : y ^ 2 = a ^ 3 + 1)
    (h : y ≠ 0) (hw : ∑ i, d i (w i) = 0) :
    (X - C a) * C (pairing d a y w) ∈ divergences dx B := by
  refine ⟨-(-C (pairing d a y w) / (X - C a)), fun i => C (y * w i) / (X - C a), ?_⟩
  rw [F.kernel_sum a y w hy h, hw]
  simp only [op, map_neg, mul_zero, map_zero, zero_div]
  ring

omit F [Fintype I] in
private theorem cube_constant (D : Derivation ℚ K K) {r : K} (hr : r ^ 3 = 1) :
    D r = 0 := by
  have h := congrArg (fun x => D x) hr
  have hn : r ≠ 0 := by rintro rfl; norm_num at hr
  norm_num [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, hn] at h
  exact h

/-- Subtract the rotated kernel from a scalar multiple of the original.
The x-term cancels and the remaining scalar is the required point term. -/
theorem Frame.point_divergence (r : K) (hr : r ^ 3 = 1) (hr1 : r ≠ 1)
    (a y : K) (w : I → K) (hy : y ^ 2 = a ^ 3 + 1) (h : y ≠ 0)
    (hw : ∑ i, d i (w i) = 0) :
    C (a / (2 * y) * ∑ i, w i * d i a) ∈ divergences dx B := by
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have hn : r - r^2 ≠ 0 := by
    rw [show r - r^2 = r * (1 - r) by ring]
    exact mul_ne_zero hr0 (sub_ne_zero.mpr hr1.symm)
  have hrot : y ^ 2 = (r * a) ^ 3 + 1 := by rw [mul_pow, hr, one_mul, hy]
  have rot : pairing d (r * a) y w = r * pairing d a y w := by
    simp only [pairing, Derivation.leibniz, smul_eq_mul, cube_constant _ hr,
      mul_zero, add_zero, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hp := (divergences dx B).sub_mem (linear_divergence F _ _ w hrot h hw)
    (scale_divergence F (linear_divergence F _ _ w hy h hw) r (fun i => cube_constant _ hr))
  have hc : ∀ i, d i (r - r ^ 2)⁻¹ = 0 := by
    intro i
    simp [Derivation.leibniz_inv, Derivation.leibniz_pow, cube_constant _ hr]
  have hh := scale_divergence F hp _ hc
  rw [rot, map_mul, map_mul, show
    (X - C r * C a) * (C r * C (pairing d a y w)) -
      C r * ((X - C a) * C (pairing d a y w)) =
      C (r - r^2) * C (a / (2 * y) * ∑ i, w i * d i a) by
        simp only [pairing, map_sub, map_pow, map_div₀, map_mul]
        ring, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul] at hh
  exact hh

omit F [Fintype I] in
private theorem rotation_exists [IsAlgClosed K] : ∃ r : K, r^3 = 1 ∧ r ≠ 1 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : K) (by decide : 0 < 2)
  refine ⟨(u-1)/2, ?_, ?_⟩
  · linear_combination (u-3)/8 * hu
  · intro he
    have e : u = 3 := by linear_combination 2 * he
    rw [e] at hu
    norm_num at hu

theorem Frame.sufficient [IsAlgClosed K] {f : K} (m : Moving d f) : EvenExact dx B f := by
  obtain ⟨J, inst, a, y, v, w, hy, h, hw, rfl⟩ := m
  obtain ⟨r, hr, hr1⟩ := rotation_exists (K := K)
  change C _ ∈ divergences dx B
  rw [map_add, map_sum, map_sum]
  refine (divergences dx B).add_mem ⟨0, fun i => C (v i), ?_⟩ ?_
  · simp [op, F.bc]
  · exact (divergences dx B).sum_mem fun j _ =>
      F.point_divergence r hr hr1 _ _ _ (hy j) (h j) (hw j)

end EllipticPoints
