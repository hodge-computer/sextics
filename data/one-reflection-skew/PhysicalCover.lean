import Proposal.FunctionFieldClearing
import Mathlib.Tactic

/-!
# Physical cover coordinates, divergence-free Piola lift, and Laurent current reduction

This module proves (with zero `sorry`) the exact coordinate and current reductions of
`fqlx` (Discussion #127, Comment 6) and `benediamond` (Discussion #127, Reply 6.4)
directly inside `SkewFunctionField`:

- The canonical `Y0 = 1` chart `(x, r, w, t, z)`, the `U = x^2` quotient, and
  `benediamond`'s physical cover coordinates `(V, r, v, t, z)` where `V = r U = X0 X1 / Y0^2`,
  `v = r⁻¹ + r w = (X0^3 + X1^2 X2) / (X0^2 X1)`, satisfying
  `z^6 + P_phys(V, r, v, t) = 0` and the degree-18 cover relation
  `r^18 + r^12 + (v r - 1)^6 - A_phys * r^15 = 0`.
- The four physical-cover derivations `DV, Dr, Dv, Dt` on `SkewFunctionField`, their exact
  Kronecker-delta action on `(V, r, v, t, y0)`, and their exact implicit `z`-derivatives.
- Four explicit divergence-free lift vectors lifting any four-component physical-cover
  divergence solution to `SkewFunctionField`, proving `hasCertificate_of_cover_divergence`.
- `benediamond`'s pole-free Laurent current `(qr_expl, qv_expl)` cancelling the raw source
  `5 V^2 / (72 r^4 z^11)` up to the single one-row residual
  `5 L_laurent * V^4 / (216 t^2 z^11)`, proving `hasCertificate_of_reduced_residual` and
  its finite-extension trace-descent version `hasCertificate_of_finite_extension_residual`.
-/

set_option autoImplicit false
noncomputable section

namespace OneReflectionSkew

open MvPolynomial HodgeComputer HodgeComputer.Sextic HoldoutConstruction
open scoped BigOperators

/-! ## Helper lemmas for derivations on numerals -/

@[simp] theorem deriv_ofNat (D : Derivation ℤ SkewFunctionField SkewFunctionField)
    (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : SkewFunctionField) = 0 := by
  have h : (OfNat.ofNat n : SkewFunctionField) = (n : SkewFunctionField) := rfl
  rw [h]
  exact D.map_natCast n

theorem deriv_rat_div (D : Derivation ℤ SkewFunctionField SkewFunctionField)
    (a b : SkewFunctionField) (ha : D a = 0) (hb : D b = 0) :
    D (a / b) = 0 := by
  rw [Derivation.leibniz_div, ha, hb]
  simp

theorem skewResidueMap_one_seventh :
    skewResidueMap (C (1 / 7 : ℂ)) = (1 / 7 : SkewFunctionField) := by
  have h7c : (C (1 / 7 : ℂ) : Poly) * (7 : Poly) = 1 := by
    rw [← map_ofNat C 7, ← map_mul]
    norm_num
  have h7m := congrArg skewResidueMap h7c
  rw [map_mul, map_ofNat, map_one] at h7m
  exact eq_one_div_of_mul_eq_one_left h7m

/-! ## Physical cover coordinates inside `SkewFunctionField` -/

/-- Affine chart coordinates on `Y0 = 1`. -/
def x_aff : SkewFunctionField := x0 / y0
def r_cov : SkewFunctionField := x1 / x0
def w_aff : SkewFunctionField := x2 / x0
def t_cov : SkewFunctionField := y1 / y0
def z_cov : SkewFunctionField := y2 / y0

/-- `X`-block reflection quotient coordinate `U = x^2`. -/
def U_aff : SkewFunctionField := x_aff ^ 2

/-- Physical cover coordinates `V = r U` and `v = r⁻¹ + r w` (Reply 6.4). -/
def V_cov : SkewFunctionField := x0 * x1 / y0 ^ 2
def v_cov : SkewFunctionField := (x0 ^ 3 + x1 ^ 2 * x2) / (x0 ^ 2 * x1)

theorem x_aff_ne_zero : x_aff ≠ 0 := div_ne_zero x0_ne_zero y0_ne_zero
theorem r_cov_ne_zero : r_cov ≠ 0 := div_ne_zero x1_ne_zero x0_ne_zero
theorem t_cov_ne_zero : t_cov ≠ 0 := div_ne_zero y1_ne_zero y0_ne_zero
theorem z_cov_ne_zero : z_cov ≠ 0 := div_ne_zero y2_ne_zero y0_ne_zero
theorem V_cov_ne_zero : V_cov ≠ 0 :=
  div_ne_zero (mul_ne_zero x0_ne_zero x1_ne_zero) (pow_ne_zero 2 y0_ne_zero)

theorem V_cov_eq : V_cov = r_cov * U_aff := by
  unfold V_cov r_cov U_aff x_aff
  field_simp [x0_ne_zero, y0_ne_zero]

theorem v_cov_eq : v_cov = 1 / r_cov + r_cov * w_aff := by
  unfold v_cov r_cov w_aff
  field_simp [x0_ne_zero, x1_ne_zero]

/-- Physical cubic coefficients `(A_phys, b_phys, c_phys, d_phys)` in `(r, v, t)`. -/
def A_phys : SkewFunctionField :=
  r_cov ^ 3 + 1 / r_cov ^ 3 + (v_cov * r_cov - 1) ^ 6 / r_cov ^ 15

def b_phys : SkewFunctionField := t_cov * v_cov
def c_phys : SkewFunctionField := (1 / 7 : SkewFunctionField) * t_cov * (1 - t_cov ^ 2)
def d_phys : SkewFunctionField := 1 + t_cov ^ 6

/-- The physical cubic `P_phys(V, r, v, t)` such that `z^6 + P_phys = 0`. -/
def P_phys : SkewFunctionField :=
  A_phys * V_cov ^ 3 + b_phys * V_cov ^ 2 + c_phys * V_cov + d_phys

/-- Partial derivatives of `A_phys(r, v)` with respect to `r` and `v`. -/
def A_phys_r : SkewFunctionField :=
  3 * r_cov ^ 2 - 3 / r_cov ^ 4 +
    (6 * v_cov * r_cov * (v_cov * r_cov - 1) ^ 5 - 15 * (v_cov * r_cov - 1) ^ 6) / r_cov ^ 16

def A_phys_v : SkewFunctionField :=
  6 * (v_cov * r_cov - 1) ^ 5 / r_cov ^ 14

/-- Universal cubic discriminant `disc(a U^3 + b U^2 + c U + d)`. -/
def cubicDisc {K : Type*} [CommRing K] (a b c d : K) : K :=
  18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2

/-- Discriminant of the physical cubic `P_phys(V)` in `SkewFunctionField`. -/
def delta_phys : SkewFunctionField := cubicDisc A_phys b_phys c_phys d_phys

theorem A_phys_eq_homog :
    A_phys = (x0 ^ 6 + x1 ^ 6 + x2 ^ 6) / (x0 ^ 3 * x1 ^ 3) := by
  unfold A_phys r_cov v_cov
  field_simp [x0_ne_zero, x1_ne_zero]
  ring

theorem degree18_cover_eq :
    r_cov ^ 18 + r_cov ^ 12 + (v_cov * r_cov - 1) ^ 6 - A_phys * r_cov ^ 15 = 0 := by
  unfold A_phys
  field_simp [r_cov_ne_zero]
  ring

theorem physical_curve_eq : z_cov ^ 6 + P_phys = 0 := by
  have hF : skewResidueMap HodgeSubmission.F = 0 := skewResidueMap_F
  have hF_exp :
      x0 ^ 6 + x0 ^ 3 * x1 * y0 * y1 +
        x0 * x1 * y0 ^ 3 * y1 * (1 / 7 : SkewFunctionField) -
        x0 * x1 * y0 * y1 ^ 3 * (1 / 7 : SkewFunctionField) +
        x1 ^ 6 + x1 ^ 3 * x2 * y0 * y1 +
        x2 ^ 6 + y0 ^ 6 + y1 ^ 6 + y2 ^ 6 = 0 := by
    simpa only [HodgeSubmission.F, map_add, map_sub, map_mul, map_pow,
      skewResidueMap_one_seventh, x0, x1, x2, y0, y1, y2] using hF
  rw [P_phys, A_phys_eq_homog]
  unfold z_cov b_phys c_phys d_phys V_cov v_cov t_cov
  field_simp [x0_ne_zero, x1_ne_zero, y0_ne_zero]
  linear_combination 7 * hF_exp

theorem A_phys_ne_zero : A_phys ≠ 0 := by
  rw [A_phys_eq_homog]
  apply div_ne_zero _ (mul_ne_zero (pow_ne_zero 3 x0_ne_zero) (pow_ne_zero 3 x1_ne_zero))
  have hnum : x0 ^ 6 + x1 ^ 6 + x2 ^ 6 =
      skewResidueMap (X (0 : Fin 6) ^ 6 + X 1 ^ 6 + X 2 ^ 6) := by
    simp [x0, x1, x2]
  rw [hnum]
  apply skewResidueMap_base_ne_zero _ (X (0 : Fin 5) ^ 6 + X 1 ^ 6 + X 2 ^ 6)
  · simp [skewToUni_X0, skewToUni_X1, skewToUni_X2]
  · intro hz
    have hev := congrArg (MvPolynomial.eval (![1, 1, 0, 1, 0] : Fin 5 → ℂ)) hz
    norm_num at hev

theorem delta_phys_ne_zero : delta_phys ≠ 0 := by
  let Na : Poly := X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6
  let Nb : Poly := X 4 * (X 0 ^ 3 + X 1 ^ 2 * X 2)
  let Nc : Poly := X 4 * (X 3 ^ 2 - X 4 ^ 2) * C (1 / 7 : ℂ)
  let Nd : Poly := X 3 ^ 6 + X 4 ^ 6
  let Dnum : Poly :=
    18 * Na * Nb * Nc * Nd * X 0 * X 1 ^ 2 * X 3 ^ 2 -
      4 * Nb ^ 3 * Nd * X 1 ^ 3 * X 3 ^ 3 +
      Nb ^ 2 * Nc ^ 2 * X 0 ^ 2 * X 1 ^ 4 * X 3 ^ 4 -
      4 * Na * Nc ^ 3 * X 0 ^ 3 * X 1 ^ 3 * X 3 ^ 3 -
      27 * Na ^ 2 * Nd ^ 2
  have hrel : delta_phys = skewResidueMap Dnum / (x0 ^ 6 * x1 ^ 6 * y0 ^ 12) := by
    rw [delta_phys, cubicDisc, A_phys_eq_homog]
    unfold b_phys c_phys d_phys t_cov v_cov
    simp only [Dnum, Na, Nb, Nc, Nd, map_add, map_sub, map_mul, map_pow, map_ofNat,
      skewResidueMap_one_seventh]
    simp only [show skewResidueMap (X (0 : Fin 6)) = x0 from rfl,
      show skewResidueMap (X (1 : Fin 6)) = x1 from rfl,
      show skewResidueMap (X (2 : Fin 6)) = x2 from rfl,
      show skewResidueMap (X (3 : Fin 6)) = y0 from rfl,
      show skewResidueMap (X (4 : Fin 6)) = y1 from rfl]
    field_simp [x0_ne_zero, x1_ne_zero, y0_ne_zero]
  rw [hrel]
  apply div_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 x0_ne_zero)
    (pow_ne_zero 6 x1_ne_zero)) (pow_ne_zero 12 y0_ne_zero))
  let Na5 : Coeff := X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6
  let Nb5 : Coeff := X 4 * (X 0 ^ 3 + X 1 ^ 2 * X 2)
  let Nc5 : Coeff := X 4 * (X 3 ^ 2 - X 4 ^ 2) * C (1 / 7 : ℂ)
  let Nd5 : Coeff := X 3 ^ 6 + X 4 ^ 6
  let Dnum5 : Coeff :=
    18 * Na5 * Nb5 * Nc5 * Nd5 * X 0 * X 1 ^ 2 * X 3 ^ 2 -
      4 * Nb5 ^ 3 * Nd5 * X 1 ^ 3 * X 3 ^ 3 +
      Nb5 ^ 2 * Nc5 ^ 2 * X 0 ^ 2 * X 1 ^ 4 * X 3 ^ 4 -
      4 * Na5 * Nc5 ^ 3 * X 0 ^ 3 * X 1 ^ 3 * X 3 ^ 3 -
      27 * Na5 ^ 2 * Nd5 ^ 2
  apply skewResidueMap_base_ne_zero Dnum Dnum5
  · simp only [Dnum, Dnum5, Na, Na5, Nb, Nb5, Nc, Nc5, Nd, Nd5,
      map_add, map_sub, map_mul, map_pow, map_ofNat,
      skewToUni_X0, skewToUni_X1, skewToUni_X2, skewToUni_X3, skewToUni_X4, skewToUni_C]
  · intro hz
    have hev := congrArg (MvPolynomial.eval (![1, 1, 0, 1, 0] : Fin 5 → ℂ)) hz
    norm_num [Dnum5, Na5, Nb5, Nc5, Nd5] at hev

/-! ## Physical-cover derivations `DV, Dr, Dv, Dt` on `SkewFunctionField` -/

/-- Fibre coordinate derivation `∂_V` holding `(r, v, t, Y0)` fixed. -/
def DV : Derivation ℤ SkewFunctionField SkewFunctionField :=
  (y0 ^ 2 / (2 * x1)) • skewTangent 0 +
    (y0 ^ 2 / (2 * x0)) • skewTangent 1 +
    (x2 * y0 ^ 2 / (2 * x0 * x1)) • skewTangent 2

/-- Base derivation `∂_r` holding `(V, v, t, Y0)` fixed. -/
def Dr : Derivation ℤ SkewFunctionField SkewFunctionField :=
  (-x0 ^ 2 / (2 * x1)) • skewTangent 0 +
    (x0 / 2) • skewTangent 1 +
    ((2 * x0 ^ 3 - 3 * x1 ^ 2 * x2) * x0 / (2 * x1 ^ 3)) • skewTangent 2

/-- Base derivation `∂_v` holding `(V, r, t, Y0)` fixed. -/
def Dv : Derivation ℤ SkewFunctionField SkewFunctionField :=
  (x0 ^ 2 / x1) • skewTangent 2

/-- Base derivation `∂_t` holding `(V, r, v, Y0)` fixed. -/
def Dt : Derivation ℤ SkewFunctionField SkewFunctionField :=
  y0 • skewTangent 4

@[simp] theorem DV_x0 : DV x0 = y0 ^ 2 / (2 * x1) := by
  simp [DV, skewTangent_x0]

@[simp] theorem DV_x1 : DV x1 = y0 ^ 2 / (2 * x0) := by
  simp [DV, skewTangent_x1]

@[simp] theorem DV_x2 : DV x2 = x2 * y0 ^ 2 / (2 * x0 * x1) := by
  simp [DV, skewTangent_x2]

@[simp] theorem DV_y0 : DV y0 = 0 := by
  simp [DV, skewTangent_y0]

@[simp] theorem DV_y1 : DV y1 = 0 := by
  simp [DV, skewTangent_y1]

@[simp] theorem Dr_x0 : Dr x0 = -x0 ^ 2 / (2 * x1) := by
  simp [Dr, skewTangent_x0]

@[simp] theorem Dr_x1 : Dr x1 = x0 / 2 := by
  simp [Dr, skewTangent_x1]

@[simp] theorem Dr_x2 : Dr x2 = (2 * x0 ^ 3 - 3 * x1 ^ 2 * x2) * x0 / (2 * x1 ^ 3) := by
  simp [Dr, skewTangent_x2]

@[simp] theorem Dr_y0 : Dr y0 = 0 := by
  simp [Dr, skewTangent_y0]

@[simp] theorem Dr_y1 : Dr y1 = 0 := by
  simp [Dr, skewTangent_y1]

@[simp] theorem Dv_x0 : Dv x0 = 0 := by
  simp [Dv, skewTangent_x0]

@[simp] theorem Dv_x1 : Dv x1 = 0 := by
  simp [Dv, skewTangent_x1]

@[simp] theorem Dv_x2 : Dv x2 = x0 ^ 2 / x1 := by
  simp [Dv, skewTangent_x2]

@[simp] theorem Dv_y0 : Dv y0 = 0 := by
  simp [Dv, skewTangent_y0]

@[simp] theorem Dv_y1 : Dv y1 = 0 := by
  simp [Dv, skewTangent_y1]

@[simp] theorem Dt_x0 : Dt x0 = 0 := by
  simp [Dt, skewTangent_x0]

@[simp] theorem Dt_x1 : Dt x1 = 0 := by
  simp [Dt, skewTangent_x1]

@[simp] theorem Dt_x2 : Dt x2 = 0 := by
  simp [Dt, skewTangent_x2]

@[simp] theorem Dt_y0 : Dt y0 = 0 := by
  simp [Dt, skewTangent_y0]

@[simp] theorem Dt_y1 : Dt y1 = y0 := by
  simp [Dt, skewTangent_y1]

/-! ### Exact Kronecker-delta action on `(V, r, v, t)` -/

@[simp] theorem DV_V : DV V_cov = 1 := by
  unfold V_cov
  rw [Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [DV_x0, DV_x1, DV_y0, smul_eq_mul, nsmul_eq_mul]
  field_simp [x0_ne_zero, x1_ne_zero, y0_ne_zero]
  ring

@[simp] theorem DV_r : DV r_cov = 0 := by
  unfold r_cov
  rw [Derivation.leibniz_div]
  simp only [DV_x0, DV_x1, smul_eq_mul]
  field_simp [x0_ne_zero, x1_ne_zero]
  ring

@[simp] theorem DV_v : DV v_cov = 0 := by
  unfold v_cov
  rw [Derivation.leibniz_div, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.leibniz_pow, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [DV_x0, DV_x1, DV_x2, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, Nat.cast_ofNat]
  field_simp [x0_ne_zero, x1_ne_zero]
  ring

@[simp] theorem DV_t : DV t_cov = 0 := by
  unfold t_cov
  rw [Derivation.leibniz_div]
  simp [DV_y0, DV_y1]

@[simp] theorem Dr_V : Dr V_cov = 0 := by
  unfold V_cov
  rw [Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [Dr_x0, Dr_x1, Dr_y0, smul_eq_mul, nsmul_eq_mul]
  field_simp [x0_ne_zero, x1_ne_zero, y0_ne_zero]
  ring

@[simp] theorem Dr_r : Dr r_cov = 1 := by
  unfold r_cov
  rw [Derivation.leibniz_div]
  simp only [Dr_x0, Dr_x1, smul_eq_mul]
  field_simp [x0_ne_zero, x1_ne_zero]
  ring

@[simp] theorem Dr_v : Dr v_cov = 0 := by
  unfold v_cov
  rw [Derivation.leibniz_div, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.leibniz_pow, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [Dr_x0, Dr_x1, Dr_x2, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, Nat.cast_ofNat]
  field_simp [x0_ne_zero, x1_ne_zero]
  ring

@[simp] theorem Dr_t : Dr t_cov = 0 := by
  unfold t_cov
  rw [Derivation.leibniz_div]
  simp [Dr_y0, Dr_y1]

@[simp] theorem Dv_V : Dv V_cov = 0 := by
  unfold V_cov
  rw [Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow]
  simp [Dv_x0, Dv_x1, Dv_y0]

@[simp] theorem Dv_r : Dv r_cov = 0 := by
  unfold r_cov
  rw [Derivation.leibniz_div]
  simp [Dv_x0, Dv_x1]

@[simp] theorem Dv_v : Dv v_cov = 1 := by
  unfold v_cov
  rw [Derivation.leibniz_div, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.leibniz_pow, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [Dv_x0, Dv_x1, Dv_x2, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, Nat.cast_ofNat]
  field_simp [x0_ne_zero, x1_ne_zero]
  ring

@[simp] theorem Dv_t : Dv t_cov = 0 := by
  unfold t_cov
  rw [Derivation.leibniz_div]
  simp [Dv_y0, Dv_y1]

@[simp] theorem Dt_V : Dt V_cov = 0 := by
  unfold V_cov
  rw [Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow]
  simp [Dt_x0, Dt_x1, Dt_y0]

@[simp] theorem Dt_r : Dt r_cov = 0 := by
  unfold r_cov
  rw [Derivation.leibniz_div]
  simp [Dt_x0, Dt_x1]

@[simp] theorem Dt_v : Dt v_cov = 0 := by
  unfold v_cov
  rw [Derivation.leibniz_div, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.leibniz_pow, Derivation.leibniz, Derivation.leibniz_pow]
  simp [Dt_x0, Dt_x1, Dt_x2]

@[simp] theorem Dt_t : Dt t_cov = 1 := by
  unfold t_cov
  rw [Derivation.leibniz_div]
  simp only [Dt_y0, Dt_y1, smul_eq_mul]
  field_simp [y0_ne_zero]
  ring

/-! ### Derivatives of the cubic coefficients and implicit `z`-derivatives -/

@[simp] theorem deriv_one_seventh (D : Derivation ℤ SkewFunctionField SkewFunctionField) :
    D (1 / 7 : SkewFunctionField) = 0 :=
  deriv_rat_div D 1 7 D.map_one_eq_zero (deriv_ofNat D 7)

@[simp] theorem DV_A_phys : DV A_phys = 0 := by
  unfold A_phys
  simp [Derivation.leibniz_div, Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.leibniz]

@[simp] theorem DV_b_phys : DV b_phys = 0 := by
  simp [b_phys, Derivation.leibniz]

@[simp] theorem DV_c_phys : DV c_phys = 0 := by
  unfold c_phys
  simp [Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz_pow]

@[simp] theorem DV_d_phys : DV d_phys = 0 := by
  unfold d_phys
  simp [Derivation.leibniz_pow]

theorem Dr_A_phys : Dr A_phys = A_phys_r := by
  unfold A_phys A_phys_r
  simp only [map_add, map_sub, Derivation.leibniz_div, Derivation.leibniz_pow,
    Derivation.leibniz, Dr_r, Dr_v, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    Nat.reduceSub, Nat.cast_ofNat]
  field_simp [r_cov_ne_zero]
  ring

@[simp] theorem Dr_b_phys : Dr b_phys = 0 := by
  simp [b_phys, Derivation.leibniz]

@[simp] theorem Dr_c_phys : Dr c_phys = 0 := by
  unfold c_phys
  simp [Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz_pow]

@[simp] theorem Dr_d_phys : Dr d_phys = 0 := by
  unfold d_phys
  simp [Derivation.leibniz_pow]

theorem Dv_A_phys : Dv A_phys = A_phys_v := by
  unfold A_phys A_phys_v
  simp only [map_add, map_sub, Derivation.leibniz_div, Derivation.leibniz_pow,
    Derivation.leibniz, Dv_r, Dv_v, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    Nat.reduceSub, Nat.cast_ofNat]
  field_simp [r_cov_ne_zero]
  ring

@[simp] theorem Dv_b_phys : Dv b_phys = t_cov := by
  simp [b_phys, Derivation.leibniz]

@[simp] theorem Dv_c_phys : Dv c_phys = 0 := by
  unfold c_phys
  simp [Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz_pow]

@[simp] theorem Dv_d_phys : Dv d_phys = 0 := by
  unfold d_phys
  simp [Derivation.leibniz_pow]

@[simp] theorem Dt_A_phys : Dt A_phys = 0 := by
  unfold A_phys
  simp [Derivation.leibniz_div, Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.leibniz]

@[simp] theorem Dt_b_phys : Dt b_phys = v_cov := by
  simp [b_phys, Derivation.leibniz]

theorem Dt_c_phys : Dt c_phys = (1 - 3 * t_cov ^ 2) / 7 := by
  unfold c_phys
  simp only [Derivation.leibniz, map_sub, Derivation.leibniz_pow, Dt_t,
    deriv_one_seventh, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    Nat.reduceSub, Nat.cast_ofNat]
  ring

theorem Dt_d_phys : Dt d_phys = 6 * t_cov ^ 5 := by
  unfold d_phys
  simp only [map_add, Derivation.map_one_eq_zero, Derivation.leibniz_pow, Dt_t,
    smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, Nat.cast_ofNat]
  ring

/-- General implicit derivative of `z_cov` from `z_cov ^ 6 + P_phys = 0`. -/
theorem deriv_z_cov_of_P (D : Derivation ℤ SkewFunctionField SkewFunctionField) :
    D z_cov = -D P_phys / (6 * z_cov ^ 5) := by
  have h0 := congrArg D physical_curve_eq
  rw [map_add, map_zero, Derivation.leibniz_pow] at h0
  simp only [smul_eq_mul, nsmul_eq_mul] at h0
  norm_num at h0
  have hz6 : (6 : SkewFunctionField) * z_cov ^ 5 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 5 z_cov_ne_zero)
  rw [eq_div_iff hz6]
  linear_combination h0

theorem DV_z_cov :
    DV z_cov = -(3 * A_phys * V_cov ^ 2 + 2 * b_phys * V_cov + c_phys) / (6 * z_cov ^ 5) := by
  rw [deriv_z_cov_of_P]
  congr 1
  unfold P_phys
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, DV_A_phys, DV_b_phys,
    DV_c_phys, DV_d_phys, DV_V, smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

theorem Dr_z_cov :
    Dr z_cov = -(A_phys_r * V_cov ^ 3) / (6 * z_cov ^ 5) := by
  rw [deriv_z_cov_of_P]
  congr 1
  unfold P_phys
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Dr_A_phys, Dr_b_phys,
    Dr_c_phys, Dr_d_phys, Dr_V, smul_eq_mul, nsmul_eq_mul]
  ring

theorem Dv_z_cov :
    Dv z_cov = -(A_phys_v * V_cov ^ 3 + t_cov * V_cov ^ 2) / (6 * z_cov ^ 5) := by
  rw [deriv_z_cov_of_P]
  congr 1
  unfold P_phys
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Dv_A_phys, Dv_b_phys,
    Dv_c_phys, Dv_d_phys, Dv_V, smul_eq_mul, nsmul_eq_mul]
  ring

theorem Dt_z_cov :
    Dt z_cov = -(v_cov * V_cov ^ 2 + (1 - 3 * t_cov ^ 2) / 7 * V_cov + 6 * t_cov ^ 5) /
      (6 * z_cov ^ 5) := by
  rw [deriv_z_cov_of_P]
  congr 1
  unfold P_phys
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Dt_A_phys, Dt_b_phys,
    Dt_c_phys, Dt_d_phys, Dt_V, smul_eq_mul, nsmul_eq_mul]
  ring

/-! ## Divergence-free Piola lift from the physical cover to the affine cone -/

/-- Exact divergence-free lift mapping a four-component physical-cover field
`(qV, qr, qv, qt)` to a five-component tangent field on `SkewFunctionField`. -/
def liftCoverField (qV qr qv qt : SkewFunctionField) : Fin 5 → SkewFunctionField :=
  ![(x1 / (x0 ^ 3 * y0 ^ 2)) * qV + (-x1 / (x0 * y0 ^ 4)) * qr,
    (x1 ^ 2 / (x0 ^ 4 * y0 ^ 2)) * qV + (x1 ^ 2 / (x0 ^ 2 * y0 ^ 4)) * qr,
    (x1 * x2 / (x0 ^ 4 * y0 ^ 2)) * qV +
      ((2 * x0 ^ 3 - 3 * x1 ^ 2 * x2) / (x0 ^ 2 * x1 * y0 ^ 4)) * qr +
      (2 * x1 / (x0 * y0 ^ 4)) * qv,
    0,
    (2 * x1 ^ 2 / (x0 ^ 3 * y0 ^ 3)) * qt]

/-- Exact divergence transfer: all coefficient divergences cancel identically, leaving
the single Jacobian factor `2 x1^2 / (x0^3 y0^4)`. -/
theorem liftCoverField_divergence (qV qr qv qt : SkewFunctionField) :
    ∑ i : Fin 5, skewTangent i (liftCoverField qV qr qv qt i) =
      (2 * x1 ^ 2 / (x0 ^ 3 * y0 ^ 4)) * (DV qV + Dr qr + Dv qv + Dt qt) := by
  rw [Fin.sum_univ_five]
  simp only [liftCoverField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_add, map_zero, Derivation.leibniz, Derivation.leibniz_div, Derivation.leibniz_pow,
    map_sub, map_neg, smul_eq_mul, nsmul_eq_mul, deriv_ofNat,
    skewTangent_x0, skewTangent_x1, skewTangent_x2, skewTangent_y0]
  simp only [DV, Dr, Dv, Dt, add_apply, smul_apply, smul_eq_mul]
  norm_num
  field_simp [x0_ne_zero, x1_ne_zero, y0_ne_zero]
  ring

/-- Raw physical-cover source `5 V^2 / (72 r^4 z^11)` lifts to the exact cone source
`5 x0^3 y0^3 / (36 y2^11)`. -/
theorem cover_source_lift :
    (2 * x1 ^ 2 / (x0 ^ 3 * y0 ^ 4)) * (5 * V_cov ^ 2 / (72 * r_cov ^ 4 * z_cov ^ 11)) =
      5 * x0 ^ 3 * y0 ^ 3 / (36 * y2 ^ 11) := by
  unfold V_cov r_cov z_cov
  field_simp [x0_ne_zero, x1_ne_zero, y0_ne_zero, y2_ne_zero]
  ring

/-- **Physical-cover-to-certificate bridge**: solving the four-variable divergence equation
for `5 V^2 / (72 r^4 z^11)` yields `HodgeComputer.HasCertificate`. -/
theorem hasCertificate_of_cover_divergence (qV qr qv qt : SkewFunctionField)
    (hdiv : DV qV + Dr qr + Dv qv + Dt qt = 5 * V_cov ^ 2 / (72 * r_cov ^ 4 * z_cov ^ 11)) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  apply hasCertificate_of_cone_divergence (liftCoverField qV qr qv qt)
  rw [liftCoverField_divergence, hdiv, cover_source_lift]

/-! ## `benediamond` Reply 6.4: Pole-free Laurent current reduction to one-row residual -/

/-- Five-term Laurent polynomial `K(r, v) = 90 ∑_{k=0}^4 C(4,k) (-1)^{4-k} v^k r^{k-16} / (k-16)`
satisfying `∂_r K = 90 (v r - 1)^4 / r^17`. -/
def K_laurent : SkewFunctionField :=
  -(15 / 2 : SkewFunctionField) * v_cov ^ 4 / r_cov ^ 12 +
    (360 / 13 : SkewFunctionField) * v_cov ^ 3 / r_cov ^ 13 -
    (270 / 7 : SkewFunctionField) * v_cov ^ 2 / r_cov ^ 14 +
    24 * v_cov / r_cov ^ 15 -
    (45 / 8 : SkewFunctionField) / r_cov ^ 16

theorem Dr_K_laurent :
    Dr K_laurent = 90 * (v_cov * r_cov - 1) ^ 4 / r_cov ^ 17 := by
  have h15 : Dr (15 / 2 : SkewFunctionField) = 0 :=
    deriv_rat_div Dr 15 2 (deriv_ofNat Dr 15) (deriv_ofNat Dr 2)
  have h360 : Dr (360 / 13 : SkewFunctionField) = 0 :=
    deriv_rat_div Dr 360 13 (deriv_ofNat Dr 360) (deriv_ofNat Dr 13)
  have h270 : Dr (270 / 7 : SkewFunctionField) = 0 :=
    deriv_rat_div Dr 270 7 (deriv_ofNat Dr 270) (deriv_ofNat Dr 7)
  have h45 : Dr (45 / 8 : SkewFunctionField) = 0 :=
    deriv_rat_div Dr 45 8 (deriv_ofNat Dr 45) (deriv_ofNat Dr 8)
  unfold K_laurent
  simp only [map_add, map_sub, map_neg, Derivation.leibniz_div, Derivation.leibniz,
    Derivation.leibniz_pow, Dr_r, Dr_v, h15, h360, h270, h45, deriv_ofNat,
    smul_eq_mul, nsmul_eq_mul]
  norm_num
  field_simp [r_cov_ne_zero]
  ring

/-- Pole-free Laurent scalar `L(r, v) = A_r K - 3 r^{-4} A_v^2 = A_r H` (Reply 6.4). -/
def L_laurent : SkewFunctionField :=
  A_phys_r * K_laurent - 3 / r_cov ^ 4 * A_phys_v ^ 2

@[simp] theorem DV_A_phys_r : DV A_phys_r = 0 := by
  unfold A_phys_r
  simp [Derivation.leibniz_div, Derivation.leibniz_pow, Derivation.leibniz]

@[simp] theorem DV_A_phys_v : DV A_phys_v = 0 := by
  unfold A_phys_v
  simp [Derivation.leibniz_div, Derivation.leibniz_pow, Derivation.leibniz]

@[simp] theorem DV_K_laurent : DV K_laurent = 0 := by
  have h15 : DV (15 / 2 : SkewFunctionField) = 0 :=
    deriv_rat_div DV 15 2 (deriv_ofNat DV 15) (deriv_ofNat DV 2)
  have h360 : DV (360 / 13 : SkewFunctionField) = 0 :=
    deriv_rat_div DV 360 13 (deriv_ofNat DV 360) (deriv_ofNat DV 13)
  have h270 : DV (270 / 7 : SkewFunctionField) = 0 :=
    deriv_rat_div DV 270 7 (deriv_ofNat DV 270) (deriv_ofNat DV 7)
  have h45 : DV (45 / 8 : SkewFunctionField) = 0 :=
    deriv_rat_div DV 45 8 (deriv_ofNat DV 45) (deriv_ofNat DV 8)
  unfold K_laurent
  simp [Derivation.leibniz_div, Derivation.leibniz_pow, Derivation.leibniz,
    h15, h360, h270, h45]

@[simp] theorem DV_L_laurent : DV L_laurent = 0 := by
  unfold L_laurent
  simp [Derivation.leibniz_div, Derivation.leibniz_pow, Derivation.leibniz]

/-- Explicit pole-free `r`-component of `benediamond`'s reduced current. -/
def qr_expl : SkewFunctionField :=
  K_laurent * V_cov / (36 * t_cov ^ 2 * z_cov ^ 5)

/-- Explicit pole-free `v`-component of `benediamond`'s reduced current. -/
def qv_expl : SkewFunctionField :=
  1 / (12 * r_cov ^ 4 * t_cov * z_cov ^ 5) -
    (v_cov * r_cov - 1) ^ 5 * V_cov / (2 * r_cov ^ 18 * t_cov ^ 2 * z_cov ^ 5)

/-- Exact divergence of `(0, qr_expl, qv_expl, 0)` on the physical cover:
all `1/z^5` terms and all `A_r` poles cancel identically, leaving the raw source
plus the single one-row residual `5 L_laurent V^4 / (216 t^2 z^11)`. -/
theorem expl_current_divergence :
    Dr qr_expl + Dv qv_expl =
      5 * V_cov ^ 2 / (72 * r_cov ^ 4 * z_cov ^ 11) +
        5 * L_laurent * V_cov ^ 4 / (216 * t_cov ^ 2 * z_cov ^ 11) := by
  have hDr : Dr qr_expl =
      (90 * (v_cov * r_cov - 1) ^ 4 / r_cov ^ 17) * V_cov / (36 * t_cov ^ 2 * z_cov ^ 5) +
        5 * (K_laurent * V_cov * (A_phys_r * V_cov ^ 3)) / (216 * t_cov ^ 2 * z_cov ^ 11) := by
    unfold qr_expl
    rw [Derivation.leibniz_div, Derivation.leibniz, Dr_K_laurent, Dr_V]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, deriv_ofNat, Dr_t, Dr_z_cov,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
    field_simp [r_cov_ne_zero, t_cov_ne_zero, z_cov_ne_zero]
    ring
  have hDv : Dv qv_expl =
      -(5 * (v_cov * r_cov - 1) ^ 4 * r_cov) * V_cov / (2 * r_cov ^ 18 * t_cov ^ 2 * z_cov ^ 5) +
        5 * (1 / (12 * r_cov ^ 4 * t_cov) - (v_cov * r_cov - 1) ^ 5 * V_cov /
          (2 * r_cov ^ 18 * t_cov ^ 2)) * (A_phys_v * V_cov ^ 3 + t_cov * V_cov ^ 2) /
          (6 * z_cov ^ 11) := by
    unfold qv_expl
    rw [map_sub, Derivation.leibniz_div, Derivation.leibniz_div]
    simp only [Derivation.map_one_eq_zero, Derivation.leibniz, Derivation.leibniz_pow,
      map_sub, deriv_ofNat, Dv_r, Dv_v, Dv_t, Dv_V, Dv_z_cov,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
    field_simp [r_cov_ne_zero, t_cov_ne_zero, z_cov_ne_zero]
    ring
  rw [hDr, hDv]
  unfold L_laurent A_phys_v
  field_simp [r_cov_ne_zero, t_cov_ne_zero, z_cov_ne_zero]
  ring

/-- The exact one-row residual source in `(V, r, v, t, z)` after subtracting
`benediamond`'s pole-free Laurent current. -/
def reducedResidualSource : SkewFunctionField :=
  5 * L_laurent * V_cov ^ 4 / (216 * t_cov ^ 2 * z_cov ^ 11)

/-- **Reduced-residual-to-certificate bridge**: any `(pV, pr, pv, pt)` in
`SkewFunctionField` cancelling `reducedResidualSource` yields
`HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`. -/
theorem hasCertificate_of_reduced_residual (pV pr pv pt : SkewFunctionField)
    (hres : DV pV + Dr pr + Dv pv + Dt pt = reducedResidualSource) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  apply hasCertificate_of_cover_divergence (-pV) (qr_expl - pr) (qv_expl - pv) (-pt)
  simp only [map_neg, map_sub]
  have hexpl := expl_current_divergence
  unfold reducedResidualSource at hres
  linear_combination hexpl - hres

/-- **Finite-extension descent for the reduced residual**: any solution `(pV, pr, pv, pt)`
in an arbitrary finite field extension `L / SkewFunctionField` (such as `fqlx`'s quartic
twisted-companion cover) with compatible extended derivations descends via normalized trace
to `SkewFunctionField`, and hence to `HodgeComputer.HasCertificate`. -/
theorem hasCertificate_of_finite_extension_residual
    {L : Type*} [Field L] [Algebra SkewFunctionField L]
    [FiniteDimensional SkewFunctionField L]
    (DV' Dr' Dv' Dt' : Derivation ℤ L L)
    (hV : ∀ x, DV' (algebraMap SkewFunctionField L x) = algebraMap SkewFunctionField L (DV x))
    (hr : ∀ x, Dr' (algebraMap SkewFunctionField L x) = algebraMap SkewFunctionField L (Dr x))
    (hv : ∀ x, Dv' (algebraMap SkewFunctionField L x) = algebraMap SkewFunctionField L (Dv x))
    (ht : ∀ x, Dt' (algebraMap SkewFunctionField L x) = algebraMap SkewFunctionField L (Dt x))
    (pV pr pv pt : L)
    (hres : DV' pV + Dr' pr + Dv' pv + Dt' pt =
      algebraMap SkewFunctionField L reducedResidualSource) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  apply hasCertificate_of_reduced_residual
    (Algebra.normalizedTrace SkewFunctionField L pV)
    (Algebra.normalizedTrace SkewFunctionField L pr)
    (Algebra.normalizedTrace SkewFunctionField L pv)
    (Algebra.normalizedTrace SkewFunctionField L pt)
  rw [← finiteNormalizedTrace_derivation DV DV' hV pV,
    ← finiteNormalizedTrace_derivation Dr Dr' hr pr,
    ← finiteNormalizedTrace_derivation Dv Dv' hv pv,
    ← finiteNormalizedTrace_derivation Dt Dt' ht pt,
    ← map_add, ← map_add, ← map_add, hres,
    Algebra.normalizedTrace_algebraMap_apply_eq_self]

end OneReflectionSkew
