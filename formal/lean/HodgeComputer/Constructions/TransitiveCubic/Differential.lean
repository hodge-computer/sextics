import HodgeComputer.Constructions.TransitiveCubic.Covariants
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The universal relative differential identity on the affine cubic chart, proved
directly from the cofactor expansion of `J` without polynomial-table reflection.
The integer covariants use the classical Fisher/SageMath normalization credited
in `Covariants`.
Original cyclic construction by hodgepodgeconjecture; transitive adaptation for fqlx
with OpenAI Codex assistance. -/

noncomputable section
namespace TransitiveCovariants
open MvPolynomial
variable {K : Type*} [CommRing K]

abbrev Affine (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K
local notation "x" => (X (R := K) (0 : Fin 2))
local notation "y" => (X (R := K) (1 : Fin 2))

def Hpoly (a b c d e f : K) : Affine K :=
  H (C a) (C b) (C c) (C d) (C e) (C f) x y 1
def Thetapoly (a b c d e f : K) : Affine K :=
  Theta (C a) (C b) (C c) (C d) (C e) (C f) x y 1
def Jpoly (a b c d e f : K) : Affine K :=
  J (C a) (C b) (C c) (C d) (C e) (C f) x y 1
def Upoly (a b c d e f : K) : Affine K :=
  C a * x ^ 3 + C b * y ^ 3 + C c + C d * x ^ 2 * y + C e * y ^ 2 + C f * x ^ 2

private lemma pderiv_num (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (no_index (OfNat.ofNat n) : Affine K) = 0 := by
  rw [← map_ofNat (C (σ := Fin 2) (R := K)) n, pderiv_C]

private lemma pderiv_symQuad (i : Fin 2) (c11 c12 c13 c22 c23 c33 u1 u2 u3 : Affine K) :
    pderiv i (symQuad c11 c12 c13 c22 c23 c33 u1 u2 u3) =
      symQuad (pderiv i c11) (pderiv i c12) (pderiv i c13)
              (pderiv i c22) (pderiv i c23) (pderiv i c33) u1 u2 u3 +
      2 * symBilin c11 c12 c13 c22 c23 c33 u1 u2 u3 (pderiv i u1) (pderiv i u2) (pderiv i u3) := by
  simp only [symQuad, symBilin, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_num, smul_eq_mul, nsmul_eq_mul]
  ring

private lemma pderiv_linear_const (i : Fin 2) (r : K) (p : Affine K) :
    pderiv i (C r * p) = C r * pderiv i p := by
  rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

private lemma pderiv_num_mul (i : Fin 2) (n : ℕ) [n.AtLeastTwo] (p : Affine K) :
    pderiv i ((no_index (OfNat.ofNat n) : Affine K) * p) =
      (no_index (OfNat.ofNat n) : Affine K) * pderiv i p := by
  rw [Derivation.leibniz, pderiv_num, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

private lemma pderiv_Theta_gen (i : Fin 2) (a b c d e f : K)
    (dm11 dm12 dm13 dm22 dm23 dm33 dU : Affine K)
    (h11 : pderiv i (m11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm11)
    (h12 : pderiv i (m12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm12)
    (h13 : pderiv i (m13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm13)
    (h22 : pderiv i (m22 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm22)
    (h23 : pderiv i (m23 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm23)
    (h33 : pderiv i (m33 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm33)
    (hU : pderiv i (TransitiveCubic.cubic (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dU) :
    pderiv i (Thetapoly a b c d e f) =
      dThetaDir (C a) (C b) (C c) (C d) (C e) (C f) x y 1 dm11 dm12 dm13 dm22 dm23 dm33 dU := by
  have hs4 : TransitiveCubic.s4Numerator (C (σ := Fin 2) a) (C b) (C c) (C d) (C e) (C f) =
      C (TransitiveCubic.s4Numerator a b c d e f) := by
    simp only [TransitiveCubic.s4Numerator, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]
  have hc11 : pderiv i (cof11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) =
      dm22 * m33 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      m22 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * dm33 -
      2 * m23 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * dm23 := by
    simp only [cof11, map_sub, Derivation.leibniz, Derivation.leibniz_pow, h22, h23, h33,
      smul_eq_mul, nsmul_eq_mul]; ring
  have hc12 : pderiv i (cof12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) =
      dm13 * m23 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      m13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * dm23 -
      dm12 * m33 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 -
      m12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * dm33 := by
    simp only [cof12, map_sub, Derivation.leibniz, h12, h13, h23, h33, smul_eq_mul]; ring
  have hc13 : pderiv i (cof13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) =
      dm12 * m23 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      m12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * dm23 -
      dm13 * m22 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 -
      m13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * dm22 := by
    simp only [cof13, map_sub, Derivation.leibniz, h12, h13, h22, h23, smul_eq_mul]; ring
  have hc22 : pderiv i (cof22 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) =
      dm11 * m33 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      m11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * dm33 -
      2 * m13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * dm13 := by
    simp only [cof22, map_sub, Derivation.leibniz, Derivation.leibniz_pow, h11, h13, h33,
      smul_eq_mul, nsmul_eq_mul]; ring
  have hc23 : pderiv i (cof23 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) =
      dm12 * m13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      m12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * dm13 -
      dm11 * m23 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 -
      m11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * dm23 := by
    simp only [cof23, map_sub, Derivation.leibniz, h11, h12, h13, h23, smul_eq_mul]; ring
  have hc33 : pderiv i (cof33 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) =
      dm11 * m22 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      m11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * dm22 -
      2 * m12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * dm12 := by
    simp only [cof33, map_sub, Derivation.leibniz, Derivation.leibniz_pow, h11, h12, h22,
      smul_eq_mul, nsmul_eq_mul]; ring
  have hgx : pderiv i (H0x (C a) (C b) (C c) (C d) (C e) (C f) x y 1) =
      3 * C a * pderiv i (cof11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) +
      2 * C d * pderiv i (cof12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) +
      2 * C f * pderiv i (cof13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) := by
    simp only [H0x, map_add, mul_assoc, pderiv_num_mul, pderiv_linear_const]
  have hgy : pderiv i (H0y (C a) (C b) (C c) (C d) (C e) (C f) x y 1) =
      C d * pderiv i (cof11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) +
      3 * C b * pderiv i (cof22 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) +
      2 * C e * pderiv i (cof23 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) := by
    simp only [H0y, map_add, mul_assoc, pderiv_num_mul, pderiv_linear_const]
  have hgz : pderiv i (H0z (C a) (C b) (C c) (C d) (C e) (C f) x y 1) =
      C f * pderiv i (cof11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) +
      C e * pderiv i (cof22 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) +
      3 * C c * pderiv i (cof33 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) := by
    simp only [H0z, map_add, mul_assoc, pderiv_num_mul, pderiv_linear_const]
  have hH0 : pderiv i (H0 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) =
      dm11 * cof11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      m11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * pderiv i (cof11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) +
      dm12 * cof12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      m12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * pderiv i (cof12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) +
      dm13 * cof13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      m13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 * pderiv i (cof13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) := by
    simp only [H0, map_add, Derivation.leibniz, h11, h12, h13, smul_eq_mul]; ring
  unfold Thetapoly Theta borderedHessian H
  rw [map_sub, map_neg, pderiv_symQuad, hgx, hgy, hgz]
  rw [show 3 * TransitiveCubic.s4Numerator (C a) (C b) (C c) (C d) (C e) (C f) *
      TransitiveCubic.cubic (C a) (C b) (C c) (C d) (C e) (C f) x y 1 *
      (3 * H0 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) =
      9 * (C (TransitiveCubic.s4Numerator a b c d e f) *
        (TransitiveCubic.cubic (C a) (C b) (C c) (C d) (C e) (C f) x y 1 *
          H0 (C a) (C b) (C c) (C d) (C e) (C f) x y 1)) by rw [hs4]; ring]
  rw [pderiv_num_mul, pderiv_linear_const, Derivation.leibniz, hU, hH0, smul_eq_mul, smul_eq_mul,
    ← hs4, hc11, hc12, hc13, hc22, hc23, hc33]
  dsimp only [dThetaDir]
  ring

lemma pderiv_0_Upoly (a b c d e f : K) :
    pderiv 0 (Upoly a b c d e f) = Ux (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  simp only [Upoly, Ux, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, pderiv_X,
    Pi.single_apply, Fin.ext_iff, smul_eq_mul, nsmul_eq_mul]
  norm_num; ring

lemma pderiv_1_Upoly (a b c d e f : K) :
    pderiv 1 (Upoly a b c d e f) = Uy (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  simp only [Upoly, Uy, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, pderiv_X,
    Pi.single_apply, Fin.ext_iff, smul_eq_mul, nsmul_eq_mul]
  norm_num; ring

lemma pderiv_0_Hpoly (a b c d e f : K) :
    pderiv 0 (Hpoly a b c d e f) = 3 * H0x (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  simp only [Hpoly, H, H0, H0x, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33,
    map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, pderiv_num, pderiv_X,
    Pi.single_apply, Fin.ext_iff, smul_eq_mul, nsmul_eq_mul]
  norm_num; ring

lemma pderiv_1_Hpoly (a b c d e f : K) :
    pderiv 1 (Hpoly a b c d e f) = 3 * H0y (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  simp only [Hpoly, H, H0, H0y, cof11, cof12, cof13, cof22, cof23, m11, m12, m13, m22, m23, m33,
    map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, pderiv_num, pderiv_X,
    Pi.single_apply, Fin.ext_iff, smul_eq_mul, nsmul_eq_mul]
  norm_num; ring

lemma pderiv_0_Thetapoly (a b c d e f : K) :
    pderiv 0 (Thetapoly a b c d e f) = ThetaX (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  refine pderiv_Theta_gen 0 a b c d e f (3 * C a) (C d) (C f) 0 0 0
    (Ux (C a) (C b) (C c) (C d) (C e) (C f) x y 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [m11, m12, m13, m22, m23, m33, TransitiveCubic.cubic, Ux,
      map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, pderiv_num, pderiv_X,
      Pi.single_apply, Fin.ext_iff, smul_eq_mul, nsmul_eq_mul, one_pow, mul_one]
    norm_num
  ring

lemma pderiv_1_Thetapoly (a b c d e f : K) :
    pderiv 1 (Thetapoly a b c d e f) = ThetaY (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  refine pderiv_Theta_gen 1 a b c d e f (C d) 0 0 (3 * C b) (C e) 0
    (Uy (C a) (C b) (C c) (C d) (C e) (C f) x y 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [m11, m12, m13, m22, m23, m33, TransitiveCubic.cubic, Uy,
      map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, pderiv_num, pderiv_X,
      Pi.single_apply, Fin.ext_iff, smul_eq_mul, nsmul_eq_mul, one_pow, mul_one]
    norm_num
  ring

/-- The universal polynomial differential identity on the affine cubic chart `z = 1`. -/
theorem relative_identity (a b c d e f : K) :
    let u := Upoly a b c d e f
    let h := Hpoly a b c d e f
    let q := Thetapoly a b c d e f
    let j := Jpoly a b c d e f
    h * (pderiv 0 u * pderiv 1 q - pderiv 1 u * pderiv 0 q) -
      2 * q * (pderiv 0 u * pderiv 1 h - pderiv 1 u * pderiv 0 h) + 3 * j =
    u * (pderiv 0 h * pderiv 1 q - pderiv 1 h * pderiv 0 q) := by
  dsimp only
  rw [pderiv_0_Upoly, pderiv_1_Upoly, pderiv_0_Hpoly, pderiv_1_Hpoly,
      pderiv_0_Thetapoly, pderiv_1_Thetapoly]
  have hJ := J_z_mul (C a) (C b) (C c) (C d) (C e) (C f) x y 1
  have hu : Upoly a b c d e f = TransitiveCubic.cubic (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
    simp only [Upoly, TransitiveCubic.cubic]; ring
  simp only [one_mul, det3] at hJ
  simp only [hu, Hpoly, H, Thetapoly, Jpoly]
  linear_combination 3 * hJ

end TransitiveCovariants
