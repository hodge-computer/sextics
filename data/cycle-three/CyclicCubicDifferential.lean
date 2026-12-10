import Proposal.CyclicCubicCovariants
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The universal relative differential identity on the affine cubic chart,
proved directly from the cofactor and Euler expansion `three_z_mul_J`.
The integer covariants use the classical Fisher/SageMath normalization credited
in `CyclicCubicCovariants`.
Prepared with OpenAI Codex assistance for hodgepodgeconjecture. -/

noncomputable section
namespace CycleCovariants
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
  C a * x ^ 3 + C b * y ^ 3 + C c + C d * x ^ 2 * y + C e * y ^ 2 + C f * x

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

private lemma pderiv_H_gen (i : Fin 2) (a b c d e f : K)
    (dm11 dm12 dm13 dm22 dm23 dm33 : Affine K)
    (h11 : pderiv i (m11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm11)
    (h12 : pderiv i (m12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm12)
    (h13 : pderiv i (m13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm13)
    (h22 : pderiv i (m22 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm22)
    (h23 : pderiv i (m23 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm23)
    (h33 : pderiv i (m33 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm33) :
    pderiv i (Hpoly a b c d e f) =
      dm11 * cof11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      2 * dm12 * cof12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      2 * dm13 * cof13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      dm22 * cof22 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      2 * dm23 * cof23 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 +
      dm33 * cof33 (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  simp only [Hpoly, H, cof11, cof12, cof13, cof22, cof23, cof33,
    map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    h11, h12, h13, h22, h23, h33, smul_eq_mul, nsmul_eq_mul]
  ring

private lemma pderiv_Theta_gen (i : Fin 2) (a b c d e f : K)
    (dm11 dm12 dm13 dm22 dm23 dm33 dgx dgy dgz dU dH : Affine K)
    (h11 : pderiv i (m11 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm11)
    (h12 : pderiv i (m12 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm12)
    (h13 : pderiv i (m13 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm13)
    (h22 : pderiv i (m22 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm22)
    (h23 : pderiv i (m23 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm23)
    (h33 : pderiv i (m33 (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dm33)
    (hgx : pderiv i (gHx (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dgx)
    (hgy : pderiv i (gHy (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dgy)
    (hgz : pderiv i (gHz (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dgz)
    (hU : pderiv i (CycleCubic.cubic (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dU)
    (hH : pderiv i (H (C a) (C b) (C c) (C d) (C e) (C f) x y 1) = dH) :
    pderiv i (Thetapoly a b c d e f) =
      dThetaDir (C a) (C b) (C c) (C d) (C e) (C f) x y 1
        dm11 dm12 dm13 dm22 dm23 dm33 dgx dgy dgz dU dH := by
  have hs4 : CycleCubic.s4 (C (σ := Fin 2) a) (C b) (C c) (C d) (C e) (C f) =
      C (CycleCubic.s4 a b c d e f) := by
    simp only [CycleCubic.s4, map_add, map_mul, map_pow]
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
  dsimp only [Thetapoly, Theta, borderedHessian, dThetaDir]
  rw [map_sub, map_neg, pderiv_symQuad, hc11, hc12, hc13, hc22, hc23, hc33, hgx, hgy, hgz, hs4]
  simp only [Derivation.leibniz, pderiv_num, pderiv_C, hU, hH, smul_eq_mul]
  ring

private lemma dThetaDir_cyc (a b c d e f u v w : K)
    (dm11 dm12 dm13 dm22 dm23 dm33 dgx dgy dgz dU dH : K) :
    dThetaDir b c a e f d v w u dm22 dm23 dm12 dm33 dm13 dm11 dgy dgz dgx dU dH =
      dThetaDir a b c d e f u v w dm11 dm12 dm13 dm22 dm23 dm33 dgx dgy dgz dU dH := by
  have hs4 : CycleCubic.s4 b c a e f d = CycleCubic.s4 a b c d e f := by simp only [CycleCubic.s4]; ring
  have hU : CycleCubic.cubic b c a e f d v w u = CycleCubic.cubic a b c d e f u v w := by
    simp only [CycleCubic.cubic]; ring
  have hH : H b c a e f d v w u = H a b c d e f u v w := by
    simp only [H, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33]; ring
  have hm11 : m11 b c a e f d v w u = m22 a b c d e f u v w := rfl
  have hm12 : m12 b c a e f d v w u = m23 a b c d e f u v w := rfl
  have hm13 : m13 b c a e f d v w u = m12 a b c d e f u v w := rfl
  have hm22 : m22 b c a e f d v w u = m33 a b c d e f u v w := rfl
  have hm23 : m23 b c a e f d v w u = m13 a b c d e f u v w := rfl
  have hm33 : m33 b c a e f d v w u = m11 a b c d e f u v w := rfl
  have hc11 : cof11 b c a e f d v w u = cof22 a b c d e f u v w := by
    simp only [cof11, cof22, hm22, hm33, hm23]; ring
  have hc12 : cof12 b c a e f d v w u = cof23 a b c d e f u v w := by
    simp only [cof12, cof23, hm13, hm23, hm12, hm33]; ring
  have hc13 : cof13 b c a e f d v w u = cof12 a b c d e f u v w := by
    simp only [cof13, cof12, hm12, hm23, hm13, hm22]; ring
  have hc22 : cof22 b c a e f d v w u = cof33 a b c d e f u v w := by
    simp only [cof22, cof33, hm11, hm33, hm13]; ring
  have hc23 : cof23 b c a e f d v w u = cof13 a b c d e f u v w := by
    simp only [cof23, cof13, hm12, hm13, hm11, hm23]; ring
  have hc33 : cof33 b c a e f d v w u = cof11 a b c d e f u v w := by
    simp only [cof33, cof11, hm11, hm22, hm12]
  have hg1 : gHx b c a e f d v w u = gHy a b c d e f u v w := rfl
  have hg2 : gHy b c a e f d v w u = gHz a b c d e f u v w := rfl
  have hg3 : gHz b c a e f d v w u = gHx a b c d e f u v w := rfl
  dsimp only [dThetaDir]
  rw [hs4, hU, hH, hm11, hm12, hm13, hm22, hm23, hm33,
    hc11, hc12, hc13, hc22, hc23, hc33, hg1, hg2, hg3]
  simp only [symQuad, symBilin]
  ring

private lemma pderiv0_Upoly (a b c d e f : K) :
    pderiv 0 (Upoly a b c d e f) = Ux (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  simp only [Upoly, Ux, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_C, pderiv_X, Pi.single_apply, smul_eq_mul, nsmul_eq_mul]
  norm_num; ring

private lemma pderiv1_Upoly (a b c d e f : K) :
    pderiv 1 (Upoly a b c d e f) = Uy (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  simp only [Upoly, Uy, Ux, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_C, pderiv_X, Pi.single_apply, smul_eq_mul, nsmul_eq_mul]
  norm_num; ring

private lemma pderiv0_Hpoly (a b c d e f : K) :
    pderiv 0 (Hpoly a b c d e f) = 3 * gHx (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  rw [pderiv_H_gen 0 a b c d e f (3 * C a) (C d) 0 0 0 (C f)]
  · rw [three_gHx]; ring
  · simp [m11, Derivation.leibniz, pderiv_num]
  · simp [m12, Derivation.leibniz]
  · simp [m13]
  · simp [m22, Derivation.leibniz, pderiv_num]
  · simp [m23, Derivation.leibniz]
  · simp [m33, Derivation.leibniz, pderiv_num]

private lemma pderiv1_Hpoly (a b c d e f : K) :
    pderiv 1 (Hpoly a b c d e f) = 3 * gHy (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  rw [pderiv_H_gen 1 a b c d e f (C d) 0 0 (3 * C b) (C e) 0]
  · rw [three_gHy]; ring
  · simp [m11, Derivation.leibniz, pderiv_num]
  · simp [m12, Derivation.leibniz]
  · simp [m13]
  · simp [m22, Derivation.leibniz, pderiv_num]
  · simp [m23, Derivation.leibniz]
  · simp [m33, Derivation.leibniz, pderiv_num]

private lemma pderiv0_Thetapoly (a b c d e f : K) :
    pderiv 0 (Thetapoly a b c d e f) = ThetaX (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  apply pderiv_Theta_gen
  · simp [m11, Derivation.leibniz, pderiv_num]
  · simp [m12, Derivation.leibniz]
  · simp [m13]
  · simp [m22, Derivation.leibniz, pderiv_num]
  · simp [m23, Derivation.leibniz]
  · simp [m33, Derivation.leibniz, pderiv_num]
  · simp [gHx, dgHxX, Derivation.leibniz, Derivation.leibniz_pow, pderiv_num]; ring
  · simp [gHy, gHx, dgHyX, Derivation.leibniz, Derivation.leibniz_pow, pderiv_num]; ring
  · simp [gHz, gHx, dgHzX, Derivation.leibniz, Derivation.leibniz_pow, pderiv_num]; ring
  · simp [CycleCubic.cubic, Ux, Derivation.leibniz, Derivation.leibniz_pow]; ring
  · exact pderiv0_Hpoly a b c d e f

private lemma pderiv1_Thetapoly (a b c d e f : K) :
    pderiv 1 (Thetapoly a b c d e f) = ThetaY (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
  unfold ThetaY ThetaX
  rw [dThetaDir_cyc]
  apply pderiv_Theta_gen
  · simp [m11, Derivation.leibniz, pderiv_num]
  · simp [m12, Derivation.leibniz]
  · simp [m13]
  · simp [m22, Derivation.leibniz, pderiv_num]
  · simp [m23, Derivation.leibniz]
  · simp [m33, Derivation.leibniz, pderiv_num]
  · simp [gHx, dgHzX, Derivation.leibniz, Derivation.leibniz_pow, pderiv_num]; ring
  · simp [gHy, gHx, dgHxX, Derivation.leibniz, Derivation.leibniz_pow, pderiv_num]; ring
  · simp [gHz, gHx, dgHyX, Derivation.leibniz, Derivation.leibniz_pow, pderiv_num]; ring
  · simp [CycleCubic.cubic, Ux, Derivation.leibniz, Derivation.leibniz_pow]; ring
  · exact pderiv1_Hpoly a b c d e f

lemma relative_identity (a b c d e f : K) :
    let u := Upoly a b c d e f
    let h := Hpoly a b c d e f
    let q := Thetapoly a b c d e f
    let j := Jpoly a b c d e f
    h * (pderiv 0 u * pderiv 1 q - pderiv 1 u * pderiv 0 q) -
      2 * q * (pderiv 0 u * pderiv 1 h - pderiv 1 u * pderiv 0 h) + 3 * j =
      u * (pderiv 0 h * pderiv 1 q - pderiv 1 h * pderiv 0 q) := by
  dsimp only
  have hU : Upoly a b c d e f = CycleCubic.cubic (C a) (C b) (C c) (C d) (C e) (C f) x y 1 := by
    simp only [Upoly, CycleCubic.cubic]; ring
  rw [pderiv0_Upoly, pderiv1_Upoly, pderiv0_Hpoly, pderiv1_Hpoly,
    pderiv0_Thetapoly, pderiv1_Thetapoly, hU]
  have hJ := three_z_mul_J (C a) (C b) (C c) (C d) (C e) (C f) x y (1 : Affine K)
  simp only [mul_one] at hJ
  dsimp only [Hpoly, Thetapoly, Jpoly]
  linear_combination hJ

end CycleCovariants
