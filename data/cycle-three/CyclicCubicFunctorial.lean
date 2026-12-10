import Proposal.CyclicCubicCovariants

/-! Naturality of the explicit classical covariants under ring homomorphisms.
Prepared with OpenAI Codex assistance for hodgepodgeconjecture; see
`CyclicCubicCovariants` for mathematical attribution. -/

namespace CycleCovariants
variable {K L : Type*} [CommRing K] [CommRing L]

lemma map_H (φ : K →+* L) (a b c d e f x y z : K) :
    φ (H a b c d e f x y z) = H (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ x) (φ y) (φ z) := by
  simp only [H, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33,
    map_add, map_sub, map_mul, map_pow, map_ofNat]

lemma map_Theta (φ : K →+* L) (a b c d e f x y z : K) :
    φ (Theta a b c d e f x y z) = Theta (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ x) (φ y) (φ z) := by
  simp only [Theta, borderedHessian, symQuad, CycleCubic.s4, CycleCubic.cubic, H,
    gHx, gHy, gHz, cof11, cof12, cof13, cof22, cof23, cof33, m11, m12, m13, m22, m23, m33,
    map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

lemma map_J (φ : K →+* L) (a b c d e f x y z : K) :
    φ (J a b c d e f x y z) = J (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ x) (φ y) (φ z) := by
  simp only [J, det3, Ux, Uy, Uz, gHx, gHy, gHz, wx, wy, wz,
    drem0xDiv3, drem1x, drem1OrbX, drem1OrbY, drem1OrbZ, dBrestX, dBrestDir,
    symQuad, symBilin, cof0_11, cof0_12, cof0_13, cof0_22, cof0_23, cof0_33,
    cof1_11, cof1_12, cof1_13, cof1_22, cof1_23, cof1_33,
    gH0x, gH0y, gH0z, gH1x, gH1y, gH1z,
    CycleCubic.s4, CycleCubic.cubic, H, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33, U0, H0,
    map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_zero]

end CycleCovariants
