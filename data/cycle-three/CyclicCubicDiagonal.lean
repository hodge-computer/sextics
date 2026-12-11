import Proposal.CyclicCubicCovariants

/-! Diagonal specializations of the classical cyclic cubic covariants. These
small formulas supply exact nonvanishing checks, with no numerical approximation.
See `CyclicCubicCovariants` for Fisher/SageMath normalization and attribution.
Prepared with OpenAI Codex assistance for hodgepodgeconjecture. -/

namespace CycleCovariants
variable {K : Type*} [CommRing K]

lemma H_diagonal (a b c x y z : K) :
    H a b c 0 0 0 x y z = 27 * a * b * c * x * y * z := by
  simp only [H, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33]
  ring

lemma Theta_diagonal (a b c x y z : K) :
    Theta a b c 0 0 0 x y z = -729 * a ^ 2 * b ^ 2 * c ^ 2 * (a * b * x ^ 3 * y ^ 3 + a * c * x ^ 3 * z ^ 3 + b * c * y ^ 3 * z ^ 3) := by
  simp only [Theta, borderedHessian, symQuad, CycleCubic.s4, CycleCubic.cubic, H,
    gHx, gHy, gHz, cof11, cof12, cof13, cof22, cof23, cof33, m11, m12, m13, m22, m23, m33]
  ring

lemma J_diagonal (a b c x y z : K) :
    J a b c 0 0 0 x y z = 19683 * a ^ 3 * b ^ 3 * c ^ 3 * (a * x ^ 3 - b * y ^ 3) * (a * x ^ 3 - c * z ^ 3) * (b * y ^ 3 - c * z ^ 3) := by
  simp only [J, det3, Ux, Uy, Uz, gHx, gHy, gHz, wx, wy, wz,
    drem0xDiv3, drem1x, drem1OrbX, drem1OrbY, drem1OrbZ, dBrestX, dBrestDir,
    symQuad, symBilin, cof0_11, cof0_12, cof0_13, cof0_22, cof0_23, cof0_33,
    cof1_11, cof1_12, cof1_13, cof1_22, cof1_23, cof1_33,
    gH0x, gH0y, gH0z, gH1x, gH1y, gH1z,
    CycleCubic.s4, CycleCubic.cubic, H, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33, U0, H0]
  ring

end CycleCovariants
