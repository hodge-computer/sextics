import HodgeComputer.Constructions.TransitiveCubic.Covariants

/-! Diagonal specializations of the classical cubic covariants. These small
formulas supply exact nonvanishing checks, with no numerical approximation.
See `Covariants` for Fisher/SageMath normalization and attribution.
Original cyclic construction by hodgepodgeconjecture; transitive adaptation for fqlx
with OpenAI Codex assistance. -/

namespace TransitiveCovariants
variable {K : Type*} [CommRing K]

lemma H_diagonal (a b c x y z : K) :
    H a b c 0 0 0 x y z = 81 * a * b * c * x * y * z := by
  simp only [H, H0, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33]
  ring

lemma Theta_diagonal (a b c x y z : K) :
    Theta a b c 0 0 0 x y z =
      -6561 * a ^ 2 * b ^ 2 * c ^ 2 * (a * b * x ^ 3 * y ^ 3 + a * c * x ^ 3 * z ^ 3 + b * c * y ^ 3 * z ^ 3) := by
  simp only [Theta, borderedHessian, symQuad, H, H0, H0x, H0y, H0z,
    cof11, cof12, cof13, cof22, cof23, cof33, m11, m12, m13, m22, m23, m33,
    TransitiveCubic.cubic, TransitiveCubic.s4Numerator]
  ring

lemma J_diagonal (a b c x y z : K) :
    J a b c 0 0 0 x y z =
      531441 * a ^ 3 * b ^ 3 * c ^ 3 * (a * x ^ 3 - b * y ^ 3) * (a * x ^ 3 - c * z ^ 3) * (b * y ^ 3 - c * z ^ 3) := by
  simp only [J, det3, Ux, Uy, Uz, wx, wy, wz, ThetaX, ThetaY, ThetaZ, dThetaDir,
    symQuad, symBilin, H0, H0x, H0y, H0z, cof11, cof12, cof13, cof22, cof23, cof33,
    m11, m12, m13, m22, m23, m33, TransitiveCubic.cubic, TransitiveCubic.s4Numerator]
  ring

end TransitiveCovariants
