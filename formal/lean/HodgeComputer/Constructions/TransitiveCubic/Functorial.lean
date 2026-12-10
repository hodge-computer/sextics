import HodgeComputer.Constructions.TransitiveCubic.Covariants

/-! Naturality of the explicit classical covariants under ring homomorphisms.
Original cyclic construction by hodgepodgeconjecture; transitive adaptation for fqlx
with OpenAI Codex assistance; see `Covariants` for mathematical attribution. -/

namespace TransitiveCovariants
variable {K L : Type*} [CommRing K] [CommRing L]

lemma map_H (φ : K →+* L) (a b c d e f x y z : K) :
    φ (H a b c d e f x y z) = H (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ x) (φ y) (φ z) := by
  simp only [H, H0, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33,
    map_add, map_sub, map_mul, map_pow, map_ofNat]

lemma map_Theta (φ : K →+* L) (a b c d e f x y z : K) :
    φ (Theta a b c d e f x y z) = Theta (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ x) (φ y) (φ z) := by
  simp only [Theta, borderedHessian, symQuad, H, H0, H0x, H0y, H0z,
    cof11, cof12, cof13, cof22, cof23, cof33, m11, m12, m13, m22, m23, m33,
    TransitiveCubic.cubic, TransitiveCubic.s4Numerator,
    map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]

lemma map_J (φ : K →+* L) (a b c d e f x y z : K) :
    φ (J a b c d e f x y z) = J (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ x) (φ y) (φ z) := by
  simp only [J, det3, Ux, Uy, Uz, wx, wy, wz, ThetaX, ThetaY, ThetaZ, dThetaDir,
    symQuad, symBilin, H0, H0x, H0y, H0z, cof11, cof12, cof13, cof22, cof23, cof33,
    m11, m12, m13, m22, m23, m33, TransitiveCubic.cubic, TransitiveCubic.s4Numerator,
    map_zero, map_one, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

end TransitiveCovariants
