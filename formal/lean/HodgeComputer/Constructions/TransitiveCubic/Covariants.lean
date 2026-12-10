import HodgeComputer.Constructions.TransitiveCubic.Cubic
import Mathlib.Tactic.LinearCombination

/-! Exact integral classical covariants `H`, `Theta`, `J` for the six-coefficient
plane cubic `U = a*x^3 + b*y^3 + c*z^3 + d*x^2*y + e*y^2*z + f*x^2*z`, expressed
directly via the half-Hessian matrix, its adjugate (bordered Hessian), and the
exact Jacobian determinant.

Original cyclic proof and encoding by hodgepodgeconjecture; transitive adaptation
for fqlx with OpenAI Codex assistance; compact determinant formulation preserving
the identical polynomials. Classical covariant normalization follows Tom Fisher
and SageMath; our integral `H`, `Theta`, `J` are `3`, `9`, `27` times their
classical values, preserving both rational map coordinates. -/

namespace TransitiveCovariants

section Definitions
variable {K : Type*} [CommRing K]

/-- Symmetric `3 × 3` quadratic form `uᵀ C u`. -/
def symQuad (c11 c12 c13 c22 c23 c33 u1 u2 u3 : K) : K :=
  c11 * u1 ^ 2 + c22 * u2 ^ 2 + c33 * u3 ^ 2 +
    2 * c12 * u1 * u2 + 2 * c13 * u1 * u3 + 2 * c23 * u2 * u3

/-- Associated symmetric bilinear form `uᵀ C v`. -/
def symBilin (c11 c12 c13 c22 c23 c33 u1 u2 u3 v1 v2 v3 : K) : K :=
  c11 * u1 * v1 + c22 * u2 * v2 + c33 * u3 * v3 +
    c12 * (u1 * v2 + u2 * v1) + c13 * (u1 * v3 + u3 * v1) + c23 * (u2 * v3 + u3 * v2)

/-- Determinant of a `3 × 3` matrix given row by row. -/
def det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : K) : K :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

/-- Entries of the half-Hessian matrix `M = (1/2) Hess(U)`. -/
def m11 (a _b _c d _e f x y z : K) : K := 3 * a * x + d * y + f * z
def m12 (_a _b _c d _e _f x _y _z : K) : K := d * x
def m13 (_a _b _c _d _e f x _y _z : K) : K := f * x
def m22 (_a b _c _d e _f _x y z : K) : K := 3 * b * y + e * z
def m23 (_a _b _c _d e _f _x y _z : K) : K := e * y
def m33 (_a _b c _d _e _f _x _y z : K) : K := 3 * c * z

/-- Cofactor matrix `adj(M)` of the symmetric half-Hessian `M`. -/
def cof11 (a b c d e f x y z : K) : K :=
  m22 a b c d e f x y z * m33 a b c d e f x y z - (m23 a b c d e f x y z) ^ 2
def cof12 (a b c d e f x y z : K) : K :=
  m13 a b c d e f x y z * m23 a b c d e f x y z - m12 a b c d e f x y z * m33 a b c d e f x y z
def cof13 (a b c d e f x y z : K) : K :=
  m12 a b c d e f x y z * m23 a b c d e f x y z - m13 a b c d e f x y z * m22 a b c d e f x y z
def cof22 (a b c d e f x y z : K) : K :=
  m11 a b c d e f x y z * m33 a b c d e f x y z - (m13 a b c d e f x y z) ^ 2
def cof23 (a b c d e f x y z : K) : K :=
  m12 a b c d e f x y z * m13 a b c d e f x y z - m11 a b c d e f x y z * m23 a b c d e f x y z
def cof33 (a b c d e f x y z : K) : K :=
  m11 a b c d e f x y z * m22 a b c d e f x y z - (m12 a b c d e f x y z) ^ 2

/-- Classical Hessian determinant `H₀ = det(M)`. -/
def H0 (a b c d e f x y z : K) : K :=
  m11 a b c d e f x y z * cof11 a b c d e f x y z +
  m12 a b c d e f x y z * cof12 a b c d e f x y z +
  m13 a b c d e f x y z * cof13 a b c d e f x y z

/-- Integral Hessian covariant `H = 3 * det(M)`. -/
def H (a b c d e f x y z : K) : K := 3 * H0 a b c d e f x y z

/-- Partial derivatives of `H₀` via Jacobi's formula `∂_v det(M) = tr(adj(M) ∂_v M)`. -/
def H0x (a b c d e f x y z : K) : K :=
  3 * a * cof11 a b c d e f x y z + 2 * d * cof12 a b c d e f x y z + 2 * f * cof13 a b c d e f x y z
def H0y (a b c d e f x y z : K) : K :=
  d * cof11 a b c d e f x y z + 3 * b * cof22 a b c d e f x y z + 2 * e * cof23 a b c d e f x y z
def H0z (a b c d e f x y z : K) : K :=
  f * cof11 a b c d e f x y z + e * cof22 a b c d e f x y z + 3 * c * cof33 a b c d e f x y z

/-- Bordered Hessian determinant `det [[M, ∇H₀], [(∇H₀)ᵀ, 0]] = -(∇H₀)ᵀ adj(M) ∇H₀`. -/
def borderedHessian (a b c d e f x y z : K) : K :=
  -symQuad (cof11 a b c d e f x y z) (cof12 a b c d e f x y z) (cof13 a b c d e f x y z)
           (cof22 a b c d e f x y z) (cof23 a b c d e f x y z) (cof33 a b c d e f x y z)
           (H0x a b c d e f x y z) (H0y a b c d e f x y z) (H0z a b c d e f x y z)

/-- Integral degree-6 covariant `Theta = borderedHessian - 3 * s4Numerator * U * H`. -/
def Theta (a b c d e f x y z : K) : K :=
  borderedHessian a b c d e f x y z -
    3 * TransitiveCubic.s4Numerator a b c d e f * TransitiveCubic.cubic a b c d e f x y z *
      H a b c d e f x y z

/-- Partial derivatives of `U = cubic a b c d e f x y z`. -/
def Ux (a _b _c d _e f x y z : K) : K := 3 * a * x ^ 2 + 2 * d * x * y + 2 * f * x * z
def Uy (_a b _c d e _f x y z : K) : K := 3 * b * y ^ 2 + d * x ^ 2 + 2 * e * y * z
def Uz (_a _b c _d e f x y z : K) : K := 3 * c * z ^ 2 + e * y ^ 2 + f * x ^ 2

/-- Directional derivative of `Theta` given the directional derivatives `(dm₁₁, …, dm₃₃, dU)`
of `M` and `U`. -/
def dThetaDir (a b c d e f x y z dm11 dm12 dm13 dm22 dm23 dm33 dU : K) : K :=
  let vm11 := m11 a b c d e f x y z
  let vm12 := m12 a b c d e f x y z
  let vm13 := m13 a b c d e f x y z
  let vm22 := m22 a b c d e f x y z
  let vm23 := m23 a b c d e f x y z
  let vm33 := m33 a b c d e f x y z
  let c11 := cof11 a b c d e f x y z
  let c12 := cof12 a b c d e f x y z
  let c13 := cof13 a b c d e f x y z
  let c22 := cof22 a b c d e f x y z
  let c23 := cof23 a b c d e f x y z
  let c33 := cof33 a b c d e f x y z
  let gx := H0x a b c d e f x y z
  let gy := H0y a b c d e f x y z
  let gz := H0z a b c d e f x y z
  let dc11 := dm22 * vm33 + vm22 * dm33 - 2 * vm23 * dm23
  let dc12 := dm13 * vm23 + vm13 * dm23 - dm12 * vm33 - vm12 * dm33
  let dc13 := dm12 * vm23 + vm12 * dm23 - dm13 * vm22 - vm13 * dm22
  let dc22 := dm11 * vm33 + vm11 * dm33 - 2 * vm13 * dm13
  let dc23 := dm12 * vm13 + vm12 * dm13 - dm11 * vm23 - vm11 * dm23
  let dc33 := dm11 * vm22 + vm11 * dm22 - 2 * vm12 * dm12
  let dgx := 3 * a * dc11 + 2 * d * dc12 + 2 * f * dc13
  let dgy := d * dc11 + 3 * b * dc22 + 2 * e * dc23
  let dgz := f * dc11 + e * dc22 + 3 * c * dc33
  let dH0 := dm11 * c11 + vm11 * dc11 + dm12 * c12 + vm12 * dc12 + dm13 * c13 + vm13 * dc13
  let dB1 := -symQuad dc11 dc12 dc13 dc22 dc23 dc33 gx gy gz -
    2 * symBilin c11 c12 c13 c22 c23 c33 gx gy gz dgx dgy dgz
  dB1 - 9 * TransitiveCubic.s4Numerator a b c d e f *
    (dU * H0 a b c d e f x y z + TransitiveCubic.cubic a b c d e f x y z * dH0)

def ThetaX (a b c d e f x y z : K) : K :=
  dThetaDir a b c d e f x y z (3 * a) d f 0 0 0 (Ux a b c d e f x y z)
def ThetaY (a b c d e f x y z : K) : K :=
  dThetaDir a b c d e f x y z d 0 0 (3 * b) e 0 (Uy a b c d e f x y z)
def ThetaZ (a b c d e f x y z : K) : K :=
  dThetaDir a b c d e f x y z f 0 0 e 0 (3 * c) (Uz a b c d e f x y z)

/-- Exact integral quotient `(∇H₀ + e*f*∇U) / 3`, allowing `J = (1/3) det(∇U, ∇H₀, ∇Θ)`
to be evaluated as a division-free `3 × 3` determinant over any commutative ring. -/
def wx (a b c d e f x y z : K) : K :=
  9 * a * b * c * y * z + 3 * a * c * e * z ^ 2 - a * e ^ 2 * y ^ 2 +
    a * e * f * x ^ 2 - 2 * b * f ^ 2 * x * y - 2 * c * d ^ 2 * x * z + 2 * d * e * f * x * y
def wy (a b c d e f x y z : K) : K :=
  9 * a * b * c * x * z - 2 * a * e ^ 2 * x * y + 6 * b * c * d * y * z +
    3 * b * c * f * z ^ 2 + b * e * f * y ^ 2 - b * f ^ 2 * x ^ 2 +
    c * d * e * z ^ 2 - d * e ^ 2 * y ^ 2 + d * e * f * x ^ 2
def wz (a b c d e f x y z : K) : K :=
  9 * a * b * c * x * y + 6 * a * c * e * x * z + 3 * b * c * d * y ^ 2 +
    6 * b * c * f * y * z - c * d ^ 2 * x ^ 2 + 2 * c * d * e * y * z + 4 * c * e * f * z ^ 2

/-- Integral degree-9 Jacobian covariant `J = (1/3) det(∇U, ∇H₀, ∇Θ)`. -/
def J (a b c d e f x y z : K) : K :=
  det3 (Ux a b c d e f x y z) (Uy a b c d e f x y z) (Uz a b c d e f x y z)
       (wx a b c d e f x y z) (wy a b c d e f x y z) (wz a b c d e f x y z)
       (ThetaX a b c d e f x y z) (ThetaY a b c d e f x y z) (ThetaZ a b c d e f x y z)

/-! ### Exact Euler and Jacobian Identities -/

lemma three_wx (a b c d e f x y z : K) :
    3 * wx a b c d e f x y z = H0x a b c d e f x y z + e * f * Ux a b c d e f x y z := by
  simp only [wx, H0x, Ux, cof11, cof12, cof13, m12, m13, m22, m23, m33]; ring

lemma three_wy (a b c d e f x y z : K) :
    3 * wy a b c d e f x y z = H0y a b c d e f x y z + e * f * Uy a b c d e f x y z := by
  simp only [wy, H0y, Uy, cof11, cof22, cof23, m11, m12, m13, m22, m23, m33]; ring

lemma euler_U (a b c d e f x y z : K) :
    x * Ux a b c d e f x y z + y * Uy a b c d e f x y z + z * Uz a b c d e f x y z =
      3 * TransitiveCubic.cubic a b c d e f x y z := by
  simp only [Ux, Uy, Uz, TransitiveCubic.cubic]; ring

lemma euler_w (a b c d e f x y z : K) :
    x * wx a b c d e f x y z + y * wy a b c d e f x y z + z * wz a b c d e f x y z =
      H0 a b c d e f x y z + e * f * TransitiveCubic.cubic a b c d e f x y z := by
  simp only [wx, wy, wz, H0, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33,
    TransitiveCubic.cubic]
  ring

lemma dThetaDir_linear (a b c d e f x y z : K)
    (dm11 dm12 dm13 dm22 dm23 dm33 dU : K)
    (em11 em12 em13 em22 em23 em33 eU : K)
    (s t : K) :
    s * dThetaDir a b c d e f x y z dm11 dm12 dm13 dm22 dm23 dm33 dU +
      t * dThetaDir a b c d e f x y z em11 em12 em13 em22 em23 em33 eU =
    dThetaDir a b c d e f x y z
      (s * dm11 + t * em11) (s * dm12 + t * em12) (s * dm13 + t * em13)
      (s * dm22 + t * em22) (s * dm23 + t * em23) (s * dm33 + t * em33)
      (s * dU + t * eU) := by
  simp only [dThetaDir, symQuad, symBilin]
  ring

lemma dThetaDir_euler (a b c d e f x y z : K) :
    dThetaDir a b c d e f x y z
      (m11 a b c d e f x y z) (m12 a b c d e f x y z) (m13 a b c d e f x y z)
      (m22 a b c d e f x y z) (m23 a b c d e f x y z) (m33 a b c d e f x y z)
      (3 * TransitiveCubic.cubic a b c d e f x y z) =
    6 * Theta a b c d e f x y z := by
  simp only [dThetaDir, Theta, borderedHessian, H, H0, H0x, H0y, H0z,
    cof11, cof12, cof13, cof22, cof23, cof33, symQuad, symBilin]
  ring

lemma euler_Theta (a b c d e f x y z : K) :
    x * ThetaX a b c d e f x y z + y * ThetaY a b c d e f x y z + z * ThetaZ a b c d e f x y z =
      6 * Theta a b c d e f x y z := by
  unfold ThetaX ThetaY ThetaZ
  rw [dThetaDir_linear, show x * (3 * a) + y * d = 3 * a * x + d * y by ring,
      show x * d + y * 0 = d * x by ring, show x * f + y * 0 = f * x by ring,
      show x * 0 + y * (3 * b) = 3 * b * y by ring, show x * 0 + y * e = e * y by ring,
      show x * 0 + y * 0 = 0 by ring]
  have h1 : (1 : K) * dThetaDir a b c d e f x y z (3 * a * x + d * y) (d * x) (f * x)
      (3 * b * y) (e * y) 0 (x * Ux a b c d e f x y z + y * Uy a b c d e f x y z) +
      z * dThetaDir a b c d e f x y z f 0 0 e 0 (3 * c) (Uz a b c d e f x y z) =
    dThetaDir a b c d e f x y z
      (m11 a b c d e f x y z) (m12 a b c d e f x y z) (m13 a b c d e f x y z)
      (m22 a b c d e f x y z) (m23 a b c d e f x y z) (m33 a b c d e f x y z)
      (3 * TransitiveCubic.cubic a b c d e f x y z) := by
    rw [dThetaDir_linear]
    congr 1 <;> first
      | (simp only [m11, m12, m13, m22, m23, m33]; ring)
      | (rw [one_mul]; exact euler_U a b c d e f x y z)
  rw [← one_mul (dThetaDir _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _), h1, dThetaDir_euler]

/-- Exact affine-chart reduction of `J`: multiplying `J` by `z` eliminates `w` and `∂_z`
completely without dividing by `3`. -/
theorem J_z_mul (a b c d e f x y z : K) :
    z * J a b c d e f x y z =
      det3 (Ux a b c d e f x y z) (Uy a b c d e f x y z) (TransitiveCubic.cubic a b c d e f x y z)
           (H0x a b c d e f x y z) (H0y a b c d e f x y z) (H0 a b c d e f x y z)
           (ThetaX a b c d e f x y z) (ThetaY a b c d e f x y z) (2 * Theta a b c d e f x y z) := by
  have hU := euler_U a b c d e f x y z
  have hw := euler_w a b c d e f x y z
  have hT := euler_Theta a b c d e f x y z
  have hwx := three_wx a b c d e f x y z
  have hwy := three_wy a b c d e f x y z
  simp only [J, det3]
  linear_combination
    (wx a b c d e f x y z * ThetaY a b c d e f x y z -
      wy a b c d e f x y z * ThetaX a b c d e f x y z) * hU +
    (Uy a b c d e f x y z * ThetaX a b c d e f x y z -
      Ux a b c d e f x y z * ThetaY a b c d e f x y z) * hw +
    (Ux a b c d e f x y z * wy a b c d e f x y z -
      Uy a b c d e f x y z * wx a b c d e f x y z) * hT +
    (TransitiveCubic.cubic a b c d e f x y z * ThetaY a b c d e f x y z -
      2 * Theta a b c d e f x y z * Uy a b c d e f x y z) * hwx +
    (2 * Theta a b c d e f x y z * Ux a b c d e f x y z -
      TransitiveCubic.cubic a b c d e f x y z * ThetaX a b c d e f x y z) * hwy

end Definitions

end TransitiveCovariants
