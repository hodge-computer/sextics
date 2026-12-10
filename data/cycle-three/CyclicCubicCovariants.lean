import Proposal.CyclicCubicCubic
import Mathlib.Tactic.LinearCombination

/-! Exact integral classical covariants `H`, `Theta`, `J` for the six-coefficient
cyclic plane cubic `U = a*x^3 + b*y^3 + c*z^3 + d*x^2*y + e*y^2*z + f*z^2*x`,
expressed via the half-Hessian matrix, its adjugate (bordered Hessian), and the
exact division-free Jacobian determinant obtained from the `ℤ/3`-cyclic mod-3
splitting of `∇Θ`.

Original cyclic proof and normalization by `hodgepodgeconjecture` (with OpenAI
Codex assistance), following Tom Fisher and SageMath; compact determinant
formulation preserving the identical integral polynomials `H`, `Theta`, `J`. -/

namespace CycleCovariants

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
def m11 (a _b _c d _e _f x y _z : K) : K := 3 * a * x + d * y
def m12 (_a _b _c d _e _f x _y _z : K) : K := d * x
def m13 (_a _b _c _d _e f _x _y z : K) : K := f * z
def m22 (_a b _c _d e _f _x y z : K) : K := 3 * b * y + e * z
def m23 (_a _b _c _d e _f _x y _z : K) : K := e * y
def m33 (_a _b c _d _e f x _y z : K) : K := 3 * c * z + f * x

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

/-- Classical Hessian determinant `H = det(M)`. -/
def H (a b c d e f x y z : K) : K :=
  m11 a b c d e f x y z * cof11 a b c d e f x y z +
  m12 a b c d e f x y z * cof12 a b c d e f x y z +
  m13 a b c d e f x y z * cof13 a b c d e f x y z

/-- Exact integral third of `∇H`: `(gHx, gHy, gHz) = (1/3) ∇H`, invariant under the
cyclic permutation `(a, b, c, d, e, f, x, y, z) ↦ (b, c, a, e, f, d, y, z, x)`. -/
def gHx (a b c d e f x y z : K) : K :=
  9*a*b*c*y*z + 6*a*b*f*x*y + 3*a*c*e*z^2 - a*e^2*y^2 + 2*a*e*f*x*z + b*d*f*y^2 - 2*c*d^2*x*z
    - d^2*f*x^2 + d*e*f*y*z
def gHy (a b c d e f x y z : K) : K := gHx b c a e f d y z x
def gHz (a b c d e f x y z : K) : K := gHx c a b f d e z x y

/-- Bordered Hessian `det [[M, gH], [gHᵀ, 0]] = -gHᵀ adj(M) gH`. -/
def borderedHessian (a b c d e f x y z : K) : K :=
  -symQuad (cof11 a b c d e f x y z) (cof12 a b c d e f x y z) (cof13 a b c d e f x y z)
           (cof22 a b c d e f x y z) (cof23 a b c d e f x y z) (cof33 a b c d e f x y z)
           (gHx a b c d e f x y z) (gHy a b c d e f x y z) (gHz a b c d e f x y z)

/-- Integral degree-6 covariant `Theta = borderedHessian - 3 * s4 * U * H`. -/
def Theta (a b c d e f x y z : K) : K :=
  borderedHessian a b c d e f x y z -
    3 * CycleCubic.s4 a b c d e f * CycleCubic.cubic a b c d e f x y z * H a b c d e f x y z

/-- Partial derivatives of `U = CycleCubic.cubic a b c d e f x y z`. -/
def Ux (a _b _c d _e f x y z : K) : K := 3 * a * x ^ 2 + 2 * d * x * y + f * z ^ 2
def Uy (a b c d e f x y z : K) : K := Ux b c a e f d y z x
def Uz (a b c d e f x y z : K) : K := Ux c a b f d e z x y

/-- Partial derivatives of `gH` in the `x`-direction (and cyclic shifts for `y`, `z`). -/
def dgHxX (a b c d e f x y z : K) : K := 6*a*b*f*y + 2*a*e*f*z - 2*c*d^2*z - 2*d^2*f*x
def dgHyX (a b c d e f x y z : K) : K := 9*a*b*c*z + 6*a*b*f*x - 2*a*e^2*y + 2*b*d*f*y + d*e*f*z
def dgHzX (a b c d e f x y z : K) : K := 9*a*b*c*y + 6*a*c*e*z + 2*a*e*f*x - 2*c*d^2*x + d*e*f*y

/-- Directional derivative of `Theta` given the directional derivatives of `M`, `gH`, `U`, `H`. -/
def dThetaDir (a b c d e f x y z dm11 dm12 dm13 dm22 dm23 dm33 dgx dgy dgz dU dH : K) : K :=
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
  let gx := gHx a b c d e f x y z
  let gy := gHy a b c d e f x y z
  let gz := gHz a b c d e f x y z
  let dc11 := dm22 * vm33 + vm22 * dm33 - 2 * vm23 * dm23
  let dc12 := dm13 * vm23 + vm13 * dm23 - dm12 * vm33 - vm12 * dm33
  let dc13 := dm12 * vm23 + vm12 * dm23 - dm13 * vm22 - vm13 * dm22
  let dc22 := dm11 * vm33 + vm11 * dm33 - 2 * vm13 * dm13
  let dc23 := dm12 * vm13 + vm12 * dm13 - dm11 * vm23 - vm11 * dm23
  let dc33 := dm11 * vm22 + vm11 * dm22 - 2 * vm12 * dm12
  let dB1 := -symQuad dc11 dc12 dc13 dc22 dc23 dc33 gx gy gz -
    2 * symBilin c11 c12 c13 c22 c23 c33 gx gy gz dgx dgy dgz
  dB1 - 3 * CycleCubic.s4 a b c d e f *
    (dU * H a b c d e f x y z + CycleCubic.cubic a b c d e f x y z * dH)

def ThetaX (a b c d e f x y z : K) : K :=
  dThetaDir a b c d e f x y z (3 * a) d 0 0 0 f
    (dgHxX a b c d e f x y z) (dgHyX a b c d e f x y z) (dgHzX a b c d e f x y z)
    (Ux a b c d e f x y z) (3 * gHx a b c d e f x y z)
def ThetaY (a b c d e f x y z : K) : K := ThetaX b c a e f d y z x
def ThetaZ (a b c d e f x y z : K) : K := ThetaX c a b f d e z x y

/-! ### Mod-3 Splitting of `∇Θ` and Division-Free `J` -/

def cof0_11 (_a _b _c _d e f x y z : K) : K := -e^2*y^2 + e*f*x*z
def cof0_12 (_a _b _c d e f x y z : K) : K := -d*f*x^2 + e*f*y*z
def cof0_13 (_a _b _c d e f x y z : K) : K := d*e*x*y - e*f*z^2
def cof0_22 (_a _b _c d _e f x y z : K) : K := d*f*x*y - f^2*z^2
def cof0_23 (_a _b _c d e f x y z : K) : K := -d*e*y^2 + d*f*x*z
def cof0_33 (_a _b _c d e _f x y z : K) : K := -d^2*x^2 + d*e*y*z

def cof1_11 (_a b c _d e f x y z : K) : K := 3*b*c*y*z + b*f*x*y + c*e*z^2
def cof1_12 (_a _b c d _e _f x _y z : K) : K := -c*d*x*z
def cof1_13 (_a b _c _d _e f _x y z : K) : K := -b*f*y*z
def cof1_22 (a _b c d _e f x y z : K) : K := 3*a*c*x*z + a*f*x^2 + c*d*y*z
def cof1_23 (a _b _c _d e _f x y _z : K) : K := -a*e*x*y
def cof1_33 (a b _c d e _f x y z : K) : K := 3*a*b*x*y + a*e*x*z + b*d*y^2

def gH0x (a b c d e f x y z : K) : K := -a*e^2*y^2 - a*e*f*x*z + b*d*f*y^2 + c*d^2*x*z - d^2*f*x^2 + d*e*f*y*z
def gH0y (a b c d e f x y z : K) : K := gH0x b c a e f d y z x
def gH0z (a b c d e f x y z : K) : K := gH0x c a b f d e z x y

def gH1x (a b c d e f x y z : K) : K := 3*a*b*c*y*z + 2*a*b*f*x*y + a*c*e*z^2 + a*e*f*x*z - c*d^2*x*z
def gH1y (a b c d e f x y z : K) : K := gH1x b c a e f d y z x
def gH1z (a b c d e f x y z : K) : K := gH1x c a b f d e z x y

def U0 (_a _b _c d e f x y z : K) : K := d * x ^ 2 * y + e * y ^ 2 * z + f * z ^ 2 * x
def H0 (_a _b _c d e f x y z : K) : K := -(d ^ 2 * f * x ^ 3 + d * e ^ 2 * y ^ 3 + e * f ^ 2 * z ^ 3)

def rem0Orb (a b c d e f x y _z : K) : K :=
  d ^ 2 * (a ^ 2 * e ^ 2 * f ^ 2 + a * c * d ^ 2 * e * f + c ^ 2 * d ^ 4) * x ^ 6 +
    d * e * (a * e ^ 2 - b * d * f) * (a * e * f - c * d ^ 2) * x ^ 3 * y ^ 3

def rem0 (a b c d e f x y z : K) : K :=
  rem0Orb a b c d e f x y z + rem0Orb b c a e f d y z x + rem0Orb c a b f d e z x y

def drem0xDiv3 (a b c d e f x y z : K) : K :=
  2*a^2*d^2*e^2*f^2*x^5 + a^2*d*e^4*f*x^2*y^3 - a*b*d^2*e^2*f^2*x^2*y^3 + a*b*d*e*f^4*x^2*z^3
    + 2*a*c*d^4*e*f*x^5 - a*c*d^3*e^3*x^2*y^3 - a*c*d^2*e^2*f^2*x^2*z^3 + b*c*d^4*e*f*x^2*y^3
    - b*c*d^3*f^3*x^2*z^3 + 2*c^2*d^6*x^5 + c^2*d^4*e*f*x^2*z^3

def rem1Orb (a b _c d e f x y z : K) : K :=
  -a^2*d*e^3*f^2*x^4*y*z + a^2*e^5*f*x*y^4*z - a^2*e^3*f^3*x^3*z^3 + a*b*d^2*e^2*f^2*x^3*y^3
    + 2*a*b*d^2*e*f^3*x^4*y*z - a*b*d*e^4*f*y^6 + a*b*d*e*f^4*x^3*z^3 - a*b*e^3*f^3*y^3*z^3
    - 2*a*b*e^2*f^4*x*y*z^4 + a*d^3*e^2*f^2*x^5*y + 3*a*d^2*e^4*f*x^2*y^4
    + a*d^2*e^3*f^2*x^3*y^2*z - 3*a*d^2*e^2*f^3*x^4*z^2 - a*d*e^5*f*y^5*z
    - 3*a*d*e^4*f^2*x*y^3*z^2 + 3*a*d*e^3*f^3*x^2*y*z^3 + a*e^4*f^3*y^2*z^4 + a*e^3*f^4*x*z^5
    + 2*d^4*e^2*f^2*x^4*y^2 - d^4*e*f^3*x^5*z - d^3*e^3*f^2*x^2*y^3*z

def rem1 (a b c d e f x y z : K) : K :=
  rem1Orb a b c d e f x y z + rem1Orb b c a e f d y z x + rem1Orb c a b f d e z x y

def drem1OrbX (a b _c d e f x y z : K) : K :=
  -4*a^2*d*e^3*f^2*x^3*y*z + a^2*e^5*f*y^4*z - 3*a^2*e^3*f^3*x^2*z^3 + 3*a*b*d^2*e^2*f^2*x^2*y^3
    + 8*a*b*d^2*e*f^3*x^3*y*z + 3*a*b*d*e*f^4*x^2*z^3 - 2*a*b*e^2*f^4*y*z^4
    + 5*a*d^3*e^2*f^2*x^4*y + 6*a*d^2*e^4*f*x*y^4 + 3*a*d^2*e^3*f^2*x^2*y^2*z
    - 12*a*d^2*e^2*f^3*x^3*z^2 - 3*a*d*e^4*f^2*y^3*z^2 + 6*a*d*e^3*f^3*x*y*z^3 + a*e^3*f^4*z^5
    + 8*d^4*e^2*f^2*x^3*y^2 - 5*d^4*e*f^3*x^4*z - 2*d^3*e^3*f^2*x*y^3*z

def drem1OrbY (a b _c d e f x y z : K) : K :=
  -a^2*d*e^3*f^2*x^4*z + 4*a^2*e^5*f*x*y^3*z + 3*a*b*d^2*e^2*f^2*x^3*y^2 + 2*a*b*d^2*e*f^3*x^4*z
    - 6*a*b*d*e^4*f*y^5 - 3*a*b*e^3*f^3*y^2*z^3 - 2*a*b*e^2*f^4*x*z^4 + a*d^3*e^2*f^2*x^5
    + 12*a*d^2*e^4*f*x^2*y^3 + 2*a*d^2*e^3*f^2*x^3*y*z - 5*a*d*e^5*f*y^4*z
    - 9*a*d*e^4*f^2*x*y^2*z^2 + 3*a*d*e^3*f^3*x^2*z^3 + 2*a*e^4*f^3*y*z^4 + 4*d^4*e^2*f^2*x^4*y
    - 3*d^3*e^3*f^2*x^2*y^2*z

def drem1OrbZ (a b _c d e f x y z : K) : K :=
  -a^2*d*e^3*f^2*x^4*y + a^2*e^5*f*x*y^4 - 3*a^2*e^3*f^3*x^3*z^2 + 2*a*b*d^2*e*f^3*x^4*y
    + 3*a*b*d*e*f^4*x^3*z^2 - 3*a*b*e^3*f^3*y^3*z^2 - 8*a*b*e^2*f^4*x*y*z^3
    + a*d^2*e^3*f^2*x^3*y^2 - 6*a*d^2*e^2*f^3*x^4*z - a*d*e^5*f*y^5 - 6*a*d*e^4*f^2*x*y^3*z
    + 9*a*d*e^3*f^3*x^2*y*z^2 + 4*a*e^4*f^3*y^2*z^3 + 5*a*e^3*f^4*x*z^4 - d^4*e*f^3*x^5
    - d^3*e^3*f^2*x^2*y^3

def drem1x (a b c d e f x y z : K) : K :=
  drem1OrbX a b c d e f x y z + drem1OrbZ b c a e f d y z x + drem1OrbY c a b f d e z x y

/-- Structured quotient `Brest` satisfying `borderedHessian = -(gH0ᵀ adj0 gH0) - 3 * Brest`. -/
def Brest (a b c d e f x y z : K) : K :=
  let c011 := cof0_11 a b c d e f x y z; let c012 := cof0_12 a b c d e f x y z
  let c013 := cof0_13 a b c d e f x y z; let c022 := cof0_22 a b c d e f x y z
  let c023 := cof0_23 a b c d e f x y z; let c033 := cof0_33 a b c d e f x y z
  let c111 := cof1_11 a b c d e f x y z; let c112 := cof1_12 a b c d e f x y z
  let c113 := cof1_13 a b c d e f x y z; let c122 := cof1_22 a b c d e f x y z
  let c123 := cof1_23 a b c d e f x y z; let c133 := cof1_33 a b c d e f x y z
  let u1 := gH0x a b c d e f x y z; let u2 := gH0y a b c d e f x y z; let u3 := gH0z a b c d e f x y z
  let v1 := gH1x a b c d e f x y z; let v2 := gH1y a b c d e f x y z; let v3 := gH1z a b c d e f x y z
  symQuad c111 c112 c113 c122 c123 c133 u1 u2 u3 +
    2 * symBilin c011 c012 c013 c022 c023 c033 u1 u2 u3 v1 v2 v3 +
    3 * (2 * symBilin c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3 +
      symQuad c011 c012 c013 c022 c023 c033 v1 v2 v3 +
      3 * symQuad c111 c112 c113 c122 c123 c133 v1 v2 v3)

/-- Directional derivative of `Brest` given directional derivatives of `cof0, cof1, gH0, gH1`. -/
def dBrestDir
    (c011 c012 c013 c022 c023 c033 c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3 : K)
    (dc011 dc012 dc013 dc022 dc023 dc033 dc111 dc112 dc113 dc122 dc123 dc133
      du1 du2 du3 dv1 dv2 dv3 : K) : K :=
  (symQuad dc111 dc112 dc113 dc122 dc123 dc133 u1 u2 u3 +
    2 * symBilin c111 c112 c113 c122 c123 c133 u1 u2 u3 du1 du2 du3) +
  2 * (symBilin dc011 dc012 dc013 dc022 dc023 dc033 u1 u2 u3 v1 v2 v3 +
    symBilin c011 c012 c013 c022 c023 c033 du1 du2 du3 v1 v2 v3 +
    symBilin c011 c012 c013 c022 c023 c033 u1 u2 u3 dv1 dv2 dv3) +
  3 * (2 * (symBilin dc111 dc112 dc113 dc122 dc123 dc133 u1 u2 u3 v1 v2 v3 +
      symBilin c111 c112 c113 c122 c123 c133 du1 du2 du3 v1 v2 v3 +
      symBilin c111 c112 c113 c122 c123 c133 u1 u2 u3 dv1 dv2 dv3) +
    (symQuad dc011 dc012 dc013 dc022 dc023 dc033 v1 v2 v3 +
      2 * symBilin c011 c012 c013 c022 c023 c033 v1 v2 v3 dv1 dv2 dv3) +
    3 * (symQuad dc111 dc112 dc113 dc122 dc123 dc133 v1 v2 v3 +
      2 * symBilin c111 c112 c113 c122 c123 c133 v1 v2 v3 dv1 dv2 dv3))

def dBrestX (a b c d e f x y z : K) : K :=
  dBrestDir
    (cof0_11 a b c d e f x y z) (cof0_12 a b c d e f x y z) (cof0_13 a b c d e f x y z)
    (cof0_22 a b c d e f x y z) (cof0_23 a b c d e f x y z) (cof0_33 a b c d e f x y z)
    (cof1_11 a b c d e f x y z) (cof1_12 a b c d e f x y z) (cof1_13 a b c d e f x y z)
    (cof1_22 a b c d e f x y z) (cof1_23 a b c d e f x y z) (cof1_33 a b c d e f x y z)
    (gH0x a b c d e f x y z) (gH0y a b c d e f x y z) (gH0z a b c d e f x y z)
    (gH1x a b c d e f x y z) (gH1y a b c d e f x y z) (gH1z a b c d e f x y z)
    (e*f*z) (-2*d*f*x) (d*e*y)
    (d*f*y) (d*f*z) (-2*d^2*x)
    (b*f*y) (-c*d*z) (0)
    (3*a*c*z + 2*a*f*x) (-a*e*y) (3*a*b*y + a*e*z)
    (-a*e*f*z + c*d^2*z - 2*d^2*f*x) (a*e^2*y - b*d*f*y + d*e*f*z) (2*a*e*f*x - 2*c*d^2*x + d*e*f*y)
    (2*a*b*f*y + a*e*f*z - c*d^2*z) (3*a*b*c*z + 2*a*b*f*x - a*e^2*y + b*d*f*y) (3*a*b*c*y + 2*a*c*e*z)

/-- Exact integral quotient `(∇Θ - s4 * H0 * ∇U) / 3`, allowing `J = (1/3) det(∇U, gH, ∇Θ)`
to be evaluated without division over any commutative ring. -/
def wx (a b c d e f x y z : K) : K :=
  drem0xDiv3 a b c d e f x y z + drem1x a b c d e f x y z - dBrestX a b c d e f x y z -
    CycleCubic.s4 a b c d e f *
      (Ux a b c d e f x y z * H a b c d e f x y z +
        3 * CycleCubic.cubic a b c d e f x y z * gHx a b c d e f x y z +
        U0 a b c d e f x y z * d ^ 2 * f * x ^ 2 +
        H0 a b c d e f x y z * a * x ^ 2)

def wy (a b c d e f x y z : K) : K := wx b c a e f d y z x
def wz (a b c d e f x y z : K) : K := wx c a b f d e z x y

/-- Integral degree-9 Jacobian covariant `J = (1/3) det(∇U, gH, ∇Θ) = det(∇U, gH, w)`. -/
def J (a b c d e f x y z : K) : K :=
  det3 (Ux a b c d e f x y z) (Uy a b c d e f x y z) (Uz a b c d e f x y z)
       (gHx a b c d e f x y z) (gHy a b c d e f x y z) (gHz a b c d e f x y z)
       (wx a b c d e f x y z) (wy a b c d e f x y z) (wz a b c d e f x y z)

/-! ### Exact Euler and Jacobian Identities -/

lemma three_gHx (a b c d e f x y z : K) :
    3 * gHx a b c d e f x y z =
      3 * a * cof11 a b c d e f x y z + 2 * d * cof12 a b c d e f x y z +
        f * cof33 a b c d e f x y z := by
  simp only [gHx, cof11, cof12, cof33, m11, m12, m13, m22, m23, m33]; ring

lemma three_gHy (a b c d e f x y z : K) :
    3 * gHy a b c d e f x y z =
      d * cof11 a b c d e f x y z + 3 * b * cof22 a b c d e f x y z +
        2 * e * cof23 a b c d e f x y z := by
  simp only [gHy, gHx, cof11, cof22, cof23, m11, m12, m13, m22, m23, m33]; ring

lemma euler_U (a b c d e f x y z : K) :
    x * Ux a b c d e f x y z + y * Uy a b c d e f x y z + z * Uz a b c d e f x y z =
      3 * CycleCubic.cubic a b c d e f x y z := by
  simp only [Ux, Uy, Uz, CycleCubic.cubic]; ring

lemma euler_gH (a b c d e f x y z : K) :
    x * gHx a b c d e f x y z + y * gHy a b c d e f x y z + z * gHz a b c d e f x y z =
      H a b c d e f x y z := by
  simp only [gHx, gHy, gHz, H, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33]; ring

private lemma dB1_split_abstract
    (c011 c012 c013 c022 c023 c033 c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3 : K)
    (dc011 dc012 dc013 dc022 dc023 dc033 dc111 dc112 dc113 dc122 dc123 dc133
      du1 du2 du3 dv1 dv2 dv3 : K) :
    (-symQuad (dc011 + 3 * dc111) (dc012 + 3 * dc112) (dc013 + 3 * dc113)
        (dc022 + 3 * dc122) (dc023 + 3 * dc123) (dc033 + 3 * dc133)
        (u1 + 3 * v1) (u2 + 3 * v2) (u3 + 3 * v3) -
      2 * symBilin (c011 + 3 * c111) (c012 + 3 * c112) (c013 + 3 * c113)
        (c022 + 3 * c122) (c023 + 3 * c123) (c033 + 3 * c133)
        (u1 + 3 * v1) (u2 + 3 * v2) (u3 + 3 * v3)
        (du1 + 3 * dv1) (du2 + 3 * dv2) (du3 + 3 * dv3)) =
    (-symQuad dc011 dc012 dc013 dc022 dc023 dc033 u1 u2 u3 -
      2 * symBilin c011 c012 c013 c022 c023 c033 u1 u2 u3 du1 du2 du3) -
      3 * dBrestDir c011 c012 c013 c022 c023 c033 c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3
        dc011 dc012 dc013 dc022 dc023 dc033 dc111 dc112 dc113 dc122 dc123 dc133
        du1 du2 du3 dv1 dv2 dv3 := by
  simp only [dBrestDir, symQuad, symBilin]; ring

private lemma B1_split_abstract
    (c011 c012 c013 c022 c023 c033 c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3 : K) :
    -symQuad (c011 + 3 * c111) (c012 + 3 * c112) (c013 + 3 * c113)
        (c022 + 3 * c122) (c023 + 3 * c123) (c033 + 3 * c133)
        (u1 + 3 * v1) (u2 + 3 * v2) (u3 + 3 * v3) =
    -symQuad c011 c012 c013 c022 c023 c033 u1 u2 u3 -
      3 * (symQuad c111 c112 c113 c122 c123 c133 u1 u2 u3 +
        2 * symBilin c011 c012 c013 c022 c023 c033 u1 u2 u3 v1 v2 v3 +
        3 * (2 * symBilin c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3 +
          symQuad c011 c012 c013 c022 c023 c033 v1 v2 v3 +
          3 * symQuad c111 c112 c113 c122 c123 c133 v1 v2 v3)) := by
  simp only [symQuad, symBilin]; ring

private lemma dBrestDir_linear
    (c011 c012 c013 c022 c023 c033 c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3 : K)
    (dc011 dc012 dc013 dc022 dc023 dc033 dc111 dc112 dc113 dc122 dc123 dc133 du1 du2 du3 dv1 dv2 dv3 : K)
    (ec011 ec012 ec013 ec022 ec023 ec033 ec111 ec112 ec113 ec122 ec123 ec133 eu1 eu2 eu3 ev1 ev2 ev3 : K)
    (s t : K) :
    s * dBrestDir c011 c012 c013 c022 c023 c033 c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3
          dc011 dc012 dc013 dc022 dc023 dc033 dc111 dc112 dc113 dc122 dc123 dc133 du1 du2 du3 dv1 dv2 dv3 +
      t * dBrestDir c011 c012 c013 c022 c023 c033 c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3
          ec011 ec012 ec013 ec022 ec023 ec033 ec111 ec112 ec113 ec122 ec123 ec133 eu1 eu2 eu3 ev1 ev2 ev3 =
    dBrestDir c011 c012 c013 c022 c023 c033 c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3
      (s * dc011 + t * ec011) (s * dc012 + t * ec012) (s * dc013 + t * ec013)
      (s * dc022 + t * ec022) (s * dc023 + t * ec023) (s * dc033 + t * ec033)
      (s * dc111 + t * ec111) (s * dc112 + t * ec112) (s * dc113 + t * ec113)
      (s * dc122 + t * ec122) (s * dc123 + t * ec123) (s * dc133 + t * ec133)
      (s * du1 + t * eu1) (s * du2 + t * eu2) (s * du3 + t * eu3)
      (s * dv1 + t * ev1) (s * dv2 + t * ev2) (s * dv3 + t * ev3) := by
  simp only [dBrestDir, symQuad, symBilin]; ring

private lemma dBrestDir_cyc
    (c011 c012 c013 c022 c023 c033 c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3 : K)
    (dc011 dc012 dc013 dc022 dc023 dc033 dc111 dc112 dc113 dc122 dc123 dc133 du1 du2 du3 dv1 dv2 dv3 : K) :
    dBrestDir c022 c023 c012 c033 c013 c011 c122 c123 c112 c133 c113 c111 u2 u3 u1 v2 v3 v1
      dc022 dc023 dc012 dc033 dc013 dc011 dc122 dc123 dc112 dc133 dc113 dc111 du2 du3 du1 dv2 dv3 dv1 =
    dBrestDir c011 c012 c013 c022 c023 c033 c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3
      dc011 dc012 dc013 dc022 dc023 dc033 dc111 dc112 dc113 dc122 dc123 dc133 du1 du2 du3 dv1 dv2 dv3 := by
  simp only [dBrestDir, symQuad, symBilin]; ring

private lemma dBrestDir_euler
    (c011 c012 c013 c022 c023 c033 c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3 : K) :
    dBrestDir c011 c012 c013 c022 c023 c033 c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3
      (2 * c011) (2 * c012) (2 * c013) (2 * c022) (2 * c023) (2 * c033)
      (2 * c111) (2 * c112) (2 * c113) (2 * c122) (2 * c123) (2 * c133)
      (2 * u1) (2 * u2) (2 * u3) (2 * v1) (2 * v2) (2 * v3) =
    6 * (symQuad c111 c112 c113 c122 c123 c133 u1 u2 u3 +
      2 * symBilin c011 c012 c013 c022 c023 c033 u1 u2 u3 v1 v2 v3 +
      3 * (2 * symBilin c111 c112 c113 c122 c123 c133 u1 u2 u3 v1 v2 v3 +
        symQuad c011 c012 c013 c022 c023 c033 v1 v2 v3 +
        3 * symQuad c111 c112 c113 c122 c123 c133 v1 v2 v3)) := by
  simp only [dBrestDir, symQuad, symBilin]; ring

private lemma T0_eq (a b c d e f x y z : K) :
    -symQuad (cof0_11 a b c d e f x y z) (cof0_12 a b c d e f x y z) (cof0_13 a b c d e f x y z)
             (cof0_22 a b c d e f x y z) (cof0_23 a b c d e f x y z) (cof0_33 a b c d e f x y z)
             (gH0x a b c d e f x y z) (gH0y a b c d e f x y z) (gH0z a b c d e f x y z) =
      CycleCubic.s4 a b c d e f * U0 a b c d e f x y z * H0 a b c d e f x y z +
        rem0 a b c d e f x y z + 3 * rem1 a b c d e f x y z := by
  simp only [symQuad, cof0_11, cof0_12, cof0_13, cof0_22, cof0_23, cof0_33,
    gH0x, gH0y, gH0z, CycleCubic.s4, U0, H0, rem0, rem0Orb, rem1, rem1Orb]
  ring

private lemma dT0_x_eq (a b c d e f x y z : K) :
    -symQuad (e*f*z) (-2*d*f*x)
             (d*e*y) (d*f*y)
             (d*f*z) (-2*d^2*x)
             (gH0x a b c d e f x y z) (gH0y a b c d e f x y z) (gH0z a b c d e f x y z) -
      2 * symBilin (cof0_11 a b c d e f x y z) (cof0_12 a b c d e f x y z) (cof0_13 a b c d e f x y z)
                   (cof0_22 a b c d e f x y z) (cof0_23 a b c d e f x y z) (cof0_33 a b c d e f x y z)
                   (gH0x a b c d e f x y z) (gH0y a b c d e f x y z) (gH0z a b c d e f x y z)
                   (-a*e*f*z + c*d^2*z - 2*d^2*f*x) (a*e^2*y - b*d*f*y + d*e*f*z)
                   (2*a*e*f*x - 2*c*d^2*x + d*e*f*y) =
      CycleCubic.s4 a b c d e f *
        ((2 * d * x * y + f * z ^ 2) * H0 a b c d e f x y z -
          3 * U0 a b c d e f x y z * d ^ 2 * f * x ^ 2) +
        3 * drem0xDiv3 a b c d e f x y z + 3 * drem1x a b c d e f x y z := by
  simp only [symQuad, symBilin, cof0_11, cof0_12, cof0_13, cof0_22, cof0_23, cof0_33,
    gH0x, gH0y, gH0z, CycleCubic.s4, U0, H0, drem0xDiv3, drem1x, drem1OrbX, drem1OrbY, drem1OrbZ]
  ring

lemma three_wx (a b c d e f x y z : K) :
    3 * wx a b c d e f x y z =
      ThetaX a b c d e f x y z - CycleCubic.s4 a b c d e f * H0 a b c d e f x y z * Ux a b c d e f x y z := by
  have hc11 : cof11 a b c d e f x y z = cof0_11 a b c d e f x y z + 3 * cof1_11 a b c d e f x y z := by
    simp only [cof11, cof0_11, cof1_11, m22, m23, m33]; ring
  have hc12 : cof12 a b c d e f x y z = cof0_12 a b c d e f x y z + 3 * cof1_12 a b c d e f x y z := by
    simp only [cof12, cof0_12, cof1_12, m12, m13, m23, m33]; ring
  have hc13 : cof13 a b c d e f x y z = cof0_13 a b c d e f x y z + 3 * cof1_13 a b c d e f x y z := by
    simp only [cof13, cof0_13, cof1_13, m12, m13, m22, m23]; ring
  have hc22 : cof22 a b c d e f x y z = cof0_22 a b c d e f x y z + 3 * cof1_22 a b c d e f x y z := by
    simp only [cof22, cof0_22, cof1_22, m11, m13, m33]; ring
  have hc23 : cof23 a b c d e f x y z = cof0_23 a b c d e f x y z + 3 * cof1_23 a b c d e f x y z := by
    simp only [cof23, cof0_23, cof1_23, m11, m12, m13, m23]; ring
  have hc33 : cof33 a b c d e f x y z = cof0_33 a b c d e f x y z + 3 * cof1_33 a b c d e f x y z := by
    simp only [cof33, cof0_33, cof1_33, m11, m12, m22]; ring
  have hg1 : gHx a b c d e f x y z = gH0x a b c d e f x y z + 3 * gH1x a b c d e f x y z := by
    simp only [gHx, gH0x, gH1x]; ring
  have hg2 : gHy a b c d e f x y z = gH0y a b c d e f x y z + 3 * gH1y a b c d e f x y z := by
    simp only [gHy, gHx, gH0y, gH0x, gH1y, gH1x]; ring
  have hg3 : gHz a b c d e f x y z = gH0z a b c d e f x y z + 3 * gH1z a b c d e f x y z := by
    simp only [gHz, gHx, gH0z, gH0x, gH1z, gH1x]; ring
  have hdg1 : dgHxX a b c d e f x y z = (-a*e*f*z + c*d^2*z - 2*d^2*f*x) + 3 * (2*a*b*f*y + a*e*f*z - c*d^2*z) := by
    simp only [dgHxX]; ring
  have hdg2 : dgHyX a b c d e f x y z = (a*e^2*y - b*d*f*y + d*e*f*z) + 3 * (3*a*b*c*z + 2*a*b*f*x - a*e^2*y + b*d*f*y) := by
    simp only [dgHyX]; ring
  have hdg3 : dgHzX a b c d e f x y z = (2*a*e*f*x - 2*c*d^2*x + d*e*f*y) + 3 * (3*a*b*c*y + 2*a*c*e*z) := by
    simp only [dgHzX]; ring
  have hdc11 : 0 * m33 a b c d e f x y z + m22 a b c d e f x y z * f - 2 * m23 a b c d e f x y z * 0 =
      (e*f*z) + 3 * (b*f*y) := by
    simp only [m22, m23, m33]; ring
  have hdc12 : 0 * m23 a b c d e f x y z + m13 a b c d e f x y z * 0 -
      d * m33 a b c d e f x y z - m12 a b c d e f x y z * f =
      (-2*d*f*x) + 3 * (-c*d*z) := by
    simp only [m12, m13, m23, m33]; ring
  have hdc13 : d * m23 a b c d e f x y z + m12 a b c d e f x y z * 0 -
      0 * m22 a b c d e f x y z - m13 a b c d e f x y z * 0 =
      (d*e*y) + 3 * (0) := by
    simp only [m12, m13, m22, m23]; ring
  have hdc22 : 3 * a * m33 a b c d e f x y z + m11 a b c d e f x y z * f - 2 * m13 a b c d e f x y z * 0 =
      (d*f*y) + 3 * (3*a*c*z + 2*a*f*x) := by
    simp only [m11, m13, m33]; ring
  have hdc23 : d * m13 a b c d e f x y z + m12 a b c d e f x y z * 0 -
      3 * a * m23 a b c d e f x y z - m11 a b c d e f x y z * 0 =
      (d*f*z) + 3 * (-a*e*y) := by
    simp only [m11, m12, m13, m23]; ring
  have hdc33 : 3 * a * m22 a b c d e f x y z + m11 a b c d e f x y z * 0 - 2 * m12 a b c d e f x y z * d =
      (-2*d^2*x) + 3 * (3*a*b*y + a*e*z) := by
    simp only [m11, m12, m22]; ring
  have hB1 := dB1_split_abstract
    (cof0_11 a b c d e f x y z) (cof0_12 a b c d e f x y z) (cof0_13 a b c d e f x y z)
    (cof0_22 a b c d e f x y z) (cof0_23 a b c d e f x y z) (cof0_33 a b c d e f x y z)
    (cof1_11 a b c d e f x y z) (cof1_12 a b c d e f x y z) (cof1_13 a b c d e f x y z)
    (cof1_22 a b c d e f x y z) (cof1_23 a b c d e f x y z) (cof1_33 a b c d e f x y z)
    (gH0x a b c d e f x y z) (gH0y a b c d e f x y z) (gH0z a b c d e f x y z)
    (gH1x a b c d e f x y z) (gH1y a b c d e f x y z) (gH1z a b c d e f x y z)
    (e*f*z) (-2*d*f*x) (d*e*y)
    (d*f*y) (d*f*z) (-2*d^2*x)
    (b*f*y) (-c*d*z) (0)
    (3*a*c*z + 2*a*f*x) (-a*e*y) (3*a*b*y + a*e*z)
    (-a*e*f*z + c*d^2*z - 2*d^2*f*x) (a*e^2*y - b*d*f*y + d*e*f*z) (2*a*e*f*x - 2*c*d^2*x + d*e*f*y)
    (2*a*b*f*y + a*e*f*z - c*d^2*z) (3*a*b*c*z + 2*a*b*f*x - a*e^2*y + b*d*f*y) (3*a*b*c*y + 2*a*c*e*z)
  have hT0 := dT0_x_eq a b c d e f x y z
  have hUx : Ux a b c d e f x y z = 2 * d * x * y + f * z ^ 2 + 3 * a * x ^ 2 := by
    simp only [Ux]; ring
  dsimp only [ThetaX, dThetaDir, wx]
  rw [hdc11, hdc12, hdc13, hdc22, hdc23, hdc33, hc11, hc12, hc13, hc22, hc23, hc33,
    hg1, hg2, hg3, hdg1, hdg2, hdg3, hB1, hT0]
  change _ = _ - 3 * dBrestX a b c d e f x y z -
    3 * CycleCubic.s4 a b c d e f *
      (Ux a b c d e f x y z * H a b c d e f x y z +
        CycleCubic.cubic a b c d e f x y z * (3 * (gH0x a b c d e f x y z + 3 * gH1x a b c d e f x y z))) -
    CycleCubic.s4 a b c d e f * H0 a b c d e f x y z * Ux a b c d e f x y z
  rw [← hg1]
  linear_combination CycleCubic.s4 a b c d e f * H0 a b c d e f x y z * hUx

lemma three_wy (a b c d e f x y z : K) :
    3 * wy a b c d e f x y z =
      ThetaY a b c d e f x y z - CycleCubic.s4 a b c d e f * H0 a b c d e f x y z * Uy a b c d e f x y z := by
  have hs4 : CycleCubic.s4 b c a e f d = CycleCubic.s4 a b c d e f := by simp only [CycleCubic.s4]; ring
  have hH0 : H0 b c a e f d y z x = H0 a b c d e f x y z := by simp only [H0]; ring
  simpa only [wy, ThetaY, Uy, hs4, hH0] using three_wx b c a e f d y z x

private lemma euler_dBrest (a b c d e f x y z : K) :
    x * dBrestX a b c d e f x y z + y * dBrestX b c a e f d y z x + z * dBrestX c a b f d e z x y =
      6 * Brest a b c d e f x y z := by
  have hY : dBrestX b c a e f d y z x =
      dBrestDir
        (cof0_11 a b c d e f x y z) (cof0_12 a b c d e f x y z) (cof0_13 a b c d e f x y z)
        (cof0_22 a b c d e f x y z) (cof0_23 a b c d e f x y z) (cof0_33 a b c d e f x y z)
        (cof1_11 a b c d e f x y z) (cof1_12 a b c d e f x y z) (cof1_13 a b c d e f x y z)
        (cof1_22 a b c d e f x y z) (cof1_23 a b c d e f x y z) (cof1_33 a b c d e f x y z)
        (gH0x a b c d e f x y z) (gH0y a b c d e f x y z) (gH0z a b c d e f x y z)
        (gH1x a b c d e f x y z) (gH1y a b c d e f x y z) (gH1z a b c d e f x y z)
        (-2*e^2*y) (e*f*z) (d*e*x)
        (d*f*x) (-2*d*e*y) (d*e*z)
        (3*b*c*z + b*f*x) (0) (-b*f*z)
        (c*d*z) (-a*e*x) (3*a*b*x + 2*b*d*y)
        (-2*a*e^2*y + 2*b*d*f*y + d*e*f*z) (a*e^2*x - b*d*f*x - 2*d*e^2*y) (b*f^2*z - c*d*e*z + d*e*f*x)
        (3*a*b*c*z + 2*a*b*f*x) (-a*e^2*x + 2*b*c*d*z + b*d*f*x) (3*a*b*c*x + 2*b*c*d*y - b*f^2*z + c*d*e*z) := by
    rw [← dBrestDir_cyc]
    unfold dBrestX
    congr 1 <;> ((try dsimp only [cof0_11, cof0_12, cof0_13, cof0_22, cof0_23, cof0_33,
      cof1_11, cof1_12, cof1_13, cof1_22, cof1_23, cof1_33,
      gH0x, gH0y, gH0z, gH1x, gH1y, gH1z]); ring)
  have hZ : dBrestX c a b f d e z x y =
      dBrestDir
        (cof0_11 a b c d e f x y z) (cof0_12 a b c d e f x y z) (cof0_13 a b c d e f x y z)
        (cof0_22 a b c d e f x y z) (cof0_23 a b c d e f x y z) (cof0_33 a b c d e f x y z)
        (cof1_11 a b c d e f x y z) (cof1_12 a b c d e f x y z) (cof1_13 a b c d e f x y z)
        (cof1_22 a b c d e f x y z) (cof1_23 a b c d e f x y z) (cof1_33 a b c d e f x y z)
        (gH0x a b c d e f x y z) (gH0y a b c d e f x y z) (gH0z a b c d e f x y z)
        (gH1x a b c d e f x y z) (gH1y a b c d e f x y z) (gH1z a b c d e f x y z)
        (e*f*x) (e*f*y) (-2*e*f*z)
        (-2*f^2*z) (d*f*x) (d*e*y)
        (3*b*c*y + 2*c*e*z) (-c*d*x) (-b*f*y)
        (3*a*c*x + c*d*y) (0) (a*e*x)
        (-a*e*f*x + c*d^2*x + d*e*f*y) (-2*b*f^2*z + 2*c*d*e*z + d*e*f*x) (b*f^2*y - c*d*e*y - 2*e*f^2*z)
        (3*a*b*c*y + 2*a*c*e*z + a*e*f*x - c*d^2*x) (3*a*b*c*x + 2*b*c*d*y) (2*a*c*e*x - b*f^2*y + c*d*e*y) := by
    rw [← dBrestDir_cyc, ← dBrestDir_cyc]
    unfold dBrestX
    congr 1 <;> ((try dsimp only [cof0_11, cof0_12, cof0_13, cof0_22, cof0_23, cof0_33,
      cof1_11, cof1_12, cof1_13, cof1_22, cof1_23, cof1_33,
      gH0x, gH0y, gH0z, gH1x, gH1y, gH1z]); ring)
  rw [hY, hZ]
  unfold dBrestX Brest
  rw [dBrestDir_linear, ← one_mul (dBrestDir _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _),
    dBrestDir_linear, ← dBrestDir_euler]
  congr 1 <;> (dsimp only [cof0_11, cof0_12, cof0_13, cof0_22, cof0_23, cof0_33,
    cof1_11, cof1_12, cof1_13, cof1_22, cof1_23, cof1_33,
    gH0x, gH0y, gH0z, gH1x, gH1y, gH1z]; ring)

lemma euler_w (a b c d e f x y z : K) :
    x * wx a b c d e f x y z + y * wy a b c d e f x y z + z * wz a b c d e f x y z =
      2 * Theta a b c d e f x y z -
        CycleCubic.s4 a b c d e f * H0 a b c d e f x y z * CycleCubic.cubic a b c d e f x y z := by
  have hrem0 : x * drem0xDiv3 a b c d e f x y z + y * drem0xDiv3 b c a e f d y z x +
      z * drem0xDiv3 c a b f d e z x y = 2 * rem0 a b c d e f x y z := by
    simp only [drem0xDiv3, rem0, rem0Orb]; ring
  have hrem1 : x * drem1x a b c d e f x y z + y * drem1x b c a e f d y z x +
      z * drem1x c a b f d e z x y = 6 * rem1 a b c d e f x y z := by
    simp only [drem1x, drem1OrbX, drem1OrbY, drem1OrbZ, rem1, rem1Orb]; ring
  have hBrest := euler_dBrest a b c d e f x y z
  have hT0 := T0_eq a b c d e f x y z
  have hB1 : borderedHessian a b c d e f x y z =
      -symQuad (cof0_11 a b c d e f x y z) (cof0_12 a b c d e f x y z) (cof0_13 a b c d e f x y z)
               (cof0_22 a b c d e f x y z) (cof0_23 a b c d e f x y z) (cof0_33 a b c d e f x y z)
               (gH0x a b c d e f x y z) (gH0y a b c d e f x y z) (gH0z a b c d e f x y z) -
        3 * Brest a b c d e f x y z := by
    have hc11 : cof11 a b c d e f x y z = cof0_11 a b c d e f x y z + 3 * cof1_11 a b c d e f x y z := by
      simp only [cof11, cof0_11, cof1_11, m22, m23, m33]; ring
    have hc12 : cof12 a b c d e f x y z = cof0_12 a b c d e f x y z + 3 * cof1_12 a b c d e f x y z := by
      simp only [cof12, cof0_12, cof1_12, m12, m13, m23, m33]; ring
    have hc13 : cof13 a b c d e f x y z = cof0_13 a b c d e f x y z + 3 * cof1_13 a b c d e f x y z := by
      simp only [cof13, cof0_13, cof1_13, m12, m13, m22, m23]; ring
    have hc22 : cof22 a b c d e f x y z = cof0_22 a b c d e f x y z + 3 * cof1_22 a b c d e f x y z := by
      simp only [cof22, cof0_22, cof1_22, m11, m13, m33]; ring
    have hc23 : cof23 a b c d e f x y z = cof0_23 a b c d e f x y z + 3 * cof1_23 a b c d e f x y z := by
      simp only [cof23, cof0_23, cof1_23, m11, m12, m13, m23]; ring
    have hc33 : cof33 a b c d e f x y z = cof0_33 a b c d e f x y z + 3 * cof1_33 a b c d e f x y z := by
      simp only [cof33, cof0_33, cof1_33, m11, m12, m22]; ring
    have hg1 : gHx a b c d e f x y z = gH0x a b c d e f x y z + 3 * gH1x a b c d e f x y z := by
      simp only [gHx, gH0x, gH1x]; ring
    have hg2 : gHy a b c d e f x y z = gH0y a b c d e f x y z + 3 * gH1y a b c d e f x y z := by
      simp only [gHy, gHx, gH0y, gH0x, gH1y, gH1x]; ring
    have hg3 : gHz a b c d e f x y z = gH0z a b c d e f x y z + 3 * gH1z a b c d e f x y z := by
      simp only [gHz, gHx, gH0z, gH0x, gH1z, gH1x]; ring
    dsimp only [borderedHessian, Brest]
    rw [hc11, hc12, hc13, hc22, hc23, hc33, hg1, hg2, hg3]
    exact B1_split_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hs4Y : CycleCubic.s4 b c a e f d = CycleCubic.s4 a b c d e f := by simp only [CycleCubic.s4]; ring
  have hs4Z : CycleCubic.s4 c a b f d e = CycleCubic.s4 a b c d e f := by simp only [CycleCubic.s4]; ring
  have hUY : CycleCubic.cubic b c a e f d y z x = CycleCubic.cubic a b c d e f x y z := by
    simp only [CycleCubic.cubic]; ring
  have hUZ : CycleCubic.cubic c a b f d e z x y = CycleCubic.cubic a b c d e f x y z := by
    simp only [CycleCubic.cubic]; ring
  have hHY : H b c a e f d y z x = H a b c d e f x y z := by
    simp only [H, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33]; ring
  have hHZ : H c a b f d e z x y = H a b c d e f x y z := by
    simp only [H, cof11, cof12, cof13, m11, m12, m13, m22, m23, m33]; ring
  have hU0Y : U0 b c a e f d y z x = U0 a b c d e f x y z := by simp only [U0]; ring
  have hU0Z : U0 c a b f d e z x y = U0 a b c d e f x y z := by simp only [U0]; ring
  have hH0Y : H0 b c a e f d y z x = H0 a b c d e f x y z := by simp only [H0]; ring
  have hH0Z : H0 c a b f d e z x y = H0 a b c d e f x y z := by simp only [H0]; ring
  have hU := euler_U a b c d e f x y z
  have hgH := euler_gH a b c d e f x y z
  have hUdiag : a * x ^ 3 + b * y ^ 3 + c * z ^ 3 = CycleCubic.cubic a b c d e f x y z - U0 a b c d e f x y z := by
    simp only [CycleCubic.cubic, U0]; ring
  have hH0sum : d ^ 2 * f * x ^ 3 + d * e ^ 2 * y ^ 3 + e * f ^ 2 * z ^ 3 = -H0 a b c d e f x y z := by
    simp only [H0]; ring
  dsimp only [wy, wz, wx, Theta]
  rw [hs4Y, hs4Z, hUY, hUZ, hHY, hHZ, hU0Y, hU0Z, hH0Y, hH0Z, hB1, hT0]
  change _ = _
  have hUy' : Ux b c a e f d y z x = Uy a b c d e f x y z := rfl
  have hUz' : Ux c a b f d e z x y = Uz a b c d e f x y z := rfl
  have hgHy' : gHx b c a e f d y z x = gHy a b c d e f x y z := rfl
  have hgHz' : gHx c a b f d e z x y = gHz a b c d e f x y z := rfl
  rw [hUy', hUz', hgHy', hgHz']
  linear_combination hrem0 + hrem1 - hBrest -
    CycleCubic.s4 a b c d e f * H a b c d e f x y z * hU -
    3 * CycleCubic.s4 a b c d e f * CycleCubic.cubic a b c d e f x y z * hgH -
    CycleCubic.s4 a b c d e f * U0 a b c d e f x y z * hH0sum -
    CycleCubic.s4 a b c d e f * H0 a b c d e f x y z * hUdiag

/-- Exact affine-chart reduction of `3 * z * J`, eliminating `w` and `∂_z` completely. -/
theorem three_z_mul_J (a b c d e f x y z : K) :
    3 * z * J a b c d e f x y z =
      3 * CycleCubic.cubic a b c d e f x y z *
          (gHx a b c d e f x y z * ThetaY a b c d e f x y z -
            gHy a b c d e f x y z * ThetaX a b c d e f x y z) -
        H a b c d e f x y z *
          (Ux a b c d e f x y z * ThetaY a b c d e f x y z -
            Uy a b c d e f x y z * ThetaX a b c d e f x y z) +
        6 * Theta a b c d e f x y z *
          (Ux a b c d e f x y z * gHy a b c d e f x y z -
            Uy a b c d e f x y z * gHx a b c d e f x y z) := by
  have hU := euler_U a b c d e f x y z
  have hgH := euler_gH a b c d e f x y z
  have hw := euler_w a b c d e f x y z
  have hwx := three_wx a b c d e f x y z
  have hwy := three_wy a b c d e f x y z
  simp only [J, det3]
  linear_combination
    3 * (gHx a b c d e f x y z * wy a b c d e f x y z -
      gHy a b c d e f x y z * wx a b c d e f x y z) * hU +
    3 * (Uy a b c d e f x y z * wx a b c d e f x y z -
      Ux a b c d e f x y z * wy a b c d e f x y z) * hgH +
    3 * (Ux a b c d e f x y z * gHy a b c d e f x y z -
      Uy a b c d e f x y z * gHx a b c d e f x y z) * hw -
    (3 * CycleCubic.cubic a b c d e f x y z * gHy a b c d e f x y z -
      H a b c d e f x y z * Uy a b c d e f x y z) * hwx +
    (3 * CycleCubic.cubic a b c d e f x y z * gHx a b c d e f x y z -
      H a b c d e f x y z * Ux a b c d e f x y z) * hwy

end Definitions

end CycleCovariants
