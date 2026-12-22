import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-!
# Lifting a plane field on the reflection chart

Use the four physical derivations
`E = x ∂x + t ∂t`, `Y = ∂y`, `P = (a ∂a + 2 b ∂b) / 3`,
`Q = w ∂w / 2 + (2 a ∂a + b ∂b) / 6`. Their divergences are 2, 0, 1, 1.
Only E moves the square root R of −(x^6 + t^6), with E R = 3 R.

Write ξ = ab/w, U = w², l = x³/(2R), A = ab, Z = (R − y³ − lAy)/U,
k = a⁴/(b²w²). All four derivations fix k and l. The chart derivations
below act on Z, ξ, y, U as 3R times the respective partial derivatives,
with ξ and U differentiated logarithmically.
-/

set_option autoImplicit false
noncomputable section
namespace ReflectionLift

variable {K : Type*} [Field K] [CharZero K]

/-- Scaled derivatives in the three plane directions and the extra direction U. -/
def dZ (E : Derivation ℤ K K) (U : K) : Derivation ℤ K K := U • E

def dX (E P : Derivation ℤ K K) (R B : K) : Derivation ℤ K K :=
  B • E + (3 * R) • P

def dY (E Y : Derivation ℤ K K) (R M : K) : Derivation ℤ K K :=
  M • E + (3 * R) • Y

def dU (E Q : Derivation ℤ K K) (R L : K) : Derivation ℤ K K :=
  L • E + (3 * R) • Q

/-- Plane directional and divergence equations. The third condition says
the extra component is independent of U. -/
structure PlaneField (Z ξ y k l : K) (DZ DX DY DU : Derivation ℤ K K)
    (bz bx byy : K) : Prop where
  directional :
      bz * (4*Z*(Z^2-k*ξ^2) + 8*y^3)
        + bx * (-4*k*ξ*(Z^2-k*ξ^2) - 16*ξ^3*k⁻¹ - 4*y^3 - 8*l^2*y^2*ξ)
        + byy * (24*y^2*Z - 12*y^2*ξ - 8*l^2*y*ξ^2) = -4*y*ξ^2
  divergence : ξ * (DZ bz + DY byy) + DX bx = 0
  vertical : DU (Z*bz-k*ξ*bx) = 0

/-- The upper triangular coordinate change to the frame E,Y,P,Q.
Here c = 2t l², h = −t A l, M = 3y² + lA, B = lAy, L = UZ + B/2. -/
structure Coefficients (R U ξ Z k M B L c h bz bx byy i j p q : K) : Prop where
  radial : 3*R*i = h + U*c*bz + M*j + B*p + L*q
  direct : j = c*byy
  first : ξ*p = c*bx
  second : U*q = c*(Z*bz-k*ξ*bx)

/-- The divergence of a lifted field is its logarithmic U-component. -/
theorem lift_divergence (E Y P Q : Derivation ℤ K K)
    (R U ξ Z k M B L c h bz bx byy i j p q : K)
    (hR : R ≠ 0) (hU : U ≠ 0) (hξ : ξ ≠ 0)
    (eR : E R = 3*R) (eU : E U = 0) (eξ : E ξ = 0)
    (eM : E M = 0) (eB : E B = 0) (eL : E L = 3*R)
    (ec : E c = c) (eh : E h = h)
    (yc : Y c = 0) (pc : P c = 0) (qc : Q c = 0)
    (pξ : P ξ = ξ) (qu : Q U = U)
    (plane : ξ*(dZ E U bz + dY E Y R M byy) + dX E P R B bx = 0)
    (extra : dU E Q R L (Z*bz-k*ξ*bx) = 0)
    (bind : Coefficients R U ξ Z k M B L c h bz bx byy i j p q) :
    E i + 2*i + Y j + P p + p + Q q + q = q := by
  have h3 : E (3 : K) = 0 := E.map_natCast 3
  have er := congrArg E bind.radial
  have ej := congrArg E bind.direct
  have yj := congrArg Y bind.direct
  have ep := congrArg E bind.first
  have pp := congrArg P bind.first
  have eq' := congrArg E bind.second
  have qq := congrArg Q bind.second
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h3, eR, eU, eξ,
    eM, eB, eL, ec, eh, yc, pc, qc, pξ, qu] at er ej yj ep pp eq' qq
  change ξ * (U*E bz + (M*E byy + 3*R*Y byy)) + (B*E bx + 3*R*P bx) = 0 at plane
  change L*E (Z*bz-k*ξ*bx) + 3*R*Q (Z*bz-k*ξ*bx) = 0 at extra
  have first : U*c*E bz + M*(E j-j) + B*(E p-p) + 3*R*(Y j+P p+p) = 0 := by
    apply mul_left_cancel₀ hξ
    linear_combination c*plane + ξ*M*(ej-bind.direct) + 3*R*ξ*yj +
      B*(ep-bind.first) + 3*R*pp
  have second : L*(E q-q) + 3*R*(Q q+q) = 0 := by
    apply mul_left_cancel₀ hU
    linear_combination c*extra + L*(eq'-bind.second) + 3*R*qq
  apply mul_left_cancel₀ (show 3*R ≠ 0 by exact mul_ne_zero (by norm_num) hR)
  linear_combination er - bind.radial + first + second

/-- The plane contraction after the same triangular change of variables.
The formula uses only the directional identity of the plane field. -/
theorem lift_directional (R w ξ Z k l y t bz bx byy i j p q : K)
    (chart : R = w^2*Z+y^3+l*ξ*w*y)
    (plane : bz * (4*Z*(Z^2-k*ξ^2) + 8*y^3)
        + bx * (-4*k*ξ*(Z^2-k*ξ^2) - 16*ξ^3*k⁻¹ - 4*y^3 - 8*l^2*y^2*ξ)
        + byy * (24*y^2*Z - 12*y^2*ξ - 8*l^2*y*ξ^2) = -4*y*ξ^2)
    (bind : Coefficients R (w^2) ξ Z k (3*y^2+l*ξ*w) (l*ξ*w*y)
      (w^2*Z+l*ξ*w*y/2) (2*t*l^2) (-t*ξ*w*l) bz bx byy i j p q) :
    i*(-6*R^2 + 6*l*R*ξ*w*y)
    + j*(6*y^5 + 2*l*R*ξ*w + 3*y^2*ξ*w^2)
    + p*(2*l*R*ξ*w*y + ξ*w^2*y^3 + 2*k*ξ^2*w^4 + 4*ξ^4*w^2*k⁻¹)
    + q*(R^2-y^6-l*R*ξ*w*y+2*w^6+k*ξ^2*w^4) = t*(2*l*R)*ξ*w := by
  subst R
  linear_combination
      (-2*(w^2*Z+y^3))*bind.radial
    + w^2*(2*l^2*ξ^2*y + 3*ξ*y^2 - 6*y^2*Z)*bind.direct
    + w^2*(2*k*ξ*w^2 + 2*l^2*ξ*y^2 + y^3 + 4*ξ^3*k⁻¹)*bind.first
    + w^2*(k*ξ^2 + 2*w^2 - Z^2)*bind.second
    - (t*l^2*w^2/2)*plane

/-- The physical frame, evaluated in a field extension containing a root R. -/
structure Frame (E Y P Q : Derivation ℤ K K) (x y w a b t R : K) : Prop where
  root : R^2 = -(x^6+t^6)
  root_ne : R ≠ 0
  w_ne : w ≠ 0
  a_ne : a ≠ 0
  b_ne : b ≠ 0
  e : E x = x ∧ E y = 0 ∧ E w = 0 ∧ E a = 0 ∧ E b = 0 ∧ E t = t ∧ E R = 3*R
  direct : Y x = 0 ∧ Y y = 1 ∧ Y w = 0 ∧ Y a = 0 ∧ Y b = 0 ∧ Y t = 0 ∧ Y R = 0
  first : P x = 0 ∧ P y = 0 ∧ P w = 0 ∧ P a = a/3 ∧ P b = 2*b/3 ∧ P t = 0 ∧ P R = 0
  second : Q x = 0 ∧ Q y = 0 ∧ Q w = w/2 ∧ Q a = a/3 ∧ Q b = b/6 ∧ Q t = 0 ∧ Q R = 0

/-- In the E,Y,P,Q frame the component weights are 2,0,1,1. -/
def frameDefect (E Y P Q : Derivation ℤ K K) (F i j p q : K) : K :=
  i*E F + j*Y F + p*P F + q*Q F - F*(E i+2*i+Y j+P p+p+Q q+q)

def sextic (x y w a b t : K) : K :=
  x^6+y^6+w^6+a^6+b^6+t^6+a*b*(x^3*y+y^3*w)

def xi (a b w : K) := a*b/w

def scale (x R : K) := x^3/(2*R)

def parameter (a b w : K) := a^4/(b^2*w^2)

def coord (R y w l ξ : K) : K := (R-y^3-l*ξ*w*y)/w^2

/-- The action of the four scaled chart derivatives. -/
structure Coordinates (DZ DX DY DU : Derivation ℤ K K) (Z ξ y k l R : K) : Prop where
  dz : DZ Z = 3*R ∧ DZ ξ = 0 ∧ DZ y = 0 ∧ DZ k = 0 ∧ DZ l = 0
  dx : DX Z = 0 ∧ DX ξ = 3*R*ξ ∧ DX y = 0 ∧ DX k = 0 ∧ DX l = 0
  dy : DY Z = 0 ∧ DY ξ = 0 ∧ DY y = 3*R ∧ DY k = 0 ∧ DY l = 0
  du : DU Z = 0 ∧ DU ξ = 0 ∧ DU y = 0 ∧ DU k = 0 ∧ DU l = 0

variable {E Y P Q : Derivation ℤ K K} {x y w a b t R ξ l k Z : K}

omit [CharZero K] in
private theorem deriv_nat (D : Derivation ℤ K K) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : K) = 0 := D.map_natCast n

theorem Frame.scale_rules (f : Frame E Y P Q x y w a b t R) (hl : l = scale x R) :
    E l = 0 ∧ Y l = 0 ∧ P l = 0 ∧ Q l = 0 := by
  subst l
  obtain ⟨ex, _, _, _, _, _, er⟩ := f.e
  obtain ⟨yx, _, _, _, _, _, yr⟩ := f.direct
  obtain ⟨px, _, _, _, _, _, pr⟩ := f.first
  obtain ⟨qx, _, _, _, _, _, qr⟩ := f.second
  simp only [scale, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, ex, er, yx, yr, px, pr, qx, qr, deriv_nat E 2, deriv_nat Y 2, deriv_nat P 2, deriv_nat Q 2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem Frame.parameter_rules (f : Frame E Y P Q x y w a b t R)
    (hk : k = parameter a b w) : E k = 0 ∧ Y k = 0 ∧ P k = 0 ∧ Q k = 0 := by
  subst k
  obtain ⟨_, _, ew, ea, eb, _, _⟩ := f.e
  obtain ⟨_, _, yw, ya, yb, _, _⟩ := f.direct
  obtain ⟨_, _, pw, pa, pb, _, _⟩ := f.first
  obtain ⟨_, _, qw, qa, qb, _, _⟩ := f.second
  simp only [parameter, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, ew, ea, eb, yw, ya, yb, pw, pa, pb, qw, qa, qb]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem Frame.xi_rules (f : Frame E Y P Q x y w a b t R) (hξ : ξ = xi a b w) :
    E ξ = 0 ∧ Y ξ = 0 ∧ P ξ = ξ ∧ Q ξ = 0 := by
  subst ξ
  obtain ⟨_, _, ew, ea, eb, _, _⟩ := f.e
  obtain ⟨_, _, yw, ya, yb, _, _⟩ := f.direct
  obtain ⟨_, _, pw, pa, pb, _, _⟩ := f.first
  obtain ⟨_, _, qw, qa, qb, _, _⟩ := f.second
  simp only [xi, Derivation.leibniz_div, Derivation.leibniz,
    smul_eq_mul, ew, ea, eb, yw, ya, yb, pw, pa, pb, qw, qa, qb]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [f.w_ne] <;> ring

omit [CharZero K] in
theorem Frame.equation (f : Frame E Y P Q x y w a b t R)
    (hz : Z = coord R y w l ξ) : R = w^2*Z+y^3+l*ξ*w*y := by
  rw [hz, coord]
  field_simp [f.w_ne]
  ring

theorem Frame.coord_rules (f : Frame E Y P Q x y w a b t R) (hξ : ξ = xi a b w)
    (hl : l = scale x R) (hz : Z = coord R y w l ξ) :
    w^2*E Z = 3*R ∧ w^2*Y Z = -(3*y^2+l*ξ*w) ∧
    w^2*P Z = -(l*ξ*w*y) ∧ w^2*Q Z = -(w^2*Z+l*ξ*w*y/2) := by
  obtain ⟨eξ,yξ,pξ,qξ⟩ := f.xi_rules hξ
  obtain ⟨el,yl,pl,ql⟩ := f.scale_rules hl
  obtain ⟨_, ey, ew, _, _, _, er⟩ := f.e
  obtain ⟨_, yy, yw, _, _, _, yr⟩ := f.direct
  obtain ⟨_, py, pw, _, _, _, pr⟩ := f.first
  obtain ⟨_, qy, qw, _, _, _, qr⟩ := f.second
  have e := congrArg E (f.equation hz)
  have j := congrArg Y (f.equation hz)
  have p := congrArg P (f.equation hz)
  have q := congrArg Q (f.equation hz)
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat, ey, ew, er, yy, yw, yr, py, pw, pr, qy, qw, qr,
    el, yl, pl, ql, eξ, yξ, pξ, qξ] at e j p q
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -e
  · linear_combination -j
  · linear_combination -p
  · linear_combination -q

theorem Frame.coordinates (f : Frame E Y P Q x y w a b t R)
    (hξ : ξ = xi a b w) (hl : l = scale x R) (hk : k = parameter a b w)
    (hz : Z = coord R y w l ξ) :
    Coordinates (dZ E (w^2)) (dX E P R (l*ξ*w*y)) (dY E Y R (3*y^2+l*ξ*w))
      (dU E Q R (w^2*Z+l*ξ*w*y/2)) Z ξ y k l R := by
  obtain ⟨eξ,yξ,pξ,qξ⟩ := f.xi_rules hξ
  obtain ⟨el,yl,pl,ql⟩ := f.scale_rules hl
  obtain ⟨ek,yk,pk,qk⟩ := f.parameter_rules hk
  obtain ⟨ez,yz,pz,qz⟩ := f.coord_rules hξ hl hz
  have ey := f.e.2.1
  have yy := f.direct.2.1
  have py := f.first.2.1
  have qy := f.second.2.1
  constructor
  · refine ⟨ez, ?_, ?_, ?_, ?_⟩
    all_goals simp only [dZ, smul_apply, smul_eq_mul, eξ, ey, ek, el, mul_zero]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change l*ξ*w*y*E Z+3*R*P Z = 0
      apply mul_left_cancel₀ (pow_ne_zero 2 f.w_ne)
      linear_combination l*ξ*w*y*ez + 3*R*pz
    all_goals simp [dX, eξ, pξ, ey, py, ek, pk, el, pl]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (3*y^2+l*ξ*w)*E Z+3*R*Y Z = 0
      apply mul_left_cancel₀ (pow_ne_zero 2 f.w_ne)
      linear_combination (3*y^2+l*ξ*w)*ez + 3*R*yz
    all_goals simp [dY, eξ, yξ, ey, yy, ek, yk, el, yl]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (w^2*Z+l*ξ*w*y/2)*E Z+3*R*Q Z = 0
      apply mul_left_cancel₀ (pow_ne_zero 2 f.w_ne)
      linear_combination (w^2*Z+l*ξ*w*y/2)*ez + 3*R*qz
    all_goals simp [dU, eξ, qξ, ey, qy, ek, qk, el, ql]

/-- Frame derivatives of the physical sextic. -/
theorem Frame.contractions (f : Frame E Y P Q x y w a b t R) (F : K)
    (hf : F = sextic x y w a b t) :
    E F = -6*R^2 + 3*x^3*a*b*y ∧
    Y F = 6*y^5 + x^3*a*b + 3*y^2*a*b*w ∧
    P F = x^3*a*b*y + a*b*w*y^3 + 2*a^6 + 4*b^6 ∧
    Q F - F = R^2-y^6-x^3*a*b*y/2+2*w^6+a^6 := by
  subst F
  obtain ⟨ex, ey, ew, ea, eb, et, _⟩ := f.e
  obtain ⟨yx, yy, yw, ya, yb, yt, _⟩ := f.direct
  obtain ⟨px, py, pw, pa, pb, pt, _⟩ := f.first
  obtain ⟨qx, qy, qw, qa, qb, qt, _⟩ := f.second
  simp only [sextic, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, ex, ey, ew, ea, eb, et,
    yx, yy, yw, ya, yb, yt, px, py, pw, pa, pb, pt, qx, qy, qw, qa, qb, qt, f.root]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The four frame coefficients give a strict field over the root extension. -/
theorem Frame.strict (f : Frame E Y P Q x y w a b t R)
    (hξ : ξ = xi a b w) (hl : l = scale x R) (hk : k = parameter a b w)
    (hz : Z = coord R y w l ξ) (bz bx byy i j p q : K)
    (plane : PlaneField Z ξ y k l (dZ E (w^2)) (dX E P R (l*ξ*w*y))
      (dY E Y R (3*y^2+l*ξ*w)) (dU E Q R (w^2*Z+l*ξ*w*y/2)) bz bx byy)
    (bind : Coefficients R (w^2) ξ Z k (3*y^2+l*ξ*w) (l*ξ*w*y)
      (w^2*Z+l*ξ*w*y/2) (2*t*l^2) (-t*ξ*w*l) bz bx byy i j p q) :
    frameDefect E Y P Q (sextic x y w a b t) i j p q = x^3*a*b*t ∧
    E i + 2*i + Y j + P p + p + Q q + q = q := by
  obtain ⟨eξ, _, pξ, _⟩ := f.xi_rules hξ
  obtain ⟨el, yl, pl, ql⟩ := f.scale_rules hl
  obtain ⟨_, ey, ew, _, _, et, er⟩ := f.e
  have yt := f.direct.2.2.2.2.2.1
  have pt := f.first.2.2.2.2.2.1
  have qt := f.second.2.2.2.2.2.1
  have qw := f.second.2.2.1
  have hξ0 : ξ ≠ 0 := by
    rw [hξ, xi]
    exact div_ne_zero (mul_ne_zero f.a_ne f.b_ne) f.w_ne
  have extra := lift_divergence E Y P Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    f.root_ne (pow_ne_zero 2 f.w_ne) hξ0 er ?_ eξ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    pξ ?_ plane.divergence plane.vertical bind
  case' refine_4 =>
    have ez := (f.coord_rules hξ hl hz).1
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      deriv_nat E 2, ey, ew, el, eξ]
    linear_combination ez
  all_goals
    try
      simp only [map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, deriv_nat E 2, deriv_nat E 3,
        deriv_nat Y 2, deriv_nat P 2, deriv_nat Q 2, ey, ew, el, yl, pl, ql, et,
        yt, pt, qt, eξ, qw]
      ring
  refine ⟨?_, extra⟩
  have hd := lift_directional R w ξ Z k l y t bz bx byy i j p q
    (f.equation hz) plane.directional bind
  have hx3 : 2*l*R=x^3 := by rw [hl, scale]; field_simp [f.root_ne]
  have ha : ξ*w=a*b := by rw [hξ, xi, div_mul_cancel₀ _ f.w_ne]
  have ha6 : k*ξ^2*w^4=a^6 := by
    rw [hk, hξ, parameter, xi]
    field_simp [f.w_ne, f.b_ne]
  have hb6 : ξ^4*w^2*k⁻¹=b^6 := by
    rw [hk, hξ, parameter, xi]
    field_simp [f.w_ne, f.a_ne, f.b_ne]
  obtain ⟨fe, fy, fp, fq⟩ := f.contractions _ rfl
  rw [frameDefect, extra, fe, fy, fp]
  rw [← hx3, ← ha6, ← hb6]
  rw [← hx3, ← ha6] at fq
  linear_combination hd + q*fq -
    (6*l*R*y*i + (2*l*R+3*y^2*w)*j + (2*l*R*y+w*y^3)*p - l*R*y*q - 2*l*R*t)*ha

end ReflectionLift
