import Proposal.PlaneLift
import Proposal.PlaneEncoding

/-! The Euler derivatives of the four sparse tables give the physical field
on the chart z = Z/ξ, r = y/ξ. -/

set_option autoImplicit false
noncomputable section
namespace ReflectionLift

open Plane408

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- In compressed coordinates the degree-28 tables use the monomials
p = r³ and u = −l²/r. -/
private theorem euler_chain (f : Form) (D : Derivation ℤ K K) (z r l k a b : K)
    (hz : D z = a*z) (hr : D r = b*r) (hl : D l = 0) (hk : D k = 0) :
    D (f.eval z (r^3) (-l^2/r) k) =
      a*f.dz z (r^3) (-l^2/r) k + b*f.dy z (r^3) (-l^2/r) k := by
  refine f.chain D z (r^3) (-l^2/r) k a b hz ?_ ?_ hk
  · rw [Derivation.leibniz_pow, hr]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · rw [Derivation.leibniz_div, map_neg, Derivation.leibniz_pow, hr, hl]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    by_cases h : r = 0
    · simp [h]
    field_simp
    ring

private theorem homogeneous_direction (z r p u k h a b c ξ Z y l : K)
    (hξ : ξ ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0) (hh : h ≠ 0)
    (hZ : Z = z*ξ) (hy : y = r*ξ) (hp : p = r^3) (hu : u = -l^2/r)
    (hd : a*(4*k*z*(z^2-k)+8*k*p) +
      b*(4*(k*(z^2-k)^2-4+k*p*(8*z-4+4*u))-z*(4*k*z*(z^2-k)+8*k*p)
        -k*p*(24*z-12+8*u)) + c*(k*p*(24*z-12+8*u)) = 48*k*h) :
    (-r*a/(12*h)) * (4*Z*(Z^2-k*ξ^2) + 8*y^3)
    + (-r*b/(12*h)) * (-4*k*ξ*(Z^2-k*ξ^2) - 16*ξ^3*k⁻¹ - 4*y^3 - 8*l^2*y^2*ξ)
    + (-r^2*c/(12*h)) * (24*y^2*Z - 12*y^2*ξ - 8*l^2*y*ξ^2) = -4*y*ξ^2 := by
  subst Z y p u
  have e : (-l^2/r)*r = -l^2 := div_mul_cancel₀ _ hr
  field_simp
  linear_combination -hd + (8*b+8*c)*k*r^2*e

omit [CharZero K] in
private theorem deriv12 (D : Derivation ℤ K K) : D (12 : K) = 0 := D.map_natCast 12

private theorem homogeneous_divergence (DZ DX DY : Derivation ℤ K K)
    (z r h a b c az bz byy cy hz hy ξ R : K) (h0 : h ≠ 0) (hv : ξ ≠ 0)
    (hz0 : z ≠ 0) (hr : r ≠ 0)
    (zr : DZ r = 0) (xr : DX r = -3*R*r) (yr : DY r = 3*R/ξ)
    (za : DZ a = (3*R/(z*ξ))*az) (zh : DZ h = (3*R/(z*ξ))*hz)
    (xb : DX b = -3*R*bz + -3*R*byy) (xh : DX h = -3*R*hz + -3*R*hy)
    (yc : DY c = (3*R/(r*ξ))*cy) (yh : DY h = (3*R/(r*ξ))*hy)
    (hd : h*(az-z*bz+z*(2*c+cy-b-byy)) = (a-z*b)*hz+z*(c-b)*hy) :
    ξ*(DZ (-r*a/(12*h))+DY (-r^2*c/(12*h)))+DX (-r*b/(12*h)) = 0 := by
  simp only [Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow,
    map_neg, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, deriv12, zr, xr, yr, za, zh,
    xb, xh, yc, yh]
  field_simp
  linear_combination -36*R*r*hd

/-- The three checks on the compressed tables at one point, over an
arbitrary field. All derivatives are logarithmic. -/
structure Tables (NA NB NC ND H : Form) (z p u k : K) : Prop where
  extra : ND.eval z p u k = z * NA.eval z p u k - k * NB.eval z p u k
  directional :
    NA.eval z p u k*(4*k*z*(z^2-k)+8*k*p) +
    NB.eval z p u k*(4*(k*(z^2-k)^2-4+k*p*(8*z-4+4*u))-z*(4*k*z*(z^2-k)+8*k*p)
      -k*p*(24*z-12+8*u)) + NC.eval z p u k*(k*p*(24*z-12+8*u)) = 48*k*H.eval z p u k
  divergence :
    H.eval z p u k * (NA.dz z p u k - z * NB.dz z p u k +
      z * (2 * NC.eval z p u k + NC.dy z p u k - NB.eval z p u k - NB.dy z p u k)) =
    (NA.eval z p u k - z * NB.eval z p u k) * H.dz z p u k +
      z * (NC.eval z p u k - NB.eval z p u k) * H.dy z p u k

variable {DZ DX DY DU E Y P Q : Derivation ℤ K K}
variable {x y w a b t Z ξ k l R z r p u : K}
variable {NA NB NC ND H : Form}

theorem Coordinates.plane (e : Coordinates DZ DX DY DU Z ξ y k l R)
    (tables : Tables NA NB NC ND H z p u k) (hξ : ξ ≠ 0) (hr : r ≠ 0)
    (hz : z ≠ 0) (hk : k ≠ 0) (hh : H.eval z p u k ≠ 0)
    (hZ : Z = z*ξ) (hy : y = r*ξ) (hp : p = r^3) (hu : u = -l^2/r) :
    PlaneField Z ξ y k l DZ DX DY DU
      (-r * NA.eval z p u k / (12 * H.eval z p u k))
      (-r * NB.eval z p u k / (12 * H.eval z p u k))
      (-r^2 * NC.eval z p u k / (12 * H.eval z p u k)) := by
  obtain ⟨zZ,zξ,zy,zk,zl⟩ := e.dz
  obtain ⟨xZ,xξ,xy,xk,xl⟩ := e.dx
  obtain ⟨yZ,yξ,yy,yk,yl⟩ := e.dy
  obtain ⟨uZ,uξ,uy,uk,ul⟩ := e.du
  have invert (D : Derivation ℤ K K) (j i v : K) (hi : i = j*ξ)
      (hd : D i = v*ξ + j*D ξ) : D j = v := by
    rw [hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd
    apply mul_left_cancel₀ hξ
    linear_combination hd
  have zr : DZ r = 0 := invert DZ _ _ _ hy (by rw [zy, zξ]; ring)
  have xr : DX r = -3*R*r := invert DX _ _ _ hy (by rw [xy, xξ]; ring)
  have yr : DY r = 3*R/ξ := invert DY _ _ _ hy (by rw [yy, yξ]; field_simp; ring)
  have ur : DU r = 0 := invert DU _ _ _ hy (by rw [uy, uξ]; ring)
  have zz : DZ z = 3*R/(z*ξ)*z := invert DZ _ _ _ hZ (by rw [zZ,zξ]; field_simp; ring)
  have xz : DX z = -3*R*z := invert DX _ _ _ hZ (by rw [xZ, xξ]; ring)
  have yz : DY z = 0 := invert DY _ _ _ hZ (by rw [yZ, yξ]; ring)
  have uz : DU z = 0 := invert DU _ _ _ hZ (by rw [uZ, uξ]; ring)
  have zd (f : Form) : DZ (f.eval z p u k) = (3*R/(z*ξ))*f.dz z p u k := by
    rw [hp, hu, euler_chain f DZ z r l k (3*R/(z*ξ)) 0 zz (by rw [zr,zero_mul]) zl zk]
    ring
  have xd (f : Form) : DX (f.eval z p u k) =
      -3*R*f.dz z p u k + -3*R*f.dy z p u k := by
    rw [hp, hu]
    exact euler_chain f DX z r l k (-3*R) (-3*R) xz xr xl xk
  have yd (f : Form) : DY (f.eval z p u k) = (3*R/(r*ξ))*f.dy z p u k := by
    have m : DY r = 3*R/(r*ξ)*r := by rw [yr]; field_simp
    rw [hp, hu, euler_chain f DY z r l k 0 (3*R/(r*ξ)) (by rw [yz,zero_mul]) m yl yk]
    ring
  have ud (f : Form) : DU (f.eval z p u k) = 0 := by
    rw [hp, hu, euler_chain f DU z r l k 0 0 (by rw [uz,zero_mul]) (by rw [ur,zero_mul]) ul uk]
    ring
  constructor
  · exact homogeneous_direction z r p u k _ _ _ _ ξ Z y l hξ hr hk hh hZ hy hp hu
      tables.directional
  · exact homogeneous_divergence DZ DX DY z r _ _ _ _ _ _ _ _ _ _ ξ R hh hξ hz hr
      zr xr yr (zd NA) (zd H) (xd NB) (xd H) (yd NC) (yd H) tables.divergence
  · simp only [map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div, smul_eq_mul,
      deriv12, ud, ur, uZ, uξ, uk]
    ring

/-- The four polynomial components, expressed as ratios over one sheet.
The common nonzero scale in the sparse tables cancels here. -/
theorem Frame.packedWith (f : Frame E Y P Q x y w a b t R)
    (A z z0 p0 u0 k τ L m n o s J P' Q' I : K)
    (ha : A = a*b) (hz : z = x^3*A*y+2*R*y^3-2*R^2)
    (hz0 : z0 = z/(-2*R*w*A)) (hp0 : p0 = (y*w/A)^3)
    (hu0 : u0 = -x^6*A/(4*R^2*y*w)) (hk : k = a^4/(b^2*w^2))
    (hy : y ≠ 0) (hzn : z ≠ 0) (hL : L ≠ 0)
    (hH : L = τ * H.eval z0 p0 u0 k)
    (hm : m = τ*(y*w^3/(R*a*b))*NA.eval z0 p0 u0 k)
    (hn : n = τ*(y*w^2/(R^2*a^2*b^2))*NB.eval z0 p0 u0 k)
    (ho : o = τ*(y^2*w^2/(R^2*a^2*b^2))*NC.eval z0 p0 u0 k)
    (hs : s = τ*(y/(R^2*w^2))*ND.eval z0 p0 u0 k)
    (hJ : J = -(t*x^6)/24*o) (hP : P' = -(t*x^6)/24*n) (hQ : Q' = -(t*x^6)/24*s)
    (hI : 3*I = -t*x^3*A*L/2 - t*x^6*m/24 + (3*R*y^2+x^3*A/2)*J +
      (x^3*A*y/2)*P'+(R^2-R*y^3-x^3*A*y/4)*Q')
    (tables : Tables NA NB NC ND H z0 p0 u0 k) :
    frameDefect E Y P Q (sextic x y w a b t) (I/(R^2*L)) (J/L) (P'/L) (Q'/L) =
    x^3*a*b*t ∧
    E (I/(R^2*L)) + 2*(I/(R^2*L)) + Y (J/L) + P (P'/L) + P'/L + Q (Q'/L) + Q'/L = Q'/L := by
  let ξ := xi a b w
  let l := scale x R
  let Z := coord R y w l ξ
  let r := y*w/A
  have hR := f.root_ne
  have hw := f.w_ne
  have hA : A ≠ 0 := by rw [ha]; exact mul_ne_zero f.a_ne f.b_ne
  have hξ : ξ ≠ 0 := div_ne_zero (mul_ne_zero f.a_ne f.b_ne) hw
  have hr : r ≠ 0 := div_ne_zero (mul_ne_zero hy hw) hA
  have hk₀ : k ≠ 0 := by
    rw [hk]
    exact div_ne_zero (pow_ne_zero 4 f.a_ne) (mul_ne_zero (pow_ne_zero 2 f.b_ne) (pow_ne_zero 2 hw))
  have h0 : z0 ≠ 0 := by rw [hz0]; exact div_ne_zero hzn (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR) hw) hA)
  have hh : H.eval z0 p0 u0 k ≠ 0 := by
    intro he
    exact hL (by rw [hH, he, mul_zero])
  have abc : ξ*w = A := by
    dsimp [ξ, xi]
    rw [div_mul_cancel₀ _ hw, ha]
  have y0 : y = r*ξ := by
    dsimp [r, ξ, xi]
    rw [← ha]
    field_simp
  have hZ : Z = z0*ξ := by
    dsimp [Z, coord, l, scale, ξ, xi]
    rw [hz0, hz, ← ha]
    field_simp
    ring
  have hu : u0 = -l^2/r := by
    dsimp [l, scale, r]
    rw [hu0]
    field_simp
    ring
  have e := f.coordinates (ξ:=ξ) (l:=l) (Z:=Z) rfl rfl hk rfl
  have plane := e.plane tables hξ hr h0 hk₀ hh hZ y0 hp0 hu
  apply f.strict (ξ:=ξ) (l:=l) (Z:=Z) rfl rfl hk rfl _ _ _ _ _ _ _ plane
  have hfactor : 2*l*R = x^3 := by dsimp [l, scale]; field_simp
  have hΓ : R*(w^2*Z+l*ξ*w*y/2) = R^2-R*y^3-x^3*A*y/4 := by
    dsimp [Z, coord]
    rw [show l*ξ*w = l*A by rw [mul_assoc, abc], ← hfactor]
    field_simp
    ring
  have c1 : R*(3*y^2+l*ξ*w) = 3*R*y^2+x^3*A/2 := by
    rw [show l*ξ*w = l*A by rw [mul_assoc, abc], ← hfactor]
    ring
  have c2 : R*(l*ξ*w*y) = x^3*A*y/2 := by
    rw [show l*ξ*w = l*A by rw [mul_assoc, abc], ← hfactor]
    ring
  have c3 : R*L*(-t*ξ*w*l) = -t*x^3*A*L/2 := by
    rw [show -t*ξ*w = -t*A by rw [mul_assoc, abc], ← hfactor]
    ring
  have c4 : R*L*(w^2*(2*t*l^2)*(-r*NA.eval z0 p0 u0 k/(12*H.eval z0 p0 u0 k))) =
      -(t*x^6*m/24) := by
    rw [hm, hH, mul_assoc R a b, ← ha]
    dsimp [r, l, scale]
    field_simp
    ring
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero hR hL)
    have left : R*L*(3*R*(I/(R^2*L))) = 3*I := by field_simp
    rw [left, hI, sub_eq_add_neg, ← c4, ← c3, ← c1, ← c2, ← hΓ]
    field_simp
  · apply (div_eq_iff hL).mpr
    rw [hJ, ho, hH, show R^2*a^2*b^2 = R^2*A^2 by rw [ha]; ring]
    dsimp [r, l, scale]
    field_simp
    ring
  · rw [← mul_div_assoc]
    apply (div_eq_iff hL).mpr
    rw [hP, hn, hH, show R^2*a^2*b^2 = R^2*A^2 by rw [ha]; ring]
    dsimp [r, l, scale, ξ, xi]
    rw [← ha]
    field_simp
    ring
  · rw [← mul_div_assoc]
    apply (div_eq_iff hL).mpr
    rw [hQ, hs, hH, tables.extra, hZ]
    dsimp [r, l, scale, ξ, xi]
    rw [← ha]
    field_simp
    ring

end ReflectionLift
