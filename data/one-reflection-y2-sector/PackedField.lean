import Proposal.PlaneBridge
import Proposal.PlaneIdentities

/-! Specialize the chart calculation to the five sparse polynomials. -/

noncomputable section
namespace ReflectionLift
open Plane408

variable {K : Type*} [Field K] [CharZero K]
variable {E Y P Q : Derivation ℤ K K} {x y w a b t R : K}

theorem Frame.packed (f : Frame E Y P Q x y w a b t R)
    (A z z0 p0 u0 k τ L m n o s J P' Q' I : K)
    (ha : A = a*b) (hz : z = x^3*A*y+2*R*y^3-2*R^2)
    (hz0 : z0 = z/(-2*R*w*A)) (hp0 : p0 = (y*w/A)^3)
    (hu0 : u0 = -x^6*A/(4*R^2*y*w)) (hk : k = a^4/(b^2*w^2))
    (hy : y ≠ 0) (hL : L ≠ 0)
    (hH : L = τ * H.eval z0 p0 u0 k)
    (hm : m = τ*(y*w^3/(R*a*b))*NA.eval z0 p0 u0 k)
    (hn : n = τ*(y*w^2/(R^2*a^2*b^2))*NB.eval z0 p0 u0 k)
    (ho : o = τ*(y^2*w^2/(R^2*a^2*b^2))*NC.eval z0 p0 u0 k)
    (hs : s = τ*(y/(R^2*w^2))*ND.eval z0 p0 u0 k)
    (hJ : J = -(t*x^6)/24*o) (hP : P' = -(t*x^6)/24*n) (hQ : Q' = -(t*x^6)/24*s)
    (hI : 3*I = -t*x^3*A*L/2 - t*x^6*m/24 + (3*R*y^2+x^3*A/2)*J +
      (x^3*A*y/2)*P'+(R^2-R*y^3-x^3*A*y/4)*Q') :
    frameDefect E Y P Q (sextic x y w a b t) (I/(R^2*L)) (J/L) (P'/L) (Q'/L) =
    x^3*a*b*t ∧
    E (I/(R^2*L)) + 2*(I/(R^2*L)) + Y (J/L) + P (P'/L) + P'/L + Q (Q'/L) + Q'/L = Q'/L := by
  have hzn : z ≠ 0 := by
    intro hz'
    obtain ⟨yx, yy, _, ya, yb, _, yr⟩ := f.direct
    obtain ⟨px, py, _, pa, pb, _, pr⟩ := f.first
    rw [hz, ha] at hz'
    have eqY := congrArg Y hz'
    have eqP := congrArg P hz'
    have d2 (D : Derivation ℤ K K) : D (2 : K) = 0 := D.map_natCast 2
    simp only [map_zero, map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, d2, yx, yy, ya, yb, yr, px, py, pa,
      pb, pr] at eqY eqP
    apply mul_ne_zero (mul_ne_zero (show (6 : K) ≠ 0 by norm_num) f.root_ne) (pow_ne_zero 3 hy)
    linear_combination y*eqY - eqP
  exact f.packedWith A z z0 p0 u0 k τ L m n o s J P' Q' I
    ha hz hz0 hp0 hu0 hk hy hzn hL hH hm hn ho hs hJ hP hQ hI
    ⟨Plane408.extra z0 p0 u0 k, Plane408.directional z0 p0 u0 k,
      Plane408.divergence z0 p0 u0 k⟩

end ReflectionLift
