import Proposal.WeightedTransport
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace CycleJet
variable {K : Type*} [Field K] [CharZero K]

/-- The two quadratic projections, with the second projection retained by
its graph equation. Coordinates j, t, Z can all be recovered by division. -/
structure Pencil (K : Type*) [Field K] where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  h : K
  r : K
  beta : K
  ell : K
  j : K
  t : K
  Z : K
  root : c = -a*r^3-f*r
  sq : D₀ a f r = beta^2
  lin : D₁ a d f h r = 2*beta*ell
  graph : 2*(a+d*t+b*t^3)*j+(3*a*r+(2*d*r+h)*t+e*t^2) =
          beta+ell*t+Z*t^2
  ht : t ≠ 0
  hj : j ≠ 0

namespace Pencil
variable (p : Pencil K)
def x := p.r+p.j
def y := p.t*p.j
def U := cubic p.a p.b p.c p.d p.e p.f p.h p.x p.y
def A := p.a+p.d*p.t+p.b*p.t^3
def B₁ := 3*p.a*p.r+(2*p.d*p.r+p.h)*p.t+p.e*p.t^2
def C₁ := 3*p.a*p.r^2+p.f+(p.d*p.r^2+p.h*p.r)*p.t
def s₂ := D₂ p.a p.d p.e p.h p.r
def s₃ := D₃ p.a p.b p.d p.e p.f p.h p.r
def s₄ := D₄ p.b p.d p.e p.h p.r
def E := p.Z^2-p.s₄
def G := 2*p.ell*p.Z-p.s₃
def H := 2*p.beta*p.Z+p.ell^2-p.s₂
def T := 2*p.E*p.t+p.G
def X := (-8*p.beta*p.Z+4*p.s₂/3)/16
def Y := (-8*p.beta)*p.T/64
def W := p.Y^2-p.X^3-I4 p.a p.b p.c p.d p.e p.f p.h*p.X -
  I6 p.a p.b p.c p.d p.e p.f p.h

omit [CharZero K] in
theorem relation :
    p.j*p.t^2*(p.E*p.t^2+p.G*p.t+p.H) = 4*p.A*p.U := by
  have hu : p.U = p.j*(p.A*p.j^2+p.B₁*p.j+p.C₁) :=
    first_pencil _ _ _ _ _ _ _ _ _ _ p.root
  have h := complete_square p.A p.B₁ p.C₁ p.j
  have h1 : p.B₁^2-4*p.A*p.C₁ = p.beta^2+2*p.beta*p.ell*p.t+p.s₂*p.t^2+
      p.s₃*p.t^3+p.s₄*p.t^4 := by
    rw [← p.sq, ← p.lin]
    exact cubic_discriminant _ _ _ _ _ _ _ _
  have hg : 2*p.A*p.j+p.B₁ = p.beta+p.ell*p.t+p.Z*p.t^2 := p.graph
  rw [hg, h1, second_pencil] at h
  rw [hu, mul_assoc p.j, show p.t^2*(p.E*p.t^2+p.G*p.t+p.H) = _ from h]
  ring

theorem ratio :
    p.W = ((-8*p.beta)/16 * ((-8*p.beta)/64) * (2*p.E) * (2*p.A) /
      (p.t^2*p.j)) * p.U := by
  apply transport_density p.j p.t p.A p.E p.beta p.U p.W p.hj p.ht
  have h : p.W = (-8*p.beta)^2/4096 * (p.T^2-(p.G^2-4*p.E*p.H)) := by
    unfold W
    rw [← invariant_4 _ _ _ _ _ _ _ _ p.root, ← invariant_6 _ _ _ _ _ _ _ _ p.root,
      p.sq, p.lin]
    exact weierstrass p.beta p.ell p.s₂ p.s₃ p.s₄ p.Z p.T
  have hc : p.T^2-(p.G^2-4*p.E*p.H) = 4*p.E*(p.E*p.t^2+p.G*p.t+p.H) :=
    complete_square p.E p.G p.H p.t
  rw [h, hc]
  linear_combination ((-8*p.beta)^2/4096 * (4*p.E)) * p.relation
/-- A derivation in a fiber direction kills the coefficients of the pencils. -/
structure Vertical (D : Derivation ℤ K K) : Prop where
  a : D p.a = 0
  b : D p.b = 0
  d : D p.d = 0
  e : D p.e = 0
  f : D p.f = 0
  h : D p.h = 0
  r : D p.r = 0
  beta : D p.beta = 0
  ell : D p.ell = 0

def jac (D R : Derivation ℤ K K) (x y : K) := D x * R y - R x * D y

omit [CharZero K] in
theorem dnum (D : Derivation ℤ K K) (n : ℕ) [n.AtLeastTwo] :
    D (ofNat(n) : K) = 0 := D.map_natCast n

variable {D R : Derivation ℤ K K}
omit [CharZero K] in
theorem jac1 (hd : p.Vertical D) (hr : p.Vertical R) :
    jac D R p.x p.y = p.j * jac D R p.j p.t := by
  simp only [jac, x, y, map_add, hd.r, hr.r, Derivation.leibniz, smul_eq_mul]
  ring

omit [CharZero K] in
theorem graph_diff (hd : p.Vertical D) :
    2*p.A*D p.j + (2*(p.d+3*p.b*p.t^2)*p.j+(2*p.d*p.r+p.h)+2*p.e*p.t) * D p.t =
      p.t^2*D p.Z + (p.ell+2*p.Z*p.t)*D p.t := by
  have hg := congrArg D p.graph
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, dnum,
    hd.a, hd.b, hd.d, hd.e, hd.r, hd.h, hd.beta, hd.ell, smul_eq_mul, nsmul_eq_mul] at hg
  unfold A
  linear_combination hg

omit [CharZero K] in
theorem jac2 (hd : p.Vertical D) (hr : p.Vertical R) :
    2*p.A*jac D R p.j p.t = p.t^2*jac D R p.Z p.t := by
  unfold jac
  linear_combination (R p.t) * p.graph_diff hd - (D p.t) * p.graph_diff hr

omit [CharZero K] in
set_option maxHeartbeats 1000000 in
theorem jac3 (hd : p.Vertical D) (hr : p.Vertical R) :
    jac D R p.X p.Y = (-8*p.beta)/16 * ((-8*p.beta)/64) * (2*p.E) * jac D R p.Z p.t := by
  simp only [jac, X, Y, T, E, G, s₂, s₃, s₄, D₂, D₃, D₄, div_eq_mul_inv,
    map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv,
    dnum, hd.a, hd.b, hd.d, hd.e, hd.f, hd.r, hd.h, hd.beta, hd.ell,
    hr.a, hr.b, hr.d, hr.e, hr.f, hr.r, hr.h, hr.beta, hr.ell, smul_eq_mul, nsmul_eq_mul,
    zero_add, add_zero, sub_zero, neg_zero, mul_zero]
  ring

/-- The equation multiplier equals the fiber Jacobian, including its sign. -/
theorem density (hd : p.Vertical D) (hr : p.Vertical R) :
    p.W * jac D R p.x p.y = p.U * jac D R p.X p.Y := by
  rw [p.ratio, p.jac1 hd hr, p.jac3 hd hr]
  have ht := p.ht
  have hj := p.hj
  calc
    _ = ((-8*p.beta)/16 * ((-8*p.beta)/64) * (2*p.E) * p.U / p.t^2) *
        (2*p.A*jac D R p.j p.t) := by field_simp
    _ = _ := by rw [p.jac2 hd hr]; field_simp

end Pencil
end CycleJet
