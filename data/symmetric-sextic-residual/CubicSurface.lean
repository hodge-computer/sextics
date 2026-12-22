import Proposal.PencilTrace
import Proposal.CubicDiv

/-! The cubic in the base and its normalized tangent frame. -/
noncomputable section
namespace SymmetricSexticResidual.Cubic
open ThreeConics Slope

/-- Cubic surface in the affine chart with a binary cubic and a univariate
cubic. The coefficient of the constant term is immaterial for the field. -/
structure Surface (K : Type*) where
  S : K
  Q : K
  T : K
  A : K
  B : K
  C : K
  D : K
  E : K
  J : K
  P : K
  N : K

variable {K : Type*} [Field K]

/-- Cubic e/729 for a member of the pencil U = 1+r, V = 1+kr. -/
def surface (p : Data K) (Q r : K) : Surface K :=
  let u := 1+r
  let v := p.V r
  let a := fun x y => ((143-4*x)*x*y-625*y)/729
  let b := fun x y => ((36*x-828)*x*y+2250*y)/729
  let c := fun x y => ((1404-108*x)*x*y-2025*y)/729
  ⟨p.S,Q,p.T,a u v,b u v,c u v,(108*u-594)*u*v/729,
    a v u,1215*u*v/(7*729),b v u,c v u⟩

namespace Surface

variable (z : Surface K)

def f := 3*z.A*z.S^2+2*z.B*z.S*z.Q+z.C*z.Q^2
def g := z.B*z.S^2+2*z.C*z.S*z.Q+3*z.D*z.Q^2+2*z.J*(z.Q+1)
def h := 3*z.E*z.T^2+2*z.P*z.T+z.N
def gradient : Fin 3 → K := ![z.f,z.g,z.h]
def s := z.g/z.f
def t := z.h/z.f

def xx := 3*z.A*z.S+z.B*z.Q
def xy := 2*z.B*z.S+2*z.C*z.Q
def yy := z.C*z.S+3*z.D*z.Q+z.J
def zz := 3*z.E*z.T+z.P

/-- Restrict the quadratic and cubic terms to dS = -s dQ - t dT. -/
def pair : Pair K :=
  ⟨z.xx*z.s^2-z.xy*z.s+z.yy, 2*z.xx*z.s*z.t-z.xy*z.t, z.xx*z.t^2+z.zz,
    z.D-z.C*z.s+z.B*z.s^2-z.A*z.s^3,
    -z.C*z.t+2*z.B*z.s*z.t-3*z.A*z.s^2*z.t,
    z.B*z.t^2-3*z.A*z.s*z.t^2,z.E-z.A*z.t^3⟩

/-- Normal derivatives of the restricted forms, divided by the pivot. -/
def frame : Source K :=
  ⟨(z.xy-2*z.xx*z.s)/z.f, (-2*z.xx*z.t)/z.f,
    (z.C-2*z.B*z.s+3*z.A*z.s^2)/z.f,
    (-2*z.B*z.t+6*z.A*z.s*z.t)/z.f,
    (3*z.A*z.t^2)/z.f⟩

end Surface

/-- The factored quadric (aS+bQ)(cT+d). -/
structure Quad (K : Type*) where
  a : K
  b : K
  c : K
  d : K

def quad (p : Data K) (r : K) : Quad K :=
  ⟨1+r-25*r/27,-2*(1+r)+45*r/27,p.V r-25*p.k*r/27,-2*p.V r+45*p.k*r/27⟩

namespace Surface
variable (z : Surface K) (m : Quad K)

def left := m.a*z.S+m.b*z.Q
def right := m.c*z.T+m.d
def value := z.left m*z.right m
def w := z.value m/z.f

/-- Variation of the restricted pair. The motion of the tangent plane
subtracts the value of the quadric times the normal derivatives. -/
def src : Source K :=
  ⟨(m.b-z.s*m.a)*z.right m-z.w m*(z.xy-2*z.xx*z.s),
   m.c*z.left m-z.t*m.a*z.right m-z.w m*(-2*z.xx*z.t),
   -z.w m*(z.C-2*z.B*z.s+3*z.A*z.s^2),
   (m.b-z.s*m.a)*m.c-z.w m*(-2*z.B*z.t+6*z.A*z.s*z.t),
   -z.t*m.a*m.c-z.w m*(3*z.A*z.t^2)⟩

def vector := field z.s z.t (z.w m) z.pair (z.src m)

def b0 := (m.a*z.right m-2*z.w m*z.xx)/z.f
def b1 := (-2*z.w m*(z.B-3*z.s*z.A))/z.f
def b2 := (m.a*m.c+6*z.w m*z.t*z.A)/z.f

theorem vector_normal (hf : z.f ≠ 0) :
    ∑ i, z.gradient i * z.vector m i = z.value m := by
  have hn := field_normal z.s z.t (z.w m) z.pair (z.src m)
  rw [Fin.sum_univ_three]
  change z.f*z.vector m 0+z.g*z.vector m 1+z.h*z.vector m 2 = _
  change z.vector m 0 + z.s*z.vector m 1 + z.t*z.vector m 2 = z.w m at hn
  rw [s,t,w] at hn
  field_simp at hn
  linear_combination hn

/-- Derivative at fixed pencil parameters. -/
structure Fixed (δ : Derivation ℤ K K) (x y t : K) : Prop where
  S : δ z.S = x
  Q : δ z.Q = y
  T : δ z.T = t
  A : δ z.A = 0
  B : δ z.B = 0
  C : δ z.C = 0
  D : δ z.D = 0
  E : δ z.E = 0
  J : δ z.J = 0
  P : δ z.P = 0
  N : δ z.N = 0
  a : δ m.a = 0
  b : δ m.b = 0
  c : δ m.c = 0
  d : δ m.d = 0

namespace Fixed
variable {z : Surface K} {m : Quad K} {δ : Derivation ℤ K K} {x y v : K} (H : z.Fixed m δ x y v)
include H

omit H in
private lemma numeral (d : Derivation ℤ K K) (n : ℕ) [n.AtLeastTwo] :
    d (ofNat(n) : K) = 0 := d.map_natCast n

lemma f : δ z.f = 2*z.xx*x+z.xy*y := by
  simp [Surface.f,xx,xy,H.A,H.B,H.C,H.S,H.Q,δ.leibniz,smul_eq_mul,pow_succ,numeral δ]
  ring

lemma g : δ z.g = z.xy*x+2*z.yy*y := by
  simp [Surface.g,xy,yy,H.B,H.C,H.D,H.J,H.S,H.Q,δ.leibniz,smul_eq_mul,pow_succ,numeral δ]
  ring

lemma h : δ z.h = 2*z.zz*v := by
  simp [Surface.h,zz,H.E,H.P,H.N,H.T,δ.leibniz,smul_eq_mul,pow_succ,numeral δ]
  ring

lemma xx' : δ z.xx = 3*z.A*x+z.B*y := by
  simp [xx,H.A,H.B,H.S,H.Q,δ.leibniz,smul_eq_mul,numeral δ]

lemma xy' : δ z.xy = 2*z.B*x+2*z.C*y := by
  simp [xy,H.B,H.C,H.S,H.Q,δ.leibniz,smul_eq_mul,numeral δ]

lemma yy' : δ z.yy = z.C*x+3*z.D*y := by
  simp [yy,H.C,H.D,H.J,H.S,H.Q,δ.leibniz,smul_eq_mul,numeral δ]

lemma zz' : δ z.zz = 3*z.E*v := by
  simp [zz,H.E,H.P,H.T,δ.leibniz,smul_eq_mul,numeral δ]

lemma left' : δ (z.left m) = m.a*x+m.b*y := by
  simp [left,H.a,H.b,H.S,H.Q,δ.leibniz,smul_eq_mul]

lemma right' : δ (z.right m) = m.c*v := by
  simp [right,H.c,H.d,H.T,δ.leibniz,smul_eq_mul]

end Fixed

variable (δ : Derivation ℤ K K)

private lemma ratio (a b : K) (hb : b ≠ 0) :
    δ (a/b) = (δ a - a/b*δ b)/b := by
  rw [δ.leibniz_div,smul_eq_mul]
  field_simp
  ring

private lemma X_motion (hf : z.f ≠ 0) (H : z.Fixed m δ (-z.s) 1 0) :
    δ z.s = 2*z.pair.a/z.f ∧ δ z.t = z.pair.b/z.f ∧
    δ (z.w m) = (z.src m).u/z.f := by
  rw [show δ z.s = (δ z.g - z.s*δ z.f)/z.f from ratio δ z.g z.f hf,
      show δ z.t = (δ z.h - z.t*δ z.f)/z.f from ratio δ z.h z.f hf,
      show δ (z.w m) = (δ (z.value m) - z.w m*δ z.f)/z.f from ratio δ _ _ hf]
  have hM : δ (z.value m) = z.right m*(m.b-z.s*m.a) := by
    simp only [value,δ.leibniz, H.left', H.right',smul_eq_mul]
    ring
  rw [hM,H.f,H.g,H.h]
  simp only [pair,src]
  constructor
  · ring
  constructor <;> ring

private lemma Y_motion (hf : z.f ≠ 0) (H : z.Fixed m δ (-z.t) 0 1) :
    δ z.s = z.pair.b/z.f ∧ δ z.t = 2*z.pair.c/z.f ∧
    δ (z.w m) = (z.src m).v/z.f := by
  rw [show δ z.s = (δ z.g - z.s*δ z.f)/z.f from ratio δ z.g z.f hf,
      show δ z.t = (δ z.h - z.t*δ z.f)/z.f from ratio δ z.h z.f hf,
      show δ (z.w m) = (δ (z.value m) - z.w m*δ z.f)/z.f from ratio δ _ _ hf]
  have hM : δ (z.value m) = m.c*z.left m-z.t*m.a*z.right m := by
    simp only [value,δ.leibniz, H.left', H.right',smul_eq_mul]
    ring
  rw [hM,H.f,H.g,H.h]
  simp only [pair,src]
  constructor
  · ring
  constructor <;> ring

private lemma X_pairs (hf : z.f ≠ 0) (H : z.Fixed m δ (-z.s) 1 0) :
    pairDeriv δ z.pair = pairX z.pair z.frame ∧
    sourceDeriv δ (z.src m) =
      moveX z.pair (z.src m) z.frame (z.b0 m) (z.b1 m) (z.b2 m) := by
  obtain ⟨hs,ht,hw⟩ := z.X_motion m δ hf H
  constructor
  · ext <;> simp only [pairDeriv,pairX,normal,pair,frame, map_add, map_neg, map_sub,
      H.xx', H.xy', H.yy', H.zz', H.A, H.B, H.C, H.D, H.E, hs, ht, δ.leibniz,
      pow_succ,smul_eq_mul, Fixed.numeral δ, pow_zero, one_mul] <;> ring
  · ext <;> simp only [sourceDeriv,src,moveX,move,pair,frame,b0,b1,b2,map_add, map_neg,
      map_sub,H.xx', H.xy', H.A, H.B, H.C,H.a,H.b,H.c,H.left',H.right',hs,ht,hw,δ.leibniz,
      pow_succ,smul_eq_mul, Fixed.numeral δ, pow_zero, one_mul] <;> ring

private lemma Y_pairs (hf : z.f ≠ 0) (H : z.Fixed m δ (-z.t) 0 1) :
    pairDeriv δ z.pair = pairY z.pair z.frame ∧
    sourceDeriv δ (z.src m) =
      moveY z.pair (z.src m) z.frame (z.b0 m) (z.b1 m) (z.b2 m) := by
  obtain ⟨hs,ht,hw⟩ := z.Y_motion m δ hf H
  constructor
  · ext <;> simp only [pairDeriv,pairY,normal,pair,frame, map_add, map_neg, map_sub,
      H.xx', H.xy', H.yy', H.zz', H.A, H.B, H.C, H.D, H.E, hs, ht, δ.leibniz,
      pow_succ,smul_eq_mul, Fixed.numeral δ, pow_zero, one_mul] <;> ring
  · ext <;> simp only [sourceDeriv,src,moveY,move,pair,frame,b0,b1,b2,map_add, map_neg,
      map_sub,H.xx', H.xy', H.A, H.B, H.C,H.a,H.b,H.c,H.left',H.right',hs,ht,hw,δ.leibniz,
      pow_succ,smul_eq_mul, Fixed.numeral δ, pow_zero, one_mul] <;> ring

variable [CharZero K]

theorem moving (D : Fin 3 → Derivation ℤ K K) (θ L L' M' : K)
    (hf : z.f ≠ 0) (hp : z.pair.res ≠ 0) (hl : L ≠ 0)
    (hx : z.Fixed m (along (D 1) (D 0) z.s) (-z.s) 1 0)
    (hy : z.Fixed m (along (D 2) (D 0) z.t) (-z.t) 0 1)
    (hθ : ∀ i, D i θ = -z.gradient i / L)
    (h1 : D 0 z.f = 2*z.xx+(D 0 L - L'*D 0 θ)*D 0 θ)
    (h2 : D 0 z.g = z.xy+(D 1 L - L'*D 1 θ)*D 0 θ)
    (h3 : D 0 z.h = (D 2 L - L'*D 2 θ)*D 0 θ)
    (h4 : D 0 (z.value m) = m.a*z.right m+M'*D 0 θ) :
    ∑ i, D i (z.vector m i / L) = -(M' - z.value m * L' / L) / L^2 := by
  obtain ⟨px,mx⟩ := z.X_pairs m _ hf hx
  obtain ⟨py,my⟩ := z.Y_pairs m _ hf hy
  refine moving_divergence D z.pair (z.src m) z.frame z.s z.t (z.w m)
    (z.b0 m) (z.b1 m) (z.b2 m) L L' (z.value m) M' hp hl px py mx my ?_ ?_ ?_
  · rw [s,ratio _ _ _ hf,h1,h2,hθ,hθ]
    simp [gradient,frame,s,along_apply]
    field_simp
    ring
  · rw [t,ratio _ _ _ hf,h1,h3,hθ,hθ]
    simp [gradient,frame,t,along_apply]
    field_simp
    ring
  · rw [w,ratio _ _ _ hf,h1,h4,hθ]
    simp [b0,w,gradient]
    field_simp
    ring

end Surface

variable [CharZero K]

/-- Coefficients in the pencil parameter after completing the two squares.
At the marked point this polynomial agrees with -h. -/
private def coefs (S Q T k : K) : Fin 4 → K :=
  let H := ConicChart.H0_of S Q T / 3
  let a := -4/729*((S-3*Q)^3+k*(T-3)^3)
  let b := S*(5*(5*S-9*Q)/27)^2
  let c := T*(5*(5*T-9)/27)^2
  ![H,(1+k)*H+a+b+k*c,k*H+(1+k)*a+k*(b+c),k*a]

private def equation (S Q T k r : K) : K :=
  let c := coefs S Q T k
  c 0+c 1*r+c 2*r^2+c 3*r^3

private def jac (S Q T k r : K) : K :=
  let c := coefs S Q T k
  c 1+2*c 2*r+3*c 3*r^2

private def jac₂ (S Q T k r : K) : K :=
  let c := coefs S Q T k
  2*c 2+6*c 3*r

variable (p : Data K) (Q r : K)

private theorem marked
    (hR : p.R₀ = 5*(5*p.S-9*Q)/27) (hN : p.N = 5*(5*p.T-9)/27)
    (hP : 3*p.P+ConicChart.H0_of p.S Q p.T = 0)
    (hab : p.S*p.α^2 + p.k*p.T*p.β^2 - 4/729*((p.S-3*Q)^3 + p.k*(p.T-3)^3) = 0) :
    equation p.S Q p.T p.k r = -p.h r ∧ jac p.S Q p.T p.k r = p.g' r ∧
    jac₂ p.S Q p.T p.k r = p.g'' r := by
  have hc : coefs p.S Q p.T p.k = ![-p.P,-p.h₁,-p.h₂,-p.h₃] := by
    simp only [coefs,← hR,← hN]
    funext i
    fin_cases i <;> simp [Data.h₁,Data.h₂,Data.h₃,Data.γ,Data.α,Data.β,Data.P]
    all_goals simp only [Data.P,Data.α,Data.β] at hP hab
    · linear_combination hP/3
    · linear_combination (1+p.k)*hP/3+hab
    · linear_combination p.k*hP/3+(1+p.k)*hab
    · linear_combination p.k*hab
  simp [equation,jac,jac₂,hc,p.expand,Data.g',Data.g'']
  exact ⟨by ring, by ring, by ring⟩

omit [CharZero K] in
private lemma deriv_num (δ : Derivation ℤ K K) (n : ℕ) [n.AtLeastTwo] :
    δ (ofNat(n) : K) = 0 := δ.map_natCast n

private theorem root (δ : Derivation ℤ K K) (hk : δ p.k = 0)
    (he : equation p.S Q p.T p.k r = 0) :
    (surface p Q r).f*δ p.S + (surface p Q r).g*δ Q +
      (surface p Q r).h*δ p.T + jac p.S Q p.T p.k r*δ r = 0 := by
  have h := congrArg δ he
  simp [equation, coefs, ConicChart.H0_of, δ.leibniz, δ.leibniz_div,
    smul_eq_mul, pow_succ, deriv_num, hk] at h
  unfold jac
  simp [Surface.f, Surface.g, Surface.h, surface, coefs, ConicChart.H0_of, Data.V]
  linear_combination h
variable (D : Fin 3 → Derivation ℤ K K)

/-- The first derivatives of g' at fixed parameter are also the parameter
derivatives of the gradient. Only the normal motion needs them. -/
private theorem normal_motion
    (hS : ∀ i, D i p.S = if i = 0 then 1 else 0)
    (hQ : ∀ i, D i Q = if i = 1 then 1 else 0)
    (hT : ∀ i, D i p.T = if i = 2 then 1 else 0)
    (hk : ∀ i, D i p.k = 0)
    (hj : jac p.S Q p.T p.k r = p.g' r)
    (hjj : jac₂ p.S Q p.T p.k r = p.g'' r) :
    let z := surface p Q r
    D 0 z.f = 2*z.xx+(D 0 (p.g' r) - p.g'' r*D 0 r)*D 0 r ∧
    D 0 z.g = z.xy+(D 1 (p.g' r) - p.g'' r*D 1 r)*D 0 r ∧
    D 0 z.h = (D 2 (p.g' r) - p.g'' r*D 2 r)*D 0 r := by
  rw [← hj,← hjj]
  simp [jac,jac₂,coefs,ConicChart.H0_of,Surface.f,Surface.g,Surface.h,
    Surface.xx,Surface.xy,surface,Data.V,Derivation.leibniz,Derivation.leibniz_div,
    smul_eq_mul,pow_succ,deriv_num,hk,hS,hQ,hT]
  exact ⟨by ring, by ring, by ring⟩

private theorem value_eq
    (hR : p.R₀ = 5*(5*p.S-9*Q)/27) (hN : p.N = 5*(5*p.T-9)/27) :
    (surface p Q r).value (quad p r) = p.m (p.S-2*Q) (p.T-2) r := by
  simp only [Surface.value, Surface.left, Surface.right, quad, surface, Data.m, hR, hN, Data.V]
  ring

private theorem value_motion
    (hS : D 0 p.S = 1) (hQ : D 0 Q = 0) (hT : D 0 p.T = 0) (hk : D 0 p.k = 0)
    (hR : p.R₀ = 5*(5*p.S-9*Q)/27) (hN : p.N = 5*(5*p.T-9)/27) :
    let z := surface p Q r
    let m := quad p r
    D 0 (z.value m) = m.a*z.right m+p.m' (p.S-2*Q) (p.T-2) r * D 0 r := by
  simp [Surface.value, Surface.left, Surface.right, quad, surface, Data.m', hR, hN, Data.V,
    Derivation.leibniz, Derivation.leibniz_div, smul_eq_mul, pow_succ, deriv_num, hk, hS, hQ, hT]
  ring

omit [CharZero K] in
private theorem stationary (δ : Derivation ℤ K K) (x y v : K)
    (hs : δ p.S = x) (hq : δ Q = y) (ht : δ p.T = v) (hk : δ p.k = 0) (hr : δ r = 0) :
    (surface p Q r).Fixed (quad p r) δ x y v := by
  constructor
  · exact hs
  · exact hq
  · exact ht
  all_goals simp [surface,quad,Data.V,Derivation.leibniz,Derivation.leibniz_div,
    smul_eq_mul,deriv_num,hk,hr]

/-- The field on a singular member of the conic pencil, including the
motion of the parameter in its divergence. -/
theorem lift
    (hS : ∀ i, D i p.S = if i = 0 then 1 else 0)
    (hQ : ∀ i, D i Q = if i = 1 then 1 else 0)
    (hT : ∀ i, D i p.T = if i = 2 then 1 else 0)
    (hk : ∀ i, D i p.k = 0)
    (hR : p.R₀ = 5*(5*p.S-9*Q)/27) (hN : p.N = 5*(5*p.T-9)/27)
    (hP : 3*p.P+ConicChart.H0_of p.S Q p.T = 0)
    (hab : p.S*p.α^2 + p.k*p.T*p.β^2 - 4/729*((p.S-3*Q)^3 + p.k*(p.T-3)^3) = 0)
    (hr : p.h r = 0) (hl : p.g' r ≠ 0)
    (hf : (surface p Q r).f ≠ 0) (hp : (surface p Q r).pair.res ≠ 0) :
    p.Lift D (p.S-2*Q) (p.T-2) r ((surface p Q r).vector (quad p r)) := by
  let z := surface p Q r
  let m := quad p r
  obtain ⟨he,hj,hjj⟩ := marked p Q r hR hN hP hab
  rw [hr,neg_zero] at he
  have hθ (i : Fin 3) : D i r = -z.gradient i / p.g' r := by
    have h := root p Q r (D i) (hk i) he
    rw [hj,hS,hQ,hT] at h
    apply (eq_div_iff hl).mpr
    change D i r * p.g' r = -(surface p Q r).gradient i
    fin_cases i <;> simp [Surface.gradient] at h ⊢ <;> linear_combination h
  have mv := value_eq p Q r hR hN
  constructor
  · simp only [hθ]
    rw [← mv, ← Surface.vector_normal _ m hf]
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change z.vector m i * (-z.gradient i / p.g' r) = -(z.gradient i * z.vector m i) / p.g' r
    ring
  · have hx : z.Fixed m (along (D 1) (D 0) z.s) (-z.s) 1 0 := by
      apply stationary p Q r
      · simp [along_apply,hS]
      · simp [along_apply,hQ]
      · simp [along_apply,hT]
      · simp [along_apply,hk]
      · simp [along_apply,hθ,Surface.gradient,Surface.s]
        rw [← mul_div_assoc, mul_neg, div_mul_cancel₀ _ (show z.f ≠ 0 from hf), sub_self]
    have hy : z.Fixed m (along (D 2) (D 0) z.t) (-z.t) 0 1 := by
      apply stationary p Q r
      · simp [along_apply,hS]
      · simp [along_apply,hQ]
      · simp [along_apply,hT]
      · simp [along_apply,hk]
      · simp [along_apply,hθ,Surface.gradient,Surface.t]
        rw [← mul_div_assoc, mul_neg, div_mul_cancel₀ _ (show z.f ≠ 0 from hf), sub_self]
    obtain ⟨ha,hb,hc⟩ := normal_motion p Q r D hS hQ hT hk hj hjj
    have hm := value_motion p Q r D (by simp [hS]) (by simp [hQ]) (by simp [hT]) (hk 0) hR hN
    rw [← mv]
    exact z.moving m D r _ _ _ hf hp hl hx hy hθ ha hb hc hm

end SymmetricSexticResidual.Cubic
