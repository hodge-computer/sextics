import Proposal.QuarticTransport

noncomputable section
namespace CycleJet
variable {K : Type*} [Field K] [CharZero K]

def sextic (x y s t v : K) :=
  x^6+y^6+1+s^6+t^6+v^6+(x^3*y*s*t+y^3*t*v+x*v*s)/2
def cubic (a b c d e f h x y : K) :=
  a*x^3+b*y^3+c+d*x^2*y+e*y^2+f*x+h*x*y

theorem physical (z p q i j v : K) :
    sextic (z*i) (q*j) (p*i) (z*j) v =
    cubic (p^6+(z^3)^2) (q^6+(z^3)^2) (1+v^6)
      (z*(z^3*p*q/2)) (z*(q^3*v/2)) (z*(p*v/2)) 0 (i^2) (j^2) := by
  unfold sextic cubic
  ring

/-- Compare volume coefficients on the basis dp dq dz di dj.
Left includes the determinant of the original chart and dz/z.
Right includes the determinant 3 z² · 2i · 2j of (p,q,z³,i²,j²). -/
theorem physical_density (z p q i j v : K) (hz : z ≠ 0) :
    (z*i)^2*(q*j)^2*(p*i)^2*(z*j)^2*v * (-z^2*i*j) / z =
    -(v/12)*(p^2*q^2*z^3)*(i^2)^2*(j^2)^2*(3*z^2*(2*i)*(2*j)) := by
  field_simp
  ring

def P (m a b c d e f h : K) :=
  m*S a b c d e f + h*((9*a*b*c-m*d*e*f)/2) - h^4/48
def Q (m a b c d e f h : K) :=
  -(27*a^2*b^2*c^2 + m*(4*a^2*c*e^3 + 4*a*b^2*f^3 + 6*a*b*c*d*e*f +
    4*b*c^2*d^3) - m^2*d^2*e^2*f^2)/4 +
  h*m*M a b c d e f - h^2*m*S a b c d e f/12 +
    h^3*(5*a*b*c/8+m*d*e*f/24) + h^6/864

theorem descend_four (z a b c d e f h : K) :
    I4 a b c (z*d) (z*e) (z*f) h = P (z^3) a b c d e f h := by
  unfold I4 P S L
  ring

theorem descend_six (z a b c d e f h : K) :
    I6 a b c (z*d) (z*e) (z*f) h = Q (z^3) a b c d e f h := by
  unfold I6 Q B M S
  ring

omit [CharZero K] in
/-- A direct geometric-series identity, valid also at h = 0. -/
theorem coefficient (U h x y : K) :
    (U+h*x*y)*(U^2-h*x*y*U+h^2*x^2*y^2) = U^3+h^3*x^3*y^3 := by ring

omit [CharZero K] in
/-- The discriminant at t = 0 is nonzero when the base cubic is separable. -/
theorem nonzero_D₀ (a c f r : K) (ha : a ≠ 0) (hr : c = -a*r^3-f*r)
    (h : 27*a*c^2+4*f^3 ≠ 0) : D₀ a f r ≠ 0 := by
  intro bad
  apply h
  apply mul_left_cancel₀ ha
  subst c
  have id : a*(27*a*(-a*r^3-f*r)^2+4*f^3) =
      -D₀ a f r*(3*a*r^2+f)^2 := by
    unfold D₀
    ring
  rw [id, bad]
  ring

/-- The two quadratic completions have the same multiplier as the
coordinate Jacobian. The input A, E are the two leading coefficients. -/
theorem transport_density (j t A E b U V : K) (hj : j ≠ 0) (ht : t ≠ 0)
    (h : t^2*j*V = (-8*b)^2/4096 * (4*E) * (4*A) * U) :
    V = ((-8*b)/16 * ((-8*b)/64) * (2*E) * (2*A) / (t^2*j)) * U := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ht) hj)
  rw [h]
  field_simp
  ring
end CycleJet
