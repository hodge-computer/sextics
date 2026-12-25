import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Algebraic transport for a sparse plane cubic with moving xy coefficient. -/
noncomputable section
namespace CycleJet
variable {K : Type*} [Field K] [CharZero K]

def S (a b c d e f : K) := a*e^2*f + b*d*f^2 + c*d^2*e
def B (a b c d e f : K) :=
  -(27*a^2*b^2*c^2 + 4*a^2*c*e^3 + 4*a*b^2*f^3 + 6*a*b*c*d*e*f +
    4*b*c^2*d^3 - d^2*e^2*f^2)/4
def L (a b c d e f : K) := (9*a*b*c-d*e*f)/2
def M (a b c d e f : K) := a*b*e*f^2+a*c*d*e^2+b*c*d^2*f

def I4 (a b c d e f h : K) := S a b c d e f + h*L a b c d e f - h^4/48
def I6 (a b c d e f h : K) := B a b c d e f + h*M a b c d e f -
  h^2*S a b c d e f/12 + h^3*(5*a*b*c/8+d*e*f/24) + h^6/864

def J4 (a b c d e : K) := (3*b*d-12*a*e-c^2)/48
def J6 (a b c d e : K) :=
  (64*a*d^2+64*e*(b^2-4*a*c)-4*c*(16*b*d-64*a*e)/3+2*(4*c)^3/27)/4096

def D₀ (a f r : K) := (3*a*r)^2-4*a*(3*a*r^2+f)
def D₁ (a d f h r : K) := 2*(3*a*r)*(2*d*r+h)-4*(a*(d*r^2+h*r)+d*(3*a*r^2+f))
def D₂ (a d e h r : K) := (2*d*r+h)^2+6*a*r*e-4*d*(d*r^2+h*r)
def D₃ (a b d e f h r : K) := 2*(2*d*r+h)*e-4*b*(3*a*r^2+f)
def D₄ (b d e h r : K) := e^2-4*b*(d*r^2+h*r)

omit [CharZero K] in
set_option maxHeartbeats 2000000 in
theorem cubic_discriminant (a b d e f h r t : K) :
    (3*a*r+(2*d*r+h)*t+e*t^2)^2 -
    4*(a+d*t+b*t^3)*(3*a*r^2+f+(d*r^2+h*r)*t) =
    D₀ a f r + D₁ a d f h r*t + D₂ a d e h r*t^2 +
      D₃ a b d e f h r*t^3 + D₄ b d e h r*t^4 := by
  unfold D₀ D₁ D₂ D₃ D₄
  ring

set_option maxHeartbeats 8000000 in
theorem invariant_4 (a b c d e f h r : K) (hr : c = -a*r^3-f*r) :
    J4 (D₀ a f r) (D₁ a d f h r) (D₂ a d e h r) (D₃ a b d e f h r) (D₄ b d e h r) =
    I4 a b c d e f h := by
  subst c
  unfold J4 D₀ D₁ D₂ D₃ D₄ I4 S L
  ring

set_option maxHeartbeats 8000000 in
theorem invariant_6 (a b c d e f h r : K) (hr : c = -a*r^3-f*r) :
    J6 (D₀ a f r) (D₁ a d f h r) (D₂ a d e h r) (D₃ a b d e f h r) (D₄ b d e h r) =
    I6 a b c d e f h := by
  subst c
  unfold J6 D₀ D₁ D₂ D₃ D₄ I6 B M S
  ring

omit [CharZero K] in
theorem first_pencil (a b c d e f h r j t : K) (hr : c = -a*r^3-f*r) :
    a*(r+j)^3+b*(t*j)^3+c+d*(r+j)^2*(t*j)+e*(t*j)^2+f*(r+j)+h*(r+j)*(t*j) =
    j*((a+d*t+b*t^3)*j^2+(3*a*r+(2*d*r+h)*t+e*t^2)*j+
        (3*a*r^2+f+(d*r^2+h*r)*t)) := by
  subst c
  ring

omit [CharZero K] in
theorem complete_square (A B C j : K) :
    (2*A*j+B)^2-(B^2-4*A*C) = 4*A*(A*j^2+B*j+C) := by ring

omit [CharZero K] in
theorem second_pencil (b l c d e Z t : K) :
    (b+l*t+Z*t^2)^2-(b^2+2*b*l*t+c*t^2+d*t^3+e*t^4) =
      t^2*((Z^2-e)*t^2+(2*l*Z-d)*t+(2*b*Z+l^2-c)) := by ring

set_option maxHeartbeats 1000000 in
theorem weierstrass (b l c d e Z T : K) :
    ((-8*b)*T/64)^2 - ((-8*b*Z+4*c/3)/16)^3 -
      J4 (b^2) (2*b*l) c d e*((-8*b*Z+4*c/3)/16) -
      J6 (b^2) (2*b*l) c d e =
    (-8*b)^2/4096*(T^2-((2*l*Z-d)^2-4*(Z^2-e)*(2*b*Z+l^2-c))) := by
  unfold J4 J6
  ring

end CycleJet
