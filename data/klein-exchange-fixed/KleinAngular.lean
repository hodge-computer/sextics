import Proposal.KleinCheck
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The infinitesimal angular direction

All the coordinates here are integral expressions. The quadratic forms
in the two triples use the matrices 14R and 14S of the proof. Acting
by the third matrix on X and its negative on Y gives an auxiliary
sextic, the angular derivative of the protected polynomial.
The coordinate formulas and energy identity are due to fqlx.
Prepared with OpenAI Codex.
-/

namespace KleinAngular

open KleinRadix

def h : E := .var 0

def z : Fin 6 → E := ![.var 2, .var 3, .var 4, .var 5, .var 6, .var 1]

def sextic (a b c d e f : E) : E :=
  a^5*c + 5*a^4*f^2 + 20*a^3*c*d*e - 5*a^2*b^2*c^2 - 10*a^2*b^2*d*f
    - 20*a^2*b*c*e^2 - 10*a^2*c^2*e*f - 20*a^2*d*e*f^2 + 5*a^2*e^4
    + a*b^5 + 20*a*b^3*e*f - 20*a*b^2*c*f^2 - 20*a*b*c^2*d^2
    + 20*a*b*d^3*f - 10*a*b*e^2*f^2 - 10*a*c*d^2*e^2 + 20*a*c*e*f^3
    + 5*b^4*d^2 - 10*b^2*c^2*d*e - 20*b^2*d^2*e*f + 5*b^2*f^4
    + b*c^5 + 20*b*c^3*d*f - 10*b*c*d^2*f^2 + 20*b*c*d*e^3 + 5*c^4*e^2
    + 5*c^2*d^4 - 20*c^2*d*e^2*f + d^5*f - 5*d^2*e^2*f^2 + d*e^5 + e*f^5

def F := sextic (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)

def Q := z 0*z 3 + z 1*z 4 + z 2*z 5

def symm (a b c d e f : E) (x y w : E) : Fin 3 → E :=
  ![a*x + b*y + c*w, b*x + d*y + e*w, c*x + e*y + f*w]

def R := symm (h^2+3*h+4) (2*h^2-h-6) (2-3*h^2-2*h)
  (9-3*h^2-2*h) (h^2+3*h-3) (2*h^2-h+1)

def S := symm (5*h^2+h-8) (3*h^2+2*h-2) (3-h^2-3*h)
  (3-h^2+4*h) (6-2*h^2+h) (5-4*h^2-5*h)

def T := symm (h^2-h-2) (h-2) (h^2-4)
  (h^2+2*h-1) (-h^2-h-1) (3-2*h^2-h)

def X (M : E → E → E → Fin 3 → E) := M (z 0) (z 1) (z 2)

def Y (M : E → E → E → Fin 3 → E) := M (z 3) (z 4) (z 5)

def dotX (f : Fin 3 → E) := z 0*f 0 + z 1*f 1 + z 2*f 2

def dotY (f : Fin 3 → E) := z 3*f 0 + z 4*f 1 + z 5*f 2

def a := dotX (X R)
def b := dotY (Y R)
def c := dotY (X R)
def U := dotX (X S)
def V := dotY (Y S)

def L := b - a
def W := U - V
def x := -(2*(a+b))
def y := U + V
def u := 4*c
def v := 14*Q-c

def m := dotY (X T)
def D := 2*v^2-y^2+W^2

def direction : Fin 6 → E :=
  ![X T 0, X T 1, X T 2, -Y T 0, -Y T 1, -Y T 2]

def polyP :=
  8*x^3-200*x^2*y+540*x*y^2+520*y^3-26*x*u^2+320*x*u*v-1600*x*v^2
    + 180*y*u^2-320*y*u*v-640*y*v^2 + 4*W*(L*(60*x+220*y)-W*(225*x+90*y))

def polyE :=
  let k := 7*(3*W + 5*L)
  let A := 20*y*u+(5*x-2*y)*v
  let C := 20*W*u-(19*W+5*L)*v
  let B := 20*W*(x*y+8*u*v)+(20*L+68*W)*y^2-320*(L+W)*v^2-4*k*W^2
  7*(4*B^2 + 128*D*(4*k*v*C-A^2))

theorem rank_check : test 4 (2^48) (reduce (a*b - c^2)) = true := by
  decide +kernel

theorem square_check : test 4 (2^48) (reduce (D - 14*m^2)) = true := by
  decide +kernel

end KleinAngular

/-!
## The angular derivative and the sextic factor of the discriminant

With m² = 28 d, the angular derivative supplies the other factor.
This avoids squaring the full cleared determinant in six variables.
-/

namespace KleinEnergy

open KleinRadix KleinAngular KleinTangent KleinGrid PolynomialEncoding.SignedExpressions

def velocity : ℕ → E
  | 0 => 0
  | 1 => direction 5
  | n+2 => if hn : n < 5 then direction ⟨n, by omega⟩ else 0

def omegaF := diff velocity F

def energy := 7*((256*14^3*F - polyP)^2 + polyE) - 1024*14^6*omegaF^2

theorem energy_grade : grade energy = some 12 := by decide +kernel

theorem energy_bound : bounded 12 (2^160) (reduce energy) = true := by
  decide +kernel

theorem energy_check (n : Fin 13) : checkAt 12 (2^160) n.val (reduce energy) = true := by
  fin_cases n <;> decide +kernel

theorem identity {K : Type*} [Field K] (p : ℕ → K)
    (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hu : p 1 ≠ 0) :
    ringEval p energy = 0 :=
  on_grid p hh hu (by decide) energy_grade energy_bound energy_check

end KleinEnergy
