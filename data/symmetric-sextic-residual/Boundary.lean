import Proposal.VerticalIdentity

/-! Boundary calculation for the second residue transfer. All coordinates are
on W = 1. Form carries an integer polynomial and a constant denominator.
The quotient by the conic is reconstructed from the high x coefficients. -/

namespace SymmetricSexticResidual.Boundary
open Lean.Grind.CommRing PolynomialEncoding.KroneckerCheck
open PolynomialEncoding.BivariateExpressions PolynomialEncoding.SignedExpressions
open VerticalData VerticalIdentity K5Field

structure Form where
  top : Biv
  den : ℕ

def lit (n : ℤ) (d : ℕ := 1) : Form := ⟨.cons (.num n) 0 0 .nil, d⟩
instance (n : ℕ) : OfNat Form n := ⟨lit n⟩
instance : Neg Form := ⟨fun a => ⟨negBiv a.top, a.den⟩⟩
instance : Add Form := ⟨fun a b =>
  let d := a.den.lcm b.den
  ⟨merge 512 (bivScale (d / a.den) a.top) (bivScale (d / b.den) b.top), d⟩⟩
instance : Sub Form := ⟨fun a b => a + -b⟩
instance : Mul Form := ⟨fun a b => ⟨multiply a.top b.top, a.den * b.den⟩⟩

def S : Form := ⟨.cons eS 0 0 .nil, 1⟩
def Q : Form := ⟨.cons eQ 0 0 .nil, 1⟩
def T : Form := ⟨.cons eT 0 0 .nil, 1⟩
def x : Form := ⟨.cons (.num 1) 1 0 .nil, 1⟩
def y : Form := ⟨.cons (.num 1) 0 1 .nil, 1⟩
def H : Form := ⟨H0_int_biv, 7⟩
def M : Form := ⟨MA_biv, 1⟩
def fx := 6*S*x
def fy := 6*T*y
def fs := 3*x*x - 6*S*S + 12*S*Q - 3*Q*Q
def fq := 6*S*S - 6*S*Q - 6*Q*Q + lit 10 7*(Q+1)
def ft := 3*y*y - 6*T*T + 12*T - 3
def χ := 5*S - 9*Q
def ψ := 5*T - 9
def R := lit 5 27*χ
def N := lit 5 27*ψ
def D := -25*S*χ*χ
def E := -25*T*ψ*ψ

/-- Coefficients of the linear factor of the polar quadric in local block order. -/
def polar (rev : Bool) : Fin 4 → Form :=
  if rev then ![lit (-19708) 1257375, lit 1472 1257375, lit (-16) 729, lit 188 2025]
  else ![lit (-112) 2395, lit 392 11975, lit (-892) 3645, lit 40 81]

def quad (rev : Bool) : Form :=
  let a := polar rev
  if rev then χ * (a 0*S + a 1*Q + a 2*T + a 3)
  else ψ * (a 0*T + a 1 + a 2*S + a 3*Q)

/-- The coefficient of the first variation at either mixed corner.
The derivative in j fixes the squared linear factor of the low block. -/
def direction (rev : Bool) : Fin 4 → Form :=
  let X := if rev then T-3 else S-3*Q
  let q := if rev then (1 : Form) else Q
  let z := if rev then S else T
  let l := if rev then χ else ψ
  let m := lit 1215 7
  let r := 297*X + 81*q + m*(if rev then 2*Q else 1)
  let b := lit 5 3*z
  let v := 297*X + m*(if rev then 2*b else b)
  let w := 459*X*X + m*b*b*(if rev then 1 else 2)
  let h := 918*X*X + 594*X*q + m*(2*Q+4)*b
  let α := lit 1 729*(-54*w + 27*h + v*v - lit 4 3*v*r + lit 1 3*r*r)
  let β := lit 1 27*(r-v)
  let a := polar rev
  let mo := l*(3*a 2 + a 3)
  let mj := l*(a 2*X + 3*z*a 0 + b*a 1)
  let re := lit 5 9*m*(if rev then 2 else 1)
  let onDir := fun (e o j : Form) =>
    2*z*quad rev*(e - lit 1 81*re*o) -
      lit 1 9*(α*mo*o + β*(mj*o + mo*j) + 3*mj*j)
  let u := onDir 0 3 X
  let v' := onDir 0 1 0
  let f := onDir 1 0 (3*z)
  let g := onDir (lit 5 9) 0 b
  if rev then ![f,g,u,v'] else ![u,v',f,g]

/-- E times the first mixed residue or D times the second. -/
def mixed (rev : Bool) : Fin 5 → Form :=
  let d := direction rev
  let s := d 0 - S*d 3
  let q := d 1 - Q*d 3
  let t := d 2 - T*d 3
  let r := lit 5 27*(5*s - 9*q)
  let n := lit 25 27*t
  let l := if rev then R else x-R
  let k := if rev then y-N else N
  let bx := if rev then (0 : Form) else -2*S*T*N
  let by' := if rev then 2*S*T*R else 0
  let bc := (S*t-T*s)*l*k + (if rev then (-2 : Form) else 2)*S*T*(l*n+k*r)
  let fc := fs*s+fq*q+ft*t
  let c := fx*by'-fy*bx
  ![c*s,c*q,c*t,fy*bc-fc*by',fc*bx-fx*bc]

def corners (i : Fin 5) : Form :=
  let ll := 2*S*T*R*N*(D*quad false-E*quad true)
  let pole := lit 12 729*S*T*(quad true+quad false)
  D*mixed false i + E*mixed true i +
    (![0,0,0,fy*ll+x*D*E*pole,y*D*E*pole-fx*ll] : Fin 5 → Form) i

/-- H times the numerator of the Poisson plus normal correction. -/
def poisson : Fin 5 → Form :=
  let u := fun a => Form.mk a D_u05.toNat
  let u6 := Form.mk u6_biv D_u6.toNat
  ![H*(fx*u u3_biv - fy*u u0_biv),H*(fx*u u4_biv - fy*u u1_biv),
    H*(fx*u u5_biv - fy*u u2_biv),
    fy*u6 - H*(x*M+fs*u u3_biv+fq*u u4_biv+ft*u u5_biv),
    H*(fs*u u0_biv+fq*u u1_biv+ft*u u2_biv-y*M) - fx*u6]

def residual : Fin 5 → Form :=
  ![lit 1 1257375*S*T*(21548-36750*S),
    -lit 1 59875*S*T*(147+1750*Q),lit 1 479*S*T*(42-14*T),
    lit 1 3*T*(y-T+2) - lit 1 1257375*T*x*(36750*S+10774),
    lit 1 3*S*(2*Q-S) - lit 1 1437*S*y*(42*T+63)]

def discrepancy (i : Fin 5) : Form :=
  D*E*(poisson i - H*H*residual i) - lit 729 16*H*corners i

def high : Biv → Biv
  | .nil => .nil
  | .cons a (n+2) k t => .cons a n k (high t)
  | .cons _ _ _ t => high t

def lhs (i : Fin 5) := scale (.mul (.num 21) eS) 0 0 (discrepancy i).top
def rhs (i : Fin 5) := multiply F5_int_biv (high (discrepancy i).top)

theorem boundary_polynomial (i : Fin 5) : evalBiv5 (lhs i) = evalBiv5 (rhs i) := by
  apply biv_denote_eq_of_kronecker3 vSQT _ _ 22 18 20 (2 ^ 160) (lhs i) (rhs i)
  fin_cases i <;> decide +kernel

theorem boundary_on_conic (i : Fin 5) : toK5 (evalBiv5 (discrepancy i).top) = 0 := by
  have eq := boundary_polynomial i
  have hl : evalBiv5 (lhs i) = 21 * MvPolynomial.X 0 * evalBiv5 (discrepancy i).top := by
    rw [lhs, evalBiv5, scale_denote]
    simp [ringEval, eS, vSQT, evalBiv5]
  have hr : evalBiv5 (rhs i) = 7 * F5 * evalBiv5 (high (discrepancy i).top) := by
    rw [← evalBiv5_F5_int]
    exact evalBiv5_bivMul _ _
  rw [hl, hr] at eq
  have h := congrArg toK5 eq
  rw [map_mul, map_mul, map_ofNat, map_mul, map_mul, toK5_F5, mul_zero, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (by simpa [toK5] using S_K_ne_zero))

end SymmetricSexticResidual.Boundary
