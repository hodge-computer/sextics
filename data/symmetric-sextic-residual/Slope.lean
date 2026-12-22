import Proposal.PhysicalField
import HodgeComputer.Constructions.PolynomialEncoding.SignedExpressions

/-! The primitive slope section via the rank-three norm.
All arithmetic is in integer expressions. There is no expansion in the six
physical variables. A Taylor polynomial recovers the homogeneous quotient. -/
namespace SymmetricSexticResidual.Slope
open Lean.Grind.CommRing PolynomialEncoding.SignedExpressions

section Circuit
local instance : Add Expr := ⟨.add⟩
local instance : Mul Expr := ⟨.mul⟩
local instance : Neg Expr := ⟨.neg⟩
local instance : Sub Expr := ⟨.sub⟩
local instance : Pow Expr ℕ := ⟨.pow⟩
local instance (n : ℕ) : OfNat Expr n := ⟨.num n⟩

structure Tri where
  a : Expr
  b : Expr
  c : Expr

def scalar (v : Expr) : Tri := ⟨v,0,0⟩
local instance : Add Tri := ⟨fun u v => ⟨u.a+v.a,u.b+v.b,u.c+v.c⟩⟩
local instance : Sub Tri := ⟨fun u v => ⟨u.a-v.a,u.b-v.b,u.c-v.c⟩⟩
local instance : Neg Tri := ⟨fun u => ⟨-u.a,-u.b,-u.c⟩⟩
local instance (n : ℕ) : OfNat Tri n := ⟨scalar (.num n)⟩

/-- Multiplication by t modulo t³ = r₀ + r₁ t + r₂ t². -/
def shift (r v : Tri) : Tri := ⟨r.a*v.c,v.a+r.b*v.c,v.b+r.c*v.c⟩
def prod (r u v : Tri) : Tri :=
  let w := shift r v
  let h := shift r w
  ⟨u.a*v.a+u.b*w.a+u.c*h.a, u.a*v.b+u.b*w.b+u.c*h.b, u.a*v.c+u.b*w.c+u.c*h.c⟩
def norm (r v : Tri) : Expr :=
  let w := shift r v
  let h := shift r w
  v.a*(w.b*h.c-w.c*h.b) - v.b*(w.a*h.c-w.c*h.a) + v.c*(w.a*h.b-w.b*h.a)

def block (s q : Expr) : Expr :=
  7*(143*s^3 - 828*s^2*q + 1404*s*q^2 - 594*q^3)

/-- Linear, quadratic and cubic Taylor terms with scaling 2, 2 and 1. -/
def frameLine (r u v : Tri) (d L s q t w : Expr) : Tri → Tri → Tri → Tri × Tri × Tri :=
  letI : Mul Tri := ⟨prod r⟩
  -- An unsymmetrized trilinear form with diagonal 7 d² L³ e.
  let side := fun i j k l m r : Tri =>
    7*(143*i*k*m-828*i*k*r+1404*i*l*r-594*j*l*r)
  let tr := fun (A B C : Fin 4 → Tri) =>
    let i := A 0
    let j := A 1
    let k := A 2
    let l := A 3
    let p := B 0
    let q := B 1
    let r := B 2
    let w := B 3
    let x := C 0
    let y := C 1
    let z := C 2
    let t := C 3
    (-28*(i-3*j)*(p-3*q)*(x-3*y)*scalar d*u -28*(k-3*l)*(r-3*w)*(z-3*t)*v +
     (side i j p q x y + side k l r w z t + 1215*j*w*(y+2*t))*scalar (d*L))*u*v -
    175*i*(5*p-9*q)*(5*x-9*y)*scalar (d*L^2)*v -
    175*k*(5*r-9*w)*(5*z-9*t)*scalar (d^2*L^2)*u
  let Z := ![scalar s,scalar q,scalar t,scalar w]
  let line := fun i j k : Tri =>
    let h := ![i,j,k,0]
    (2*(tr Z Z h + tr Z h Z + tr h Z Z),2*(tr Z h h + tr h Z h + tr h h Z),tr h h h)
  line

/-- Polarize in the two directions of the pivot frame, then take both norms. -/
def frameNorm (r u v : Tri) (line : Tri → Tri → Tri → Tri × Tri × Tri) : Expr × Expr :=
  letI : Mul Tri := ⟨prod r⟩
  let cube := fun z : Tri => z*z*z
  let sq := fun z : Tri => z*z
  let fa := (line 1 0 0).1
  let fb := (line 0 1 0).1
  let ft := (line 0 0 1).1
  let z := (line (-ft) 0 fa).2
  let p := (line (-ft-fb) fa fa).2
  let m := (line (fb-ft) (-fa) fa).2
  let y := (line (-fb) fa 0).2
  let q₀ := 2*z.1
  let q₁ := p.1-m.1
  let q₂ := 2*y.1
  let c₀ := 2*z.2
  let c₁ := p.2-m.2-2*y.2
  let c₂ := p.2+m.2-2*z.2
  let c₃ := 2*y.2
  let r₀ := sq q₂*c₀ - q₀*(q₂*c₂-q₁*c₃)
  let r₁ := sq q₂*c₁ - q₂*q₀*c₃ - q₁*(q₂*c₂-q₁*c₃)
  let top := q₂*sq r₀-q₁*r₀*r₁+q₀*sq r₁
  let bot := sq q₂*sq (cube fa)*sq u*sq v*cube v
  (norm r top,norm r bot)

def frameCircuit (r u v : Tri) (d L s q t w : Expr) : Expr × Expr :=
  frameNorm r u v (frameLine r u v d L s q t w)

/-- Substitute V=1+(n/d)(U-1) in 7e, clear d², and make the cubic monic
by t=L U where L is its leading coefficient. The moving cubic is then
evaluated as 7 d² L³ e. Keep the scalar boundary factors separate from
the two norms, so division inside the cubic algebra can be checked first. -/
def factors : (Expr × Expr) × Expr :=
  let s : Expr := .var 0
  let q : Expr := .var 1
  let t : Expr := .var 2
  let w : Expr := .var 3
  let n : Expr := .var 4
  let d : Expr := .var 5
  let a := -28*(s-3*q)^3
  let b := -28*(t-3*w)^3
  let c := block s q + block t w + 1215*q*w*(q+2*w)
  let D := -175*s*(5*s-9*q)^2
  let E := -175*t*(5*t-9*w)^2
  let L := n*(d*a+n*b)
  let h := d-n
  let g₂ := (d*a+2*n*b)*h + c*d*n
  let g₁ := b*h^2 + c*d*h + D*d*n + E*d^2
  let g₀ := D*d*h
  let r : Tri := ⟨-(g₀*L^2),-(g₁*L),-g₂⟩
  let u : Tri := ⟨0,1,0⟩
  let v : Tri := ⟨h*L,n,0⟩
  let content := w^18*s^3*(5*s-9*q)^12*(5*t-9*w)^6
  (frameCircuit r u v d L s q t w,d^45*L^54*n^12*(n-d)^5*(a*d+b*n)^3*content)

def circuit : Expr × Expr := (factors.1.1,factors.1.2*factors.2)

end Circuit

def sample : ℕ → ℤ
  | 0 => 49
  | 1 => 0
  | 2 => -121
  | 3 => -36
  | 4 => -14400
  | 5 => -144
  | _ => 0

theorem norm_ne : ringEval sample circuit.1 ≠ 0 ∧ ringEval sample circuit.2 ≠ 0 := by
  decide +kernel

end SymmetricSexticResidual.Slope
