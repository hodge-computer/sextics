import HodgeComputer.Constructions.CubicSurfaces.DirectionalResultant
import Mathlib.Tactic.Eval
import HodgeComputer.Constructions.PolynomialEncoding.Packing

/-!
# A directional resultant in weighted coordinates

The plane section is cut out by a line, a conic and a cubic. We use its
resultant and the three coefficient derivatives directly. All identities in
the tables are checked over the integers, independently of their derivation.
-/

namespace Endpoint
open Lean.Grind.CommRing PolynomialEncoding.SignedExpressions
open PolynomialEncoding.KroneckerCheck

/-- A term in a block of fixed N-degree, with the other four exponents. -/
structure Row where
  m : ℕ
  k : ℕ
  j : ℕ
  l : ℕ
  c : ℤ
  deriving Lean.ToExpr

abbrev Table := List (ℕ × List Row)
abbrev Weight := ℕ → Row → ℕ

def one : Weight := fun _ _ => 1
def ab : Weight := fun _ r => r.j + 3*r.l + 2*r.k
def cm : Weight := fun _ r => r.m
def cn : Weight := fun n _ => n

def graded (d : ℕ) (t : Table) : Bool :=
  t.all fun (n,rs) => rs.all fun r => decide (r.m+n+3*r.j+3*r.l+2*r.k = d)

/-- Work on the chart M=1. Group the most expensive power once per block. -/
def blockExpr (n : ℕ) (w : Weight) : List Row → Expr
  | [] => .num 0
  | r :: rs =>
    .add (.mul (.mul (.mul (.intCast (r.c * (w n r : ℤ))) (.pow (.var 0) r.l))
      (.pow (.var 1) r.j)) (.pow (.var 2) r.k)) (blockExpr n w rs)

def chart (w : Weight) : Table → Expr
  | [] => .num 0
  | (n,rs) :: t => .add (.mul (.pow (.var 3) n) (blockExpr n w rs)) (chart w t)

/-- Dot product with the differential of the cubic. -/
def along (x y z : Table) : Expr :=
  let l := Expr.var 0
  let j := Expr.var 1
  let k := Expr.var 2
  let n := Expr.var 3
  .add (.add (.mul (chart one x)
    (.add (.add j (.mul (.num 3) l)) (.mul (.num 2) (.mul k n))))
    (.mul (chart one y) (.sub (.num 3) (.mul (.num 3) (.pow n 2)))))
    (.mul (chart one z) (.sub k (.mul (.num 6) n)))

/-- Euler derivatives in the divergence numerator, multiplied through by N. -/
def defect (d x y z : Table) : Expr :=
  let n := Expr.var 3
  let ex := chart one x
  .sub (.mul (chart one d) (.add
    (.mul n (.add (.add (.mul (.num 3) ex) (chart ab x)) (chart cm y))) (chart cn z)))
    (.add (.mul n (.add (.mul ex (chart ab d)) (.mul (chart one y) (chart cm d))))
      (.mul (chart one z) (chart cn d)))

private def packing : Packing 4 := ⟨![13, 13, 20, 32], 68⟩

def pointValue (t : Table) : ℤ :=
  (t.map (fun (n,rs) => if n = 0 then
    (rs.map fun r => if r.k + r.j = 0 then r.c else 0).sum else 0)).sum

structure Data where
  D : Table
  X : Table
  Y : Table
  Z : Table
  hD : graded 21 D = true
  hX : graded 18 X = true
  hY : graded 19 Y = true
  hZ : graded 19 Z = true
  hp : pointValue D = -708588
  dir : packing.Certifies (along X Y Z) (chart one D)
  div : packing.Certifies (defect D X Y Z) (.num 0)

theorem Data.direction {R : Type*} [CommRing R] (data : Data) (v : ℕ → R) :
    ringEval v (along data.X data.Y data.Z) = ringEval v (chart one data.D) :=
  data.dir.sound v

theorem Data.divergence {R : Type*} [CommRing R] (data : Data) (v : ℕ → R) :
    ringEval v (defect data.D data.X data.Y data.Z) = 0 := by
  simpa only [ringEval, Int.cast_zero] using data.div.sound v

open CubicResultant

/-- Taylor data at (1,M,N) of L X³ + J X + K X²Z + Y³ − 3Y Z².
The five parameters are M,N,K,J,L in that order. -/
private def endpoint : Cubic 5 :=
  let m := Poly.var 5 0
  let n := Poly.var 5 1
  let k := Poly.var 5 2
  let j := Poly.var 5 3
  let l := Poly.var 5 4
  { gradient := ![j+3*l+2*k*n, 3*m*m-3*n*n, k-6*m*n]
    hessian := ![![6*l+2*k*n,0,2*k], ![0,6*m,-6*n], ![2*k,-6*n,-6*m]]
    coeff := ![![l,0,k], ![0,1,0], ![0,-3,0]] }

/-- Taylor expansion of the source X² at X = 1. -/
private def target : Source 5 := ⟨1, ![2,0,0], ![1,0,0]⟩

private def table (f : Poly 5) (scale : ℤ) : Table := Id.run do
  let mut groups : Std.HashMap ℕ (List Row) := ∅
  for (p,a) in f.terms do
    if a != 0 then
      let row : Row := ⟨p[0]!,p[2]!,p[3]!,p[4]!,a / scale⟩
      groups := groups.insert p[1]! (row :: groups.getD p[1]! [])
  return groups.toList

-- Remove the common Hessian factor 8 and divide the variations by 3!.
private noncomputable def den : Table := eval% table endpoint.resultant 8
private noncomputable def rad : Table := eval% table (endpoint.variation target 0) 48
private noncomputable def first : Table := eval% table (endpoint.variation target 1) 48
private noncomputable def second : Table := eval% table (endpoint.variation target 2) 48

private theorem dir_check : packing.Certifies (along rad first second) (chart one den) := by
  constructor <;> decide +kernel

private theorem div_check : packing.Certifies (defect den rad first second) (.num 0) := by
  constructor <;> decide +kernel

noncomputable def witness : Data :=
  ⟨den, rad, first, second, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, dir_check, div_check⟩

end Endpoint
