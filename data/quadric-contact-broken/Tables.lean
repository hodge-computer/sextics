import HodgeComputer.Constructions.PolynomialEncoding.KroneckerCheck

/-! Exact sparse expressions in the coordinates S,T,r,c,d. Each outer block
has fixed n = floor((T-degree + r-degree + c-degree)/2). On substituting
(T,r,d) = (tc,uc,1), its c-dependence is (c²)^n times one known parity factor.
This halves the final Kronecker stride. -/

noncomputable section
namespace Contact
open Lean.Grind.CommRing PolynomialEncoding.SignedExpressions
open PolynomialEncoding.KroneckerCheck

structure Row where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  m : ℕ
  coeff : ℤ
  deriving Lean.ToExpr

abbrev Group := List (ℕ × List Row)
abbrev Table := List (ℕ × Group)
def rows (g : Group) := g.flatMap Prod.snd
abbrev Weight := Row → ℕ

def one : Weight := fun _ => 1
def e : Weight := fun r => r.l + r.m

def graded (d parity : ℕ) (ts : Table) : Bool :=
  ts.all fun (n,rs) => rs.all fun (k,a) => a.all fun r =>
    decide (r.k = k) && decide (2*r.i+2*r.j+2*r.k+r.l+r.m = d ∧ r.j+r.k+r.l = 2*n+parity)

def inner (w : Weight) : List Row → Expr
  | [] => .num 0
  | r :: rs =>
    .add (.mul (.mul (.intCast (r.coeff * (w r : ℤ))) (.pow (.var 0) r.i))
      (.pow (.var 1) r.j)) (inner w rs)

def blockExpr (w : Weight) : Group → Expr
  | [] => .num 0
  | (k,a) :: rs => .add (.mul (.pow (.var 2) k) (inner w a)) (blockExpr w rs)

def chart (w : Weight) : Table → Expr
  | [] => .num 0
  | (n,rs) :: t => .add (.mul (.pow (.var 3) n) (blockExpr w rs)) (chart w t)

private abbrev m := Expr.mul
private abbrev a := Expr.add
private abbrev c := Expr.num

def along (x y z : Table) : Expr :=
  let s := Expr.var 0
  let t := Expr.var 1
  let r := Expr.var 2
  let u := Expr.var 3
  let fs := a (m (c 42) (.pow s 2)) (m u
    (a (m (c 7) (.pow t 2)) (m (c 280) (a (.pow r 2) (a r (c 1))))))
  let ft := a (m (c 14) (m s t)) (m (c 20) (m r (a u (c 2))))
  let fz := a (m (c 280) (m s (m u (a r (c 2)))))
    (a (m (c 20) (m t (m r (m u (a u (c 2)))))) (m (c 336) (a (.pow u 3) (c 1))))
  a (a (m (chart one x) fs) (m (chart one y) ft)) (m (chart one z) fz)

def rhs (d : Table) : Expr := m (c 42) (m (.var 1) (chart one d))

def defect (d x y z : Table) : Expr :=
  let s := Expr.var 0
  let t := Expr.var 1
  let u := Expr.var 3
  let p := m (c 2) (m t u)
  let q := m (c 2) s
  let h := m s (m t u)
  let lhs := a (a (m p (chart Row.i x)) (m q (chart Row.j y)))
    (m h (chart (fun r => e r + 2) z))
  let v := a (a (m p (m (chart one x) (chart Row.i d))) (m q (m (chart one y) (chart Row.j d))))
    (m h (m (chart one z) (chart e d)))
  .sub (m (chart one d) lhs) v

private def limit (i : Fin 4) : ℕ := ![31,26,30,40] i
private def base : ℕ := 2^168

def test (e f : Expr) : Bool :=
  let v : ℕ → ℤ := fun
    | 0 => Int.ofNat base
    | 1 => Int.ofNat (Nat.pow base 31)
    | 2 => Int.ofNat (Nat.pow base 806)
    | 3 => Int.ofNat (Nat.pow base 24180)
    | _ => 0
  let t : ℕ → ℕ := fun i => if i < 4 then 1 else 0
  let p := fastSplitNat t e
  let q := fastSplitNat t f
  varsInRange 4 e && varsInRange 4 f &&
  decide (exprDeg 0 e < 31) && decide (exprDeg 1 e < 26) &&
  decide (exprDeg 2 e < 30) && decide (exprDeg 3 e < 40) &&
  decide (exprDeg 0 f < 31) && decide (exprDeg 1 f < 26) &&
  decide (exprDeg 2 f < 30) && decide (exprDeg 3 f < 40) &&
  decide (Nat.add p.1 q.2 < base) && decide (Nat.add q.1 p.2 < base) &&
  decide (fastEvalZ v e = fastEvalZ v f)

set_option exponentiation.threshold 100000 in
theorem sound {R : Type*} [CommRing R]
    (v : ℕ → R) (e f : Expr) (h : test e f = true) : ringEval v e = ringEval v f := by
  dsimp only [test] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨he,hf⟩,e0⟩,e1⟩,e2⟩,e3⟩,f0⟩,f1⟩,f2⟩,f3⟩,hp⟩,hn⟩,hd⟩
  let b : ℕ → ℤ := fun
    | 0 => Int.ofNat base
    | 1 => Int.ofNat (Nat.pow base 31)
    | 2 => Int.ofNat (Nat.pow base 806)
    | 3 => Int.ofNat (Nat.pow base 24180)
    | _ => 0
  have hb : b = fun i => (value limit base i : ℤ) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 => simp [b, value, stride, Fin.prod_univ_four, limit]
    | i + 4 => simp [b, value]
  apply identity_of_kronecker v limit base e f (by decide) he hf
  · intro i; fin_cases i <;> simpa [limit]
  · intro i; fin_cases i <;> simpa [limit]
  · simpa [positiveMass, fastSplitNat_eq] using hp
  · simpa [negativeMass, fastSplitNat_eq] using hn
  · change fastEvalZ b e = fastEvalZ b f at hd
    simpa only [fastEvalZ_eq,hb] using hd

end Contact
