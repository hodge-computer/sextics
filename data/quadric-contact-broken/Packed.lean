import Proposal.Tables

/-!
The divergence identity has the larger positional check. Assemble each
coefficient first, then shift the resulting signed integer to its place in
the Kronecker encoding. This avoids the kernel retaining intermediate powers
of two for every term. The bridge below proves agreement with the polynomial
evaluation used in the soundness theorem.
-/
namespace Contact
open PolynomialEncoding.KroneckerCheck PolynomialEncoding.SignedExpressions
set_option exponentiation.threshold 100000

def small (w : Weight) : List Row → ℤ
  | [] => 0
  | r::rs => Int.add ((r.coeff*(w r : ℤ)) <<< (168*(r.i+31*r.j))) (small w rs)

def medium (w : Weight) : Group → ℤ
  | [] => 0
  | (k,a)::rs => Int.add ((small w a) <<< (135408*k)) (medium w rs)

def packed (w : Weight) : Table → ℤ
  | [] => 0
  | (n,g)::t => Int.add ((medium w g) <<< (4062240*n)) (packed w t)

def contraction (d x y z : Table) : ℤ :=
  let p := 2^(1+5208+4062240)
  let q := 2^(1+168)
  let h := 2^(168+5208+4062240)
  let lhs := Int.add (Int.add (Int.mul p (packed Row.i x)) (Int.mul q (packed Row.j y)))
    (Int.mul h (packed (fun r => e r + 2) z))
  let rhs := Int.add (Int.add
    (Int.mul p (Int.mul (packed one x) (packed Row.i d)))
    (Int.mul q (Int.mul (packed one y) (packed Row.j d))))
    (Int.mul h (Int.mul (packed one z) (packed e d)))
  Int.sub (Int.mul (packed one d) lhs) rhs

end Contact

namespace Contact
open PolynomialEncoding.KroneckerCheck PolynomialEncoding.SignedExpressions

def v : ℕ → ℤ
  | 0 => 2^168
  | 1 => 2^5208
  | 2 => 2^135408
  | 3 => 2^4062240
  | _ => 0

private theorem small_eq (w : Weight) (a : List Row) :
    small w a = ringEval v (inner w a) := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    simp only [small,inner,ringEval,ih,Int.shiftLeft_eq]
    refine congrArg (fun a : ℤ => a + ringEval v (inner w rs)) ?_
    change _ * 2^(168*(r.i+31*r.j)) = _ * ((2:ℤ)^168)^r.i * ((2:ℤ)^5208)^r.j
    rw [Nat.mul_add,pow_add,pow_mul,← Nat.mul_assoc,show 168*31=5208 by decide,pow_mul]
    rw [Int.cast_id,mul_assoc (r.coeff * (w r : ℤ))]

private theorem medium_eq (w : Weight) (a : Group) :
    medium w a = ringEval v (blockExpr w a) := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,a⟩
    simp only [medium,blockExpr,ringEval,ih,Int.shiftLeft_eq,small_eq,pow_mul]
    exact congrArg (fun a : ℤ => a + ringEval v (blockExpr w rs)) (mul_comm _ _)

theorem packed_eq (w : Weight) (a : Table) :
    packed w a = ringEval v (chart w a) := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,a⟩
    simp only [packed,chart,ringEval,ih,Int.shiftLeft_eq,medium_eq,pow_mul]
    exact congrArg (fun a : ℤ => a + ringEval v (chart w rs)) (mul_comm _ _)

theorem contraction_eq (d x y z : Table) :
    contraction d x y z = ringEval v (defect d x y z) := by
  have hp : (2:ℤ)^(1+5208+4062240) = 2*(v 1*v 3) := by
    rw [pow_add,pow_add,pow_one,mul_assoc]
    rfl
  have hq : (2:ℤ)^(1+168) = 2*v 0 := by rw [pow_add,pow_one]; rfl
  have hh : (2:ℤ)^(168+5208+4062240) = v 0*(v 1*v 3) := by
    rw [pow_add,pow_add,mul_assoc]
    rfl
  simp only [contraction,packed_eq,defect,ringEval,Int.cast_ofNat,hp,hq,hh]
  rfl

end Contact
