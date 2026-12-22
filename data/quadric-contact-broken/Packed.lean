import Proposal.Resultant

/-!
The divergence identity has the larger positional check. Assemble each
coefficient first, then shift the resulting signed integer to its place in
the Kronecker encoding. This avoids the kernel retaining intermediate powers
of two for every term. The bridge below proves agreement with the polynomial
evaluation used in the soundness theorem.
-/
namespace Contact
open PolynomialEncoding.KroneckerCheck PolynomialEncoding.SignedExpressions

def small (w : Weight) : List Row → ℤ
  | [] => 0
  | r::rs => Int.add ((r.coeff*(w r : ℤ)) <<< (packing.offset 0 * r.i + packing.offset 1 * r.j)) (small w rs)

def medium (w : Weight) : Group → ℤ
  | [] => 0
  | (k,a)::rs => Int.add ((small w a) <<< (packing.offset 2 * k)) (medium w rs)

def packed (w : Weight) : Table → ℤ
  | [] => 0
  | (n,g)::t => Int.add ((medium w g) <<< (packing.offset 3 * n)) (packed w t)

private theorem small_eq (w : Weight) (a : List Row) :
    small w a = ringEval packing.point (inner w a) := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    simp only [small,inner,ringEval,ih,Int.shiftLeft_eq]
    refine congrArg (fun a : ℤ => a + ringEval packing.point (inner w rs)) ?_
    rw [pow_add, pow_mul, pow_mul, Packing.point_eq, Packing.point_eq, Int.cast_id,
      mul_assoc (r.coeff * (w r : ℤ))]

private theorem medium_eq (w : Weight) (a : Group) :
    medium w a = ringEval packing.point (blockExpr w a) := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,a⟩
    simp only [medium,blockExpr,ringEval,ih,Int.shiftLeft_eq,small_eq,pow_mul,Packing.point_eq]
    exact congrArg (fun a : ℤ => a + ringEval packing.point (blockExpr w rs)) (mul_comm _ _)

theorem packed_eq (w : Weight) (a : Table) :
    packed w a = ringEval packing.point (chart w a) := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,a⟩
    simp only [packed,chart,ringEval,ih,Int.shiftLeft_eq,medium_eq,pow_mul,Packing.point_eq]
    exact congrArg (fun a : ℤ => a + ringEval packing.point (chart w rs)) (mul_comm _ _)

theorem direction_value :
    fastEvalZ packing.point (along First Second Third) = fastEvalZ packing.point (rhs Den) := by
  simp only [fastEvalZ_eq, along, rhs, ringEval, ← packed_eq]
  decide +kernel

theorem cancellation_value :
    fastEvalZ packing.point (defect Den First Second Third) = fastEvalZ packing.point (.num 0) := by
  simp only [fastEvalZ_eq, defect, ringEval, ← packed_eq]
  decide +kernel

end Contact
