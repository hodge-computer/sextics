import Proposal.PfConnection

/-! # Two complementary blocks of a scaled matrix factorization -/
set_option autoImplicit false
namespace PfaffianCurrent.Compare
open Matrix
noncomputable section
variable {R V W : Type} [CommRing R] [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

def even (U V' : Matrix V W R) : Matrix (V ⊕ V) (W ⊕ W) R :=
  fromBlocks U 0 0 V'

def odd (U V' : Matrix V W R) : Matrix (V ⊕ V) (W ⊕ W) R :=
  fromBlocks 0 U V' 0

def grade (V R : Type) [DecidableEq V] [CommRing R] : Matrix (V ⊕ V) (V ⊕ V) R :=
  even 1 (-1)

theorem grades (X Y : Matrix V V R) :
    trace (grade V R * even X Y) = trace X - trace Y := by
  simp only [grade, even, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.neg_mul, Matrix.one_mul]
  simp [trace, Fintype.sum_sum_type, sub_eq_add_neg]

omit [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] in
theorem deriv_odd (D : Diff R) (X Y : Matrix V W R) :
    deriv D (odd X Y) = odd (deriv D X) (deriv D Y) := by
  ext i j
  cases i <;> cases j <;> simp [deriv, odd]

omit [DecidableEq V] [Fintype V] in
theorem deriv_smul (D : Diff R) (b : R) (X : Matrix V V R) :
    deriv D (b • X) = D b • X + b • deriv D X := by
  ext i j
  simp [deriv, Derivation.leibniz, add_comm, mul_comm]

theorem nabla_big (D : Diff R) (w b : R) (M P : Matrix V V R)
    (hb : D b = (w+w)*b) :
    nabla D w (even 0 (-(w • (1 : Matrix V V R)))) (odd M (b • P)) =
      odd (deriv D M) (b • deriv D P) := by
  rw [nabla, deriv_odd, deriv_smul, hb]
  simp only [even, odd, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add,
    add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, smul_zero,
    fromBlocks_smul, add_smul, ← smul_smul]
  congr 1 <;> ext i j <;> simp; ring

omit [DecidableEq V] in
theorem six_blocks (a b c d e f g h i j k l : Matrix V V R) :
    odd a b * odd c d * odd e f * odd g h * odd i j * odd k l =
      even (a*d*e*h*i*l) (b*c*f*g*j*k) := by
  simp only [odd, even, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero]

omit [Fintype V] in
theorem one_even (b : R) :
    b • (1 : Matrix (V ⊕ V) (V ⊕ V) R) = even (b • 1) (b • 1) := by
  rw [← fromBlocks_one, fromBlocks_smul, smul_zero, even]

theorem square_odd (X Y : Matrix V V R) (c : R)
    (h : X * Y = c • (1 : Matrix V V R)) (k : Y * X = c • (1 : Matrix V V R)) :
    odd X Y * odd X Y = c • (1 : Matrix (V ⊕ V) (V ⊕ V) R) := by
  rw [one_even]
  simp only [odd, even, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, h, k]

end
end PfaffianCurrent.Compare
