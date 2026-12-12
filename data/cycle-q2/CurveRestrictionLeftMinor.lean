import Proposal.CurveRestrictionModularMatrix

/-!
# The left minor of the curve restriction matrix

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option backward.isDefEq.respectTransparency false

/-! # Normal forms for the left restriction columns -/

section

/- Component: continuation_3/CurveRestrictionModularLeft.lean -/
section

set_option linter.unusedSimpArgs false

namespace CycleQ2CurveRestrictionModularChecks

open MvPolynomial CycleQ2CurveRestriction CycleQ2SparseModularPolynomial

open CycleQ2CurveRestrictionReflection CycleQ2CurveRestrictionMatrixCheck

open CycleQ2CurveRestrictionModularData

noncomputable section

variable {R : Type*} [CommRing R] [CharP R 109]

theorem left_quadric_value : value (R:=R) leftQuadric = quadric .left (57 : R) := by
  have hc : CharP (CurvePoly R) 109 := inferInstance
  simp only [leftQuadric, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg, quadric, cubic]
  apply sub_eq_zero.mp
  ring_nf <;> reduce_mod_char!

theorem left_cubic_value : value (R:=R) leftCubic = cubic .left (57 : R) 33 := by
  have hc : CharP (CurvePoly R) 109 := inferInstance
  simp only [leftCubic, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg, quadric, cubic]
  apply sub_eq_zero.mp
  ring_nf <;> reduce_mod_char!

theorem left_column_0 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,0,0,10,0)) = value leftNormal0 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,0,0,10,0)) = value leftInput0 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput0, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput0 leftNormal0 leftQ0 leftH0
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_1 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,0,3,7,0)) = value leftNormal1 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,0,3,7,0)) = value leftInput1 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput1, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput1 leftNormal1 leftQ1 leftH1
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_2 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,0,6,4,0)) = value leftNormal2 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,0,6,4,0)) = value leftInput2 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput2, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput2 leftNormal2 leftQ2 leftH2
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_3 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,0,9,1,0)) = value leftNormal3 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,0,9,1,0)) = value leftInput3 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput3, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput3 leftNormal3 leftQ3 leftH3
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_4 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,1,1,8,0)) = value leftNormal4 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,1,1,8,0)) = value leftInput4 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput4, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput4 leftNormal4 leftQ4 leftH4
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_5 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,1,4,5,0)) = value leftNormal5 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,1,4,5,0)) = value leftInput5 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput5, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput5 leftNormal5 leftQ5 leftH5
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_6 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,1,7,2,0)) = value leftNormal6 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,1,7,2,0)) = value leftInput6 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput6, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput6 leftNormal6 leftQ6 leftH6
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_7 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,2,2,6,0)) = value leftNormal7 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,2,2,6,0)) = value leftInput7 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput7, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput7 leftNormal7 leftQ7 leftH7
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_8 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,2,5,3,0)) = value leftNormal8 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,2,5,3,0)) = value leftInput8 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput8, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput8 leftNormal8 leftQ8 leftH8
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_9 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,2,8,0,0)) = value leftNormal9 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,2,8,0,0)) = value leftInput9 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput9, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput9 leftNormal9 leftQ9 leftH9
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_10 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,3,0,7,0)) = value leftNormal10 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,3,0,7,0)) = value leftInput10 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput10, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput10 leftNormal10 leftQ10 leftH10
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_11 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,3,3,4,0)) = value leftNormal11 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,3,3,4,0)) = value leftInput11 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput11, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput11 leftNormal11 leftQ11 leftH11
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_12 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,3,6,1,0)) = value leftNormal12 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,3,6,1,0)) = value leftInput12 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput12, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput12 leftNormal12 leftQ12 leftH12
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_13 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,4,1,5,0)) = value leftNormal13 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,4,1,5,0)) = value leftInput13 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput13, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput13 leftNormal13 leftQ13 leftH13
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_14 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,4,4,2,0)) = value leftNormal14 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,4,4,2,0)) = value leftInput14 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput14, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput14 leftNormal14 leftQ14 leftH14
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_15 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,5,2,3,0)) = value leftNormal15 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,5,2,3,0)) = value leftInput15 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput15, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput15 leftNormal15 leftQ15 leftH15
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_16 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,5,5,0,0)) = value leftNormal16 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,5,5,0,0)) = value leftInput16 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput16, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput16 leftNormal16 leftQ16 leftH16
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_17 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,6,0,4,0)) = value leftNormal17 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,6,0,4,0)) = value leftInput17 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput17, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput17 leftNormal17 leftQ17 leftH17
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_18 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,6,3,1,0)) = value leftNormal18 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,6,3,1,0)) = value leftInput18 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput18, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput18 leftNormal18 leftQ18 leftH18
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_19 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,7,1,2,0)) = value leftNormal19 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,7,1,2,0)) = value leftInput19 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput19, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput19 leftNormal19 leftQ19 leftH19
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_20 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,8,2,0,0)) = value leftNormal20 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,8,2,0,0)) = value leftInput20 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput20, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput20 leftNormal20 leftQ20 leftH20
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_21 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,9,0,1,0)) = value leftNormal21 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,9,0,1,0)) = value leftInput21 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput21, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput21 leftNormal21 leftQ21 leftH21
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_22 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,0,0,8,1)) = value leftNormal22 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,0,0,8,1)) = value leftInput22 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput22, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput22 leftNormal22 leftQ22 leftH22
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_23 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,0,3,5,1)) = value leftNormal23 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,0,3,5,1)) = value leftInput23 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput23, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput23 leftNormal23 leftQ23 leftH23
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_24 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,0,6,2,1)) = value leftNormal24 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,0,6,2,1)) = value leftInput24 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput24, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput24 leftNormal24 leftQ24 leftH24
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_25 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,1,1,6,1)) = value leftNormal25 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,1,1,6,1)) = value leftInput25 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput25, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput25 leftNormal25 leftQ25 leftH25
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_26 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,1,4,3,1)) = value leftNormal26 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,1,4,3,1)) = value leftInput26 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput26, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput26 leftNormal26 leftQ26 leftH26
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_27 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,1,7,0,1)) = value leftNormal27 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,1,7,0,1)) = value leftInput27 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput27, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput27 leftNormal27 leftQ27 leftH27
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

end
end CycleQ2CurveRestrictionModularChecks
end

/- Component: continuation_3/CurveRestrictionModularLeft.lean -/
section

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSimpArgs false

namespace CycleQ2CurveRestrictionModularChecks

open MvPolynomial CycleQ2CurveRestriction CycleQ2SparseModularPolynomial

open CycleQ2CurveRestrictionReflection CycleQ2CurveRestrictionMatrixCheck

open CycleQ2CurveRestrictionModularData

noncomputable section

variable {R : Type*} [CommRing R] [CharP R 109]

theorem left_column_28 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,2,2,4,1)) = value leftNormal28 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,2,2,4,1)) = value leftInput28 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput28, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput28 leftNormal28 leftQ28 leftH28
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_29 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,2,5,1,1)) = value leftNormal29 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,2,5,1,1)) = value leftInput29 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput29, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput29 leftNormal29 leftQ29 leftH29
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_30 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,3,0,5,1)) = value leftNormal30 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,3,0,5,1)) = value leftInput30 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput30, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput30 leftNormal30 leftQ30 leftH30
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_31 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,3,3,2,1)) = value leftNormal31 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,3,3,2,1)) = value leftInput31 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput31, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput31 leftNormal31 leftQ31 leftH31
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_32 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,4,1,3,1)) = value leftNormal32 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,4,1,3,1)) = value leftInput32 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput32, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput32 leftNormal32 leftQ32 leftH32
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_33 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,4,4,0,1)) = value leftNormal33 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,4,4,0,1)) = value leftInput33 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput33, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput33 leftNormal33 leftQ33 leftH33
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_34 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,5,2,1,1)) = value leftNormal34 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,5,2,1,1)) = value leftInput34 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput34, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput34 leftNormal34 leftQ34 leftH34
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_35 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,6,0,2,1)) = value leftNormal35 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,6,0,2,1)) = value leftInput35 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput35, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput35 leftNormal35 leftQ35 leftH35
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_36 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,7,1,0,1)) = value leftNormal36 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,7,1,0,1)) = value leftInput36 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput36, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput36 leftNormal36 leftQ36 leftH36
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_37 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,0,0,6,2)) = value leftNormal37 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,0,0,6,2)) = value leftInput37 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput37, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput37 leftNormal37 leftQ37 leftH37
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_38 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,0,3,3,2)) = value leftNormal38 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,0,3,3,2)) = value leftInput38 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput38, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput38 leftNormal38 leftQ38 leftH38
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_39 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,0,6,0,2)) = value leftNormal39 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,0,6,0,2)) = value leftInput39 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput39, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput39 leftNormal39 leftQ39 leftH39
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_40 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,1,1,4,2)) = value leftNormal40 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,1,1,4,2)) = value leftInput40 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput40, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput40 leftNormal40 leftQ40 leftH40
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_41 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,1,4,1,2)) = value leftNormal41 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,1,4,1,2)) = value leftInput41 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput41, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput41 leftNormal41 leftQ41 leftH41
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_42 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,2,2,2,2)) = value leftNormal42 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,2,2,2,2)) = value leftInput42 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput42, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput42 leftNormal42 leftQ42 leftH42
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_43 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,3,3,0,2)) = value leftNormal43 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,3,3,0,2)) = value leftInput43 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput43, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput43 leftNormal43 leftQ43 leftH43
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_44 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (0,4,1,1,2)) = value leftNormal44 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (0,4,1,1,2)) = value leftInput44 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput44, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput44 leftNormal44 leftQ44 leftH44
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_45 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (1,0,1,8,0)) = value leftNormal45 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (1,0,1,8,0)) = value leftInput45 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput45, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput45 leftNormal45 leftQ45 leftH45
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_46 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (1,0,4,5,0)) = value leftNormal46 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (1,0,4,5,0)) = value leftInput46 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput46, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput46 leftNormal46 leftQ46 leftH46
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_47 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (1,0,7,2,0)) = value leftNormal47 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (1,0,7,2,0)) = value leftInput47 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput47, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput47 leftNormal47 leftQ47 leftH47
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_48 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (1,1,2,6,0)) = value leftNormal48 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (1,1,2,6,0)) = value leftInput48 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput48, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput48 leftNormal48 leftQ48 leftH48
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_49 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (1,1,5,3,0)) = value leftNormal49 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (1,1,5,3,0)) = value leftInput49 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput49, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput49 leftNormal49 leftQ49 leftH49
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_50 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (1,1,8,0,0)) = value leftNormal50 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (1,1,8,0,0)) = value leftInput50 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput50, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput50 leftNormal50 leftQ50 leftH50
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_51 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (1,2,0,7,0)) = value leftNormal51 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (1,2,0,7,0)) = value leftInput51 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput51, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput51 leftNormal51 leftQ51 leftH51
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_52 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (1,2,3,4,0)) = value leftNormal52 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (1,2,3,4,0)) = value leftInput52 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput52, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput52 leftNormal52 leftQ52 leftH52
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_53 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (1,3,1,5,0)) = value leftNormal53 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (1,3,1,5,0)) = value leftInput53 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput53, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput53 leftNormal53 leftQ53 leftH53
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_54 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (1,5,0,4,0)) = value leftNormal54 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (1,5,0,4,0)) = value leftInput54 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput54, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput54 leftNormal54 leftQ54 leftH54
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_55 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (1,6,1,2,0)) = value leftNormal55 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (1,6,1,2,0)) = value leftInput55 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput55, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput55 leftNormal55 leftQ55 leftH55
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_column_56 [Nontrivial R] :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (1,0,1,6,1)) = value leftNormal56 := by
  have hinput : substitution .left (57 : R) (sourceMonomial (1,0,1,6,1)) = value leftInput56 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, leftInput56, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .left 57 33 10 leftInput56 leftNormal56 leftQ56 leftH56
    leftQuadric leftCubic left_quadric_value left_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem left_columns [Nontrivial R] (j : Fin 57) :
    restrictionNormal .left (57 : R) 33 (sourceMonomial (leftSources j)) = value (leftNormals j) := by
  fin_cases j
  · exact left_column_0
  · exact left_column_1
  · exact left_column_2
  · exact left_column_3
  · exact left_column_4
  · exact left_column_5
  · exact left_column_6
  · exact left_column_7
  · exact left_column_8
  · exact left_column_9
  · exact left_column_10
  · exact left_column_11
  · exact left_column_12
  · exact left_column_13
  · exact left_column_14
  · exact left_column_15
  · exact left_column_16
  · exact left_column_17
  · exact left_column_18
  · exact left_column_19
  · exact left_column_20
  · exact left_column_21
  · exact left_column_22
  · exact left_column_23
  · exact left_column_24
  · exact left_column_25
  · exact left_column_26
  · exact left_column_27
  · exact left_column_28
  · exact left_column_29
  · exact left_column_30
  · exact left_column_31
  · exact left_column_32
  · exact left_column_33
  · exact left_column_34
  · exact left_column_35
  · exact left_column_36
  · exact left_column_37
  · exact left_column_38
  · exact left_column_39
  · exact left_column_40
  · exact left_column_41
  · exact left_column_42
  · exact left_column_43
  · exact left_column_44
  · exact left_column_45
  · exact left_column_46
  · exact left_column_47
  · exact left_column_48
  · exact left_column_49
  · exact left_column_50
  · exact left_column_51
  · exact left_column_52
  · exact left_column_53
  · exact left_column_54
  · exact left_column_55
  · exact left_column_56

end
end CycleQ2CurveRestrictionModularChecks
end

end

/-! # The coefficient matrix and inverse checks for the left restriction minor -/

/- Component: continuation_3/CurveRestrictionModularLeft.lean -/
section

set_option linter.unusedSimpArgs false

namespace CycleQ2CurveRestrictionModularChecks

open MvPolynomial CycleQ2CurveRestriction CycleQ2SparseModularPolynomial

open CycleQ2CurveRestrictionReflection CycleQ2CurveRestrictionMatrixCheck

open CycleQ2CurveRestrictionModularData

noncomputable section

variable {R : Type*} [CommRing R] [CharP R 109]

theorem left_coefficient_table (i j : Fin 57) :
    coefficient (leftRows i) (leftNormals j) = (leftMinorRows i).getD j.val 0 := by
  revert j
  fin_cases i <;> decide +kernel

theorem left_matrix_coefficients [Nontrivial R] (i j : Fin 57) :
    matrixCoefficient .left (57 : R) 33 (leftRows i) (leftSources j) =
      ((leftMinorRows i).getD j.val 0 : R) := by
  rw [matrixCoefficient,left_columns,value_coefficient,left_coefficient_table]

theorem left_inverse_checks (i j : Fin 57) :
    dotMod (leftMinorRows i) (leftInverseColumns j) = if i=j then 1 else 0 := by
  revert j
  fin_cases i <;> decide +kernel

theorem left_minor_det_ne_zero [Nontrivial R] :
    Matrix.det (fun i j : Fin 57 => matrixCoefficient .left (57 : R) 33 (leftRows i) (leftSources j)) ≠ 0 := by
  have hm : (fun i j : Fin 57 => matrixCoefficient .left (57 : R) 33 (leftRows i) (leftSources j)) =
      matrixOfRows leftMinorRows := by ext i j; exact left_matrix_coefficients i j
  rw [hm]
  apply determinant_ne_zero_of_dot_checks leftMinorRows leftInverseColumns
  · decide +kernel
  · decide +kernel
  · exact left_inverse_checks

end

end CycleQ2CurveRestrictionModularChecks

end

/- End of continuation partition. -/
