import Proposal.NormalizedCertificateAssembly
import Proposal.CurveRestrictionModularMatrix

/-!
# Right inverse for the curve restriction

The modular checks prove that the chosen restriction minor is invertible.
-/

set_option Elab.async false

/- Component: continuation_3/CurveRestrictionModularRight.lean -/
section
set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option Elab.async false

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSimpArgs false

namespace CycleQ2CurveRestrictionModularChecks

open MvPolynomial CycleQ2CurveRestriction CycleQ2SparseModularPolynomial

open CycleQ2CurveRestrictionReflection CycleQ2CurveRestrictionMatrixCheck

open CycleQ2CurveRestrictionModularData

noncomputable section

variable {R : Type*} [CommRing R] [CharP R 109]

theorem right_quadric_value : value (R:=R) rightQuadric = quadric .right (57 : R) := by
  have hc : CharP (CurvePoly R) 109 := inferInstance
  simp only [rightQuadric, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg, quadric, cubic]
  apply sub_eq_zero.mp
  ring_nf <;> reduce_mod_char!

theorem right_cubic_value : value (R:=R) rightCubic = cubic .right (57 : R) 33 := by
  have hc : CharP (CurvePoly R) 109 := inferInstance
  simp only [rightCubic, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg, quadric, cubic]
  apply sub_eq_zero.mp
  ring_nf <;> reduce_mod_char!

theorem right_column_0 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,0,1,7,0)) = value rightNormal0 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,0,1,7,0)) = value rightInput0 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput0, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput0 rightNormal0 rightQ0 rightH0
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_1 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,0,4,4,0)) = value rightNormal1 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,0,4,4,0)) = value rightInput1 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput1, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput1 rightNormal1 rightQ1 rightH1
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_2 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,0,7,1,0)) = value rightNormal2 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,0,7,1,0)) = value rightInput2 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput2, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput2 rightNormal2 rightQ2 rightH2
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_3 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,1,2,5,0)) = value rightNormal3 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,1,2,5,0)) = value rightInput3 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput3, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput3 rightNormal3 rightQ3 rightH3
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_4 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,1,5,2,0)) = value rightNormal4 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,1,5,2,0)) = value rightInput4 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput4, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput4 rightNormal4 rightQ4 rightH4
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_5 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,2,0,6,0)) = value rightNormal5 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,2,0,6,0)) = value rightInput5 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput5, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput5 rightNormal5 rightQ5 rightH5
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_6 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,2,3,3,0)) = value rightNormal6 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,2,3,3,0)) = value rightInput6 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput6, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput6 rightNormal6 rightQ6 rightH6
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_7 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,2,6,0,0)) = value rightNormal7 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,2,6,0,0)) = value rightInput7 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput7, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput7 rightNormal7 rightQ7 rightH7
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_8 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,3,1,4,0)) = value rightNormal8 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,3,1,4,0)) = value rightInput8 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput8, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput8 rightNormal8 rightQ8 rightH8
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_9 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,3,4,1,0)) = value rightNormal9 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,3,4,1,0)) = value rightInput9 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput9, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput9 rightNormal9 rightQ9 rightH9
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_10 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,4,2,2,0)) = value rightNormal10 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,4,2,2,0)) = value rightInput10 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput10, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput10 rightNormal10 rightQ10 rightH10
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_11 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,5,0,3,0)) = value rightNormal11 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,5,0,3,0)) = value rightInput11 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput11, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput11 rightNormal11 rightQ11 rightH11
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_12 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,5,3,0,0)) = value rightNormal12 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,5,3,0,0)) = value rightInput12 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput12, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput12 rightNormal12 rightQ12 rightH12
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_13 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,6,1,1,0)) = value rightNormal13 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,6,1,1,0)) = value rightInput13 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput13, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput13 rightNormal13 rightQ13 rightH13
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_14 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,8,0,0,0)) = value rightNormal14 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,8,0,0,0)) = value rightInput14 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput14, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput14 rightNormal14 rightQ14 rightH14
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_15 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,0,1,5,1)) = value rightNormal15 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,0,1,5,1)) = value rightInput15 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput15, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput15 rightNormal15 rightQ15 rightH15
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_16 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,0,4,2,1)) = value rightNormal16 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,0,4,2,1)) = value rightInput16 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput16, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput16 rightNormal16 rightQ16 rightH16
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_17 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,1,2,3,1)) = value rightNormal17 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,1,2,3,1)) = value rightInput17 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput17, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput17 rightNormal17 rightQ17 rightH17
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_18 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,1,5,0,1)) = value rightNormal18 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,1,5,0,1)) = value rightInput18 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput18, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput18 rightNormal18 rightQ18 rightH18
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_19 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,2,0,4,1)) = value rightNormal19 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,2,0,4,1)) = value rightInput19 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput19, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput19 rightNormal19 rightQ19 rightH19
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_20 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,2,3,1,1)) = value rightNormal20 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,2,3,1,1)) = value rightInput20 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput20, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput20 rightNormal20 rightQ20 rightH20
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_21 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,3,1,2,1)) = value rightNormal21 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,3,1,2,1)) = value rightInput21 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput21, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput21 rightNormal21 rightQ21 rightH21
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_22 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,4,2,0,1)) = value rightNormal22 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,4,2,0,1)) = value rightInput22 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput22, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput22 rightNormal22 rightQ22 rightH22
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_23 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,5,0,1,1)) = value rightNormal23 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,5,0,1,1)) = value rightInput23 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput23, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput23 rightNormal23 rightQ23 rightH23
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_24 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,0,1,3,2)) = value rightNormal24 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,0,1,3,2)) = value rightInput24 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput24, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput24 rightNormal24 rightQ24 rightH24
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_25 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,0,4,0,2)) = value rightNormal25 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,0,4,0,2)) = value rightInput25 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput25, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput25 rightNormal25 rightQ25 rightH25
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_26 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,1,2,1,2)) = value rightNormal26 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,1,2,1,2)) = value rightInput26 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput26, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput26 rightNormal26 rightQ26 rightH26
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_27 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,2,0,2,2)) = value rightNormal27 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,2,0,2,2)) = value rightInput27 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput27, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput27 rightNormal27 rightQ27 rightH27
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_28 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (0,3,1,0,2)) = value rightNormal28 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (0,3,1,0,2)) = value rightInput28 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput28, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput28 rightNormal28 rightQ28 rightH28
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_29 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,0,2,5,0)) = value rightNormal29 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,0,2,5,0)) = value rightInput29 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput29, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput29 rightNormal29 rightQ29 rightH29
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_30 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,0,5,2,0)) = value rightNormal30 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,0,5,2,0)) = value rightInput30 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput30, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput30 rightNormal30 rightQ30 rightH30
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_31 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,1,0,6,0)) = value rightNormal31 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,1,0,6,0)) = value rightInput31 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput31, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput31 rightNormal31 rightQ31 rightH31
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_32 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,1,3,3,0)) = value rightNormal32 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,1,3,3,0)) = value rightInput32 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput32, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput32 rightNormal32 rightQ32 rightH32
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_33 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,1,6,0,0)) = value rightNormal33 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,1,6,0,0)) = value rightInput33 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput33, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput33 rightNormal33 rightQ33 rightH33
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_34 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,2,1,4,0)) = value rightNormal34 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,2,1,4,0)) = value rightInput34 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput34, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput34 rightNormal34 rightQ34 rightH34
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_35 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,2,4,1,0)) = value rightNormal35 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,2,4,1,0)) = value rightInput35 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput35, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput35 rightNormal35 rightQ35 rightH35
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_36 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,3,2,2,0)) = value rightNormal36 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,3,2,2,0)) = value rightInput36 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput36, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput36 rightNormal36 rightQ36 rightH36
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_37 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,4,0,3,0)) = value rightNormal37 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,4,0,3,0)) = value rightInput37 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput37, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput37 rightNormal37 rightQ37 rightH37
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_38 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,4,3,0,0)) = value rightNormal38 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,4,3,0,0)) = value rightInput38 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput38, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput38 rightNormal38 rightQ38 rightH38
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_39 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,5,1,1,0)) = value rightNormal39 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,5,1,1,0)) = value rightInput39 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput39, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput39 rightNormal39 rightQ39 rightH39
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_40 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,7,0,0,0)) = value rightNormal40 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,7,0,0,0)) = value rightInput40 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput40, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput40 rightNormal40 rightQ40 rightH40
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_41 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,0,2,3,1)) = value rightNormal41 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,0,2,3,1)) = value rightInput41 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput41, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput41 rightNormal41 rightQ41 rightH41
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_42 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,0,5,0,1)) = value rightNormal42 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,0,5,0,1)) = value rightInput42 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput42, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput42 rightNormal42 rightQ42 rightH42
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_43 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (1,1,0,2,2)) = value rightNormal43 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (1,1,0,2,2)) = value rightInput43 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput43, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput43 rightNormal43 rightQ43 rightH43
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_column_44 [Nontrivial R] :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (2,0,0,6,0)) = value rightNormal44 := by
  have hinput : substitution .right (57 : R) (sourceMonomial (2,0,0,6,0)) = value rightInput44 := by
    have hc : CharP (CurvePoly R) 109 := inferInstance
    simp only [sourceMonomial, map_mul, map_pow, substitution_X, restrictionValues, rightInput44, value, CycleQ2SparseModularPolynomial.eval,
      CycleQ2SparseModularPolynomial.termValue, CycleQ2SparseModularPolynomial.monomial,
      curveVariables, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, pow_zero, pow_one, one_pow, mul_zero, mul_one, zero_mul, zero_add, add_zero,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_ofNat, map_zero, map_one, map_add, map_sub, map_mul, map_neg]
    apply sub_eq_zero.mp
    ring_nf <;> reduce_mod_char!
  rw [restrictionNormal_apply,hinput]
  exact checked_normal .right 57 33 8 rightInput44 rightNormal44 rightQ44 rightH44
    rightQuadric rightCubic right_quadric_value right_cubic_value
    (by decide +kernel) (by decide +kernel)

theorem right_columns [Nontrivial R] (j : Fin 45) :
    restrictionNormal .right (57 : R) 33 (sourceMonomial (rightSources j)) = value (rightNormals j) := by
  fin_cases j
  · exact right_column_0
  · exact right_column_1
  · exact right_column_2
  · exact right_column_3
  · exact right_column_4
  · exact right_column_5
  · exact right_column_6
  · exact right_column_7
  · exact right_column_8
  · exact right_column_9
  · exact right_column_10
  · exact right_column_11
  · exact right_column_12
  · exact right_column_13
  · exact right_column_14
  · exact right_column_15
  · exact right_column_16
  · exact right_column_17
  · exact right_column_18
  · exact right_column_19
  · exact right_column_20
  · exact right_column_21
  · exact right_column_22
  · exact right_column_23
  · exact right_column_24
  · exact right_column_25
  · exact right_column_26
  · exact right_column_27
  · exact right_column_28
  · exact right_column_29
  · exact right_column_30
  · exact right_column_31
  · exact right_column_32
  · exact right_column_33
  · exact right_column_34
  · exact right_column_35
  · exact right_column_36
  · exact right_column_37
  · exact right_column_38
  · exact right_column_39
  · exact right_column_40
  · exact right_column_41
  · exact right_column_42
  · exact right_column_43
  · exact right_column_44

theorem right_coefficient_table (i j : Fin 45) :
    coefficient (rightRows i) (rightNormals j) = (rightMinorRows i).getD j.val 0 := by
  revert j
  fin_cases i <;> decide +kernel

theorem right_matrix_coefficients [Nontrivial R] (i j : Fin 45) :
    matrixCoefficient .right (57 : R) 33 (rightRows i) (rightSources j) =
      ((rightMinorRows i).getD j.val 0 : R) := by
  rw [matrixCoefficient,right_columns,value_coefficient,right_coefficient_table]

theorem right_inverse_checks (i j : Fin 45) :
    dotMod (rightMinorRows i) (rightInverseColumns j) = if i=j then 1 else 0 := by
  revert j
  fin_cases i <;> decide +kernel

theorem right_minor_det_ne_zero [Nontrivial R] :
    Matrix.det (fun i j : Fin 45 => matrixCoefficient .right (57 : R) 33 (rightRows i) (rightSources j)) ≠ 0 := by
  have hm : (fun i j : Fin 45 => matrixCoefficient .right (57 : R) 33 (rightRows i) (rightSources j)) =
      matrixOfRows rightMinorRows := by ext i j; exact right_matrix_coefficients i j
  rw [hm]
  apply determinant_ne_zero_of_dot_checks rightMinorRows rightInverseColumns
  · decide +kernel
  · decide +kernel
  · exact right_inverse_checks

end

end CycleQ2CurveRestrictionModularChecks

#print axioms CycleQ2CurveRestrictionModularChecks.right_minor_det_ne_zero
end
