import Proposal.CurveRestrictionLeftColumns

/-! # The coefficient matrix and inverse checks for the left restriction minor -/

set_option Elab.async false

/- Component: continuation_3/CurveRestrictionModularLeft.lean -/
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

#print axioms CycleQ2CurveRestrictionModularChecks.left_minor_det_ne_zero
end

/- End of continuation partition. -/
