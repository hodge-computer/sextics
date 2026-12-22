import Proposal.Lift
import Proposal.Packed
import Mathlib.Tactic.FinCases

/-! Check one variable at a time to bound the memory used by kernel reduction. -/

noncomputable section
namespace Contact

private theorem direction : packing.Certifies (along First Second Third) (rhs Den) := by
  constructor
  case eval => exact direction_value
  case leftDeg => intro i; fin_cases i <;> decide +kernel
  case rightDeg => intro i; fin_cases i <;> decide +kernel
  all_goals decide +kernel

private theorem cancellation : packing.Certifies (defect Den First Second Third) (.num 0) := by
  constructor
  case eval => exact cancellation_value
  case leftDeg => intro i; fin_cases i <;> decide +kernel
  case rightDeg => intro i; fin_cases i <;> decide +kernel
  all_goals decide +kernel

def witness : Data where
  D := Den
  X := First
  Y := Second
  Z := Third
  hD := by decide +kernel
  hX := by decide +kernel
  hY := by decide +kernel
  hZ := by decide +kernel
  hp := by decide +kernel
  dir := direction
  div := cancellation

end Contact
