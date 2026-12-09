import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Original weighted chart substitution and determinant, isolated for checking. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2LiteralThreefoldResidueCoordinates
open Module
variable {R : Type*} [CommRing R]

/-- The target chart values expressed in the source chart. -/
def linearValues (i : Fin 4) (x : Option (Fin 3) → R) : Fin 4 → R :=
  Fin.insertNth i 1 (fun a => x (some a))

def changedCoordinate (i j : Fin 4) (x : Option (Fin 3) → R) (t : R) :
    Option (Fin 3) → R
  | none => x none * t ^ 2
  | some a => Fin.insertNth (α := fun _ => R) i 1 (fun h => x (some h)) (j.succAbove a) * t

def linearDirections (i : Fin 4) : Fin 4 → Fin 4 → R :=
  Fin.insertNth i 0 (fun a => Pi.basisFun R (Fin 4) a.succ)

def jacobianColumns (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → R) (t : R) :
    Fin 4 → Fin 4 → R :=
  let b := Pi.basisFun R (Fin 4)
  let j := i.succAbove k
  Fin.cons (t^2 • b 0 - (2*x none*t^3) • b k.succ)
    (fun a => t • linearDirections i (j.succAbove a) -
      (linearValues i x (j.succAbove a)*t^2) • b k.succ)

private theorem det_first_row (m : Matrix (Fin 4) (Fin 4) R)
    (hz : ∀ n : Fin 3, m 0 n.succ = 0) :
    m.det = m 0 0 * (m.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, hz, Matrix.det_fin_three]

private theorem zero_first_row (i : Fin 4) (k n : Fin 3) (x : Option (Fin 3) → R) (t : R) :
    ((Pi.basisFun R (Fin 4)).toMatrix (jacobianColumns i k x t)) 0 n.succ = 0 := by
  have hd (a : Fin 4) : linearDirections (R := R) i a 0 = 0 := by
    obtain rfl | ⟨b, rfl⟩ := i.eq_self_or_eq_succAbove a
    · simp [linearDirections]
    · simp [linearDirections, Pi.basisFun_apply]
  simp [Module.Basis.toMatrix_apply, jacobianColumns, hd, Pi.basisFun_apply]

private theorem first_entry (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → R) (t : R) :
    ((Pi.basisFun R (Fin 4)).toMatrix (jacobianColumns i k x t)) 0 0 = t^2 := by
  simp [Module.Basis.toMatrix_apply, jacobianColumns, Pi.basisFun_apply]

private theorem direction_entry (i h : Fin 4) (r : Fin 3) :
    linearDirections (R := R) i h r.succ = if h = i.succAbove r then 1 else 0 := by
  obtain rfl | ⟨a, rfl⟩ := i.eq_self_or_eq_succAbove h
  · simp [linearDirections, Fin.ne_succAbove]
  · simp [linearDirections, Pi.basisFun_apply, Pi.single_apply, eq_comm]

private theorem minor_entry (i : Fin 4) (k r c : Fin 3) (x : Option (Fin 3) → R) (t : R) :
    ((Pi.basisFun R (Fin 4)).toMatrix (jacobianColumns i k x t)) r.succ c.succ =
      (if (i.succAbove k).succAbove c = i.succAbove r then t else 0) -
      (if r = k then (if (i.succAbove k).succAbove c = i then 1
                      else linearValues i x ((i.succAbove k).succAbove c)) * t^2 else 0) := by
  rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  simp only [jacobianColumns, Fin.cons_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    direction_entry, Pi.basisFun_apply, Pi.single_apply, Fin.succ_inj]
  split_ifs <;> simp_all [linearValues]

theorem jacobianColumns_det (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → R) (t : R) :
    ((Pi.basisFun R (Fin 4)).toMatrix (jacobianColumns i k x t)).det =
      (-1 : R)^(i.val+(i.succAbove k).val)*t^6 := by
  rw [det_first_row _ (zero_first_row i k · x t), first_entry, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, minor_entry]
  fin_cases i <;> fin_cases k <;>
    simp (disch := decide) only [ite_eq_left, ite_eq_right, zero_mul, mul_zero, sub_zero, zero_sub,
      add_zero, zero_add, one_mul] <;>
    simp (disch := decide) only [Fin.succAbove, ite_eq_left, ite_eq_right, Fin.val_castSucc, Fin.val_succ] <;> ring


end CycleQ2LiteralThreefoldResidueCoordinates
#print axioms CycleQ2LiteralThreefoldResidueCoordinates.jacobianColumns_det
