import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-! Contraction of an ambient two-form by a derivation along a ring map. -/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralAbelJacobiContraction

open scoped TensorProduct

section Contraction

variable {P A : Type*} [CommRing P] [CommRing A] [Algebra ℂ P] [Algebra ℂ A]
    [Algebra P A] [IsScalarTower ℂ P A]

local notation "ΩP" => KaehlerDifferential ℂ P
local notation "ΩA" => KaehlerDifferential ℂ A

/-- Inserting the vector in the first slot and restricting the second slot to the curve. -/
def contractRestrict (v : Derivation ℂ P A) : (⋀[P]^2 ΩP) →ₗ[P] ΩA :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun m => v.liftKaehlerDifferential (m 0) • KaehlerDifferential.map ℂ ℂ P A (m 1) -
          v.liftKaehlerDifferential (m 1) • KaehlerDifferential.map ℂ ℂ P A (m 0)
      map_update_add' := by
        intro _ m i x y
        fin_cases i <;> simp [Function.update, add_smul, smul_add] <;> abel
      map_update_smul' := by
        intro _ m i r x
        fin_cases i <;> simp [Function.update, smul_sub, smul_assoc, smul_comm (v.liftKaehlerDifferential _) (_ : P)]
      map_eq_zero_of_eq' := by
        intro m i j he hne
        fin_cases i <;> fin_cases j <;> simp_all }

theorem contractRestrict_wedge (v : Derivation ℂ P A) (α β : ΩP) :
    contractRestrict v (exteriorPower.ιMulti P 2 ![α, β]) =
      v.liftKaehlerDifferential α • KaehlerDifferential.map ℂ ℂ P A β -
        v.liftKaehlerDifferential β • KaehlerDifferential.map ℂ ℂ P A α := by
  rw [contractRestrict, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem contractRestrict_conormal (v : Derivation ℂ P A) (h : P)
    (hh : algebraMap P A h = 0) (β : ΩP) :
    contractRestrict v (exteriorPower.ιMulti P 2 ![KaehlerDifferential.D ℂ P h, β]) =
      v h • KaehlerDifferential.map ℂ ℂ P A β := by
  rw [contractRestrict_wedge, Derivation.liftKaehlerDifferential_comp_D,
    KaehlerDifferential.map_D, hh, map_zero, smul_zero, sub_zero]

end Contraction
end CycleQ2LiteralAbelJacobiContraction
