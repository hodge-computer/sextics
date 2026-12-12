import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic

/-!
# Highest-slot power-basis coefficient calculation

This Mathlib-only module has passed Lean 4.36.0 elaboration and independent
leanchecker replay. Its three printed principal declarations use only
propext, Classical.choice, and Quot.sound.

The functional is explicitly b.coord 2, and the only structural hypothesis
is that the given basis is 1,w,w². This is the identical coefficient and
power-basis condition used by the native localized cubic. The actual native
binding remains in CubicHighestSlotSeparation.lean and is checked separately.
No cubic root relation, separability, or abstract nondegeneracy is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2CubicHighestSlotSeparation

open Module

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (b : Basis (Fin 3) A B) (w : B) (hw : ∀ j, b j = w^j.val)

/-- The actual second basis coordinate; no trace functional is postulated. -/
def coefficientTwo : B →ₗ[A] A := b.coord 2

/-- The literal three-term power expansion. -/
def powerNormal (a : Fin 3 → A) : B :=
  algebraMap A B (a 0) + algebraMap A B (a 1) * w +
    algebraMap A B (a 2) * w^2

include hw

theorem powerNormal_sum (a : Fin 3 → A) :
    powerNormal w a = ∑ j, a j • b j := by
  simp only [powerNormal, Fin.sum_univ_three, hw, Algebra.smul_def,
    pow_zero, pow_one, mul_one, Fin.val_zero, Fin.val_one,
    show (2 : Fin 3).val = 2 from rfl]

theorem powerNormal_repr (x : B) :
    powerNormal w (fun j => b.repr x j) = x := by
  rw [powerNormal_sum b w hw]
  exact b.sum_repr x

theorem repr_powerNormal (a : Fin 3 → A) (j : Fin 3) :
    b.repr (powerNormal w a) j = a j := by
  classical
  rw [powerNormal_sum b w hw]
  simp [map_sum, map_smul, Basis.repr_self, Finsupp.single_apply]

theorem coefficientTwo_powerNormal (a : Fin 3 → A) :
    coefficientTwo b (powerNormal w a) = a 2 :=
  repr_powerNormal b w hw a 2

theorem coefficientTwo_root : coefficientTwo b w = 0 := by
  have ht := coefficientTwo_powerNormal b w hw ![0,1,0]
  simpa [powerNormal] using ht

theorem coefficientTwo_square : coefficientTwo b (w^2) = 1 := by
  have ht := coefficientTwo_powerNormal b w hw ![0,0,1]
  simpa [powerNormal] using ht

/-- A triangular coefficient calculation; unlike a full dual-basis formula,
this does not use the cubic root relation at all. -/
theorem top_complementaryPower_normal (a : Fin 3 → A) (j : Fin 3)
    (ha : ∀ i : Fin 3, j.val < i.val → a i = 0) :
    coefficientTwo b (w^(2 - j.val) * powerNormal w a) = a j := by
  fin_cases j
  · have h1 := ha 1 (by decide)
    have h2 := ha 2 (by decide)
    have hm : w^2 * powerNormal w a = a 0 • w^2 := by
      simp [powerNormal, h1, h2, Algebra.smul_def, mul_comm]
    change coefficientTwo b (w^2 * powerNormal w a) = a 0
    rw [hm, map_smul, coefficientTwo_square b w hw]
    simp
  · have h2 := ha 2 (by decide)
    have hm : w * powerNormal w a = a 0 • w + a 1 • w^2 := by
      simp only [powerNormal, h2, map_zero, zero_mul, add_zero, Algebra.smul_def]
      ring
    change coefficientTwo b (w^1 * powerNormal w a) = a 1
    rw [pow_one, hm, map_add, map_smul, map_smul,
      coefficientTwo_root b w hw, coefficientTwo_square b w hw]
    simp
  · change coefficientTwo b (w^0 * powerNormal w a) = a 2
    rw [pow_zero, one_mul, coefficientTwo_powerNormal b w hw]

theorem top_complementaryPower (x : B) (j : Fin 3)
    (hx : ∀ i : Fin 3, j.val < i.val → b.repr x i = 0) :
    coefficientTwo b (w^(2 - j.val) * x) = b.repr x j := by
  conv_lhs => rw [← powerNormal_repr b w hw x]
  exact top_complementaryPower_normal b w hw (fun i => b.repr x i) j hx

theorem top_scalar_complementaryPower (a : A) (x : B) (j : Fin 3)
    (hx : ∀ i : Fin 3, j.val < i.val → b.repr x i = 0) :
    coefficientTwo b ((algebraMap A B a * w^(2 - j.val)) * x) = a * b.repr x j := by
  rw [mul_assoc]
  rw [← Algebra.smul_def, map_smul, top_complementaryPower b w hw x j hx]
  rfl

omit hw in
theorem highest_nonzero_slot (x : B) (hx : x ≠ 0) :
    ∃ j : Fin 3, b.repr x j ≠ 0 ∧
      ∀ i : Fin 3, j.val < i.val → b.repr x i = 0 := by
  by_cases h2 : b.repr x 2 = 0
  · by_cases h1 : b.repr x 1 = 0
    · have h0 : b.repr x 0 ≠ 0 := by
        intro h0
        apply hx
        apply b.repr.injective
        ext i
        fin_cases i <;> simp [h0, h1, h2]
      refine ⟨0, h0, ?_⟩
      intro i hi
      fin_cases i
      · change (0 : ℕ) < 0 at hi
        omega
      · exact h1
      · exact h2
    · refine ⟨1, h1, ?_⟩
      intro i hi
      fin_cases i
      · change (1 : ℕ) < 0 at hi
        omega
      · change (1 : ℕ) < 1 at hi
        omega
      · exact h2
  · refine ⟨2, h2, ?_⟩
    intro i hi
    have := i.isLt
    change 2 < i.val at hi
    omega

theorem exists_complementaryPower_detects (x : B) (hx : x ≠ 0) :
    ∃ j : Fin 3, coefficientTwo b (w^(2 - j.val) * x) ≠ 0 := by
  obtain ⟨j, hj, hupper⟩ := highest_nonzero_slot b x hx
  refine ⟨j, ?_⟩
  rw [top_complementaryPower b w hw x j hupper]
  exact hj

end CycleQ2CubicHighestSlotSeparation

#print axioms CycleQ2CubicHighestSlotSeparation.top_complementaryPower
#print axioms CycleQ2CubicHighestSlotSeparation.top_scalar_complementaryPower
#print axioms CycleQ2CubicHighestSlotSeparation.exists_complementaryPower_detects
