import Mathlib.Tactic

/-!
# A normalized ordered four-vertex top cocycle is determined by one value

CHECKED: Lean 4.36.0 elaboration and independent leanchecker replay passed.
This is a development check, separate from protected proposal acceptance.

This finite calculation retains all ordered tuples. The five-term cocycle
identity and vanishing on tuples with repeated vertices imply that the
value on (0,1,2,3) determines the entire cocycle. It will be applied only
after the actual Laurent support condition proves degeneracy vanishing.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2OrderedFourCocycleDetermination

variable {A : Type*} [AddCommGroup A]

/-- The genuine ordered cocycle relation, with signs +,-,+,-,+, controls
all 24 nondegenerate orderings. -/
theorem zero_of_closed_degenerate
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → A)
    (hc : ∀ a b c d e, f b c d e - f a c d e + f a b d e - f a b c e + f a b c d = 0)
    (hd : ∀ a b c d, ¬Function.Injective ![a,b,c,d] → f a b c d = 0)
    (hbase : f 0 1 2 3 = 0) : ∀ a b c d, f a b c d = 0 := by
  have h01 (a b c : Fin 4) : f a a b c = 0 := by
    apply hd
    intro hinj
    have he : (0 : Fin 4) = 1 := hinj (show ![a,a,b,c] 0 = ![a,a,b,c] 1 from rfl)
    exact (by decide : (0 : Fin 4) ≠ 1) he
  have h02 (a b c : Fin 4) : f a b a c = 0 := by
    apply hd
    intro hinj
    have he : (0 : Fin 4) = 2 := hinj (show ![a,b,a,c] 0 = ![a,b,a,c] 2 from rfl)
    exact (by decide : (0 : Fin 4) ≠ 2) he
  have h03 (a b c : Fin 4) : f a b c a = 0 := by
    apply hd
    intro hinj
    have he : (0 : Fin 4) = 3 := hinj (show ![a,b,c,a] 0 = ![a,b,c,a] 3 from rfl)
    exact (by decide : (0 : Fin 4) ≠ 3) he
  have h12 (a b c : Fin 4) : f a b b c = 0 := by
    apply hd
    intro hinj
    have he : (1 : Fin 4) = 2 := hinj (show ![a,b,b,c] 1 = ![a,b,b,c] 2 from rfl)
    exact (by decide : (1 : Fin 4) ≠ 2) he
  have h13 (a b c : Fin 4) : f a b c b = 0 := by
    apply hd
    intro hinj
    have he : (1 : Fin 4) = 3 := hinj (show ![a,b,c,b] 1 = ![a,b,c,b] 3 from rfl)
    exact (by decide : (1 : Fin 4) ≠ 3) he
  have h23 (a b c : Fin 4) : f a b c c = 0 := by
    apply hd
    intro hinj
    have he : (2 : Fin 4) = 3 := hinj (show ![a,b,c,c] 2 = ![a,b,c,c] 3 from rfl)
    exact (by decide : (2 : Fin 4) ≠ 3) he
  have swapFirst (a b c d : Fin 4) : f b a c d = -f a b c d := by
    have he := hc a b a c d
    rw [h01, h02, h02] at he
    simp only [sub_zero, add_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  have swapMiddle (a b c d : Fin 4) : f a c b d = -f a b c d := by
    have he := hc a b c b d
    rw [h02, h12, h13] at he
    apply eq_neg_of_add_eq_zero_left
    apply neg_eq_zero.mp
    simpa only [zero_sub, add_zero, zero_add, sub_eq_add_neg, neg_add] using he
  have swapLast (a b c d : Fin 4) : f a b d c = -f a b c d := by
    have he := hc a b c d c
    rw [h13, h13, h23] at he
    simp only [sub_zero, zero_add] at he
    exact eq_neg_of_add_eq_zero_left he
  have z0123 : f 0 1 2 3 = 0 := hbase
  have z1023 : f 1 0 2 3 = 0 := by
    rw [swapFirst 0 1 2 3, z0123, neg_zero]
  have z0213 : f 0 2 1 3 = 0 := by
    rw [swapMiddle 0 1 2 3, z0123, neg_zero]
  have z0132 : f 0 1 3 2 = 0 := by
    rw [swapLast 0 1 2 3, z0123, neg_zero]
  have z1203 : f 1 2 0 3 = 0 := by
    rw [swapMiddle 1 0 2 3, z1023, neg_zero]
  have z1032 : f 1 0 3 2 = 0 := by
    rw [swapLast 1 0 2 3, z1023, neg_zero]
  have z2013 : f 2 0 1 3 = 0 := by
    rw [swapFirst 0 2 1 3, z0213, neg_zero]
  have z0231 : f 0 2 3 1 = 0 := by
    rw [swapLast 0 2 1 3, z0213, neg_zero]
  have z0312 : f 0 3 1 2 = 0 := by
    rw [swapMiddle 0 1 3 2, z0132, neg_zero]
  have z2103 : f 2 1 0 3 = 0 := by
    rw [swapFirst 1 2 0 3, z1203, neg_zero]
  have z1230 : f 1 2 3 0 = 0 := by
    rw [swapLast 1 2 0 3, z1203, neg_zero]
  have z1302 : f 1 3 0 2 = 0 := by
    rw [swapMiddle 1 0 3 2, z1032, neg_zero]
  have z2031 : f 2 0 3 1 = 0 := by
    rw [swapLast 2 0 1 3, z2013, neg_zero]
  have z0321 : f 0 3 2 1 = 0 := by
    rw [swapMiddle 0 2 3 1, z0231, neg_zero]
  have z3012 : f 3 0 1 2 = 0 := by
    rw [swapFirst 0 3 1 2, z0312, neg_zero]
  have z2130 : f 2 1 3 0 = 0 := by
    rw [swapLast 2 1 0 3, z2103, neg_zero]
  have z1320 : f 1 3 2 0 = 0 := by
    rw [swapMiddle 1 2 3 0, z1230, neg_zero]
  have z3102 : f 3 1 0 2 = 0 := by
    rw [swapFirst 1 3 0 2, z1302, neg_zero]
  have z2301 : f 2 3 0 1 = 0 := by
    rw [swapMiddle 2 0 3 1, z2031, neg_zero]
  have z3021 : f 3 0 2 1 = 0 := by
    rw [swapFirst 0 3 2 1, z0321, neg_zero]
  have z2310 : f 2 3 1 0 = 0 := by
    rw [swapMiddle 2 1 3 0, z2130, neg_zero]
  have z3120 : f 3 1 2 0 = 0 := by
    rw [swapFirst 1 3 2 0, z1320, neg_zero]
  have z3201 : f 3 2 0 1 = 0 := by
    rw [swapFirst 2 3 0 1, z2301, neg_zero]
  have z3210 : f 3 2 1 0 = 0 := by
    rw [swapFirst 2 3 1 0, z2310, neg_zero]
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact h01 _ _ _
    | exact h02 _ _ _
    | exact h03 _ _ _
    | exact h12 _ _ _
    | exact h13 _ _ _
    | exact h23 _ _ _
    | exact z0123
    | exact z1023
    | exact z0213
    | exact z0132
    | exact z1203
    | exact z1032
    | exact z2013
    | exact z0231
    | exact z0312
    | exact z2103
    | exact z1230
    | exact z1302
    | exact z2031
    | exact z0321
    | exact z3012
    | exact z2130
    | exact z1320
    | exact z3102
    | exact z2301
    | exact z3021
    | exact z2310
    | exact z3120
    | exact z3201
    | exact z3210

end CycleQ2OrderedFourCocycleDetermination

#print axioms CycleQ2OrderedFourCocycleDetermination.zero_of_closed_degenerate
