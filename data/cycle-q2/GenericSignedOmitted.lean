import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Tactic.FinCases

/-! Exact pure-foundation extraction from the pinned aa6b96f proposal.
The original public names, statements, definitions and proof bodies are retained.
Only enclosing context and import placement are narrowed. See the extraction
manifest and exact source patches under recovery/pure-foundation-extraction.
Prepared with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
noncomputable section

namespace CycleQ2LiteralThreefoldResidueMinors
open Module

section Omitted

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
private def wedge₃ (A : Type*) [CommRing A] {M : Type*} [AddCommGroup M]
    [Module A M] (x y z : M) : ⋀[A]^3 M :=
  exteriorPower.ιMulti A 3 ![x,y,z]

/-- The signed wedge of the three rows remaining after erasing the indicated row. -/
def signedOmitted (A : Type*) [CommRing A] {M : Type*} [AddCommGroup M]
    [Module A M] (e : Fin 4 → M) (j : Fin 4) : ⋀[A]^3 M :=
  (-1 : A) ^ j.val • exteriorPower.ιMulti A 3 (e ∘ j.succAbove)

private theorem signedOmitted_values (e : Fin 4 → M) :
    signedOmitted A e =
      ![wedge₃ A (e 1) (e 2) (e 3), -wedge₃ A (e 0) (e 2) (e 3),
        wedge₃ A (e 0) (e 1) (e 3), -wedge₃ A (e 0) (e 1) (e 2)] := by
  have h0 : e ∘ Fin.succ = ![e 1, e 2, e 3] := by funext i; fin_cases i <;> rfl
  have h1 : e ∘ (1 : Fin 4).succAbove = ![e 0, e 2, e 3] := by funext i; fin_cases i <;> rfl
  have h2 : e ∘ (2 : Fin 4).succAbove = ![e 0, e 1, e 3] := by funext i; fin_cases i <;> rfl
  have h3 : e ∘ (3 : Fin 4).succAbove = ![e 0, e 1, e 2] := by funext i; fin_cases i <;> rfl
  funext j
  fin_cases j <;> simp [signedOmitted, wedge₃, h0, h1, h2, h3, pow_succ] <;> exact neg_one_smul (M := (⋀[A]^3 M)) A _

private theorem wedge₃_swap12 (x y z : M) :
    wedge₃ A y x z = -wedge₃ A x y z := by
  have h := (exteriorPower.ιMulti A 3).map_swap ![x,y,z] (show (0 : Fin 3) ≠ 1 by decide)
  have hv : ![x,y,z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y,x,z] := by
    funext t; fin_cases t <;> rfl
  rw [hv] at h
  exact h

private theorem wedge₃_swap23 (x y z : M) :
    wedge₃ A x z y = -wedge₃ A x y z := by
  have h := (exteriorPower.ιMulti A 3).map_swap ![x,y,z] (show (1 : Fin 3) ≠ 2 by decide)
  have hv : ![x,y,z] ∘ Equiv.swap (1 : Fin 3) 2 = ![x,z,y] := by
    funext t; fin_cases t <;> rfl
  rw [hv] at h
  exact h

@[simp] private theorem wedge₃_repeat1 (x y : M) : wedge₃ A x x y = 0 :=
  (exteriorPower.ιMulti A 3).map_eq_zero_of_eq ![x,x,y] (i := 0) (j := 1) rfl (by decide)

@[simp] private theorem wedge₃_repeat2 (x y : M) : wedge₃ A x y x = 0 :=
  (exteriorPower.ιMulti A 3).map_eq_zero_of_eq ![x,y,x] (i := 0) (j := 2) rfl (by decide)

private theorem triple_relation (a : Fin 4 → A) (e : Fin 4 → M)
    (h : ∑ i, a i • e i = 0) (x y : M) :
    a 0 • wedge₃ A (e 0) x y + a 1 • wedge₃ A (e 1) x y +
    a 2 • wedge₃ A (e 2) x y + a 3 • wedge₃ A (e 3) x y = 0 := by
  let f := (exteriorPower.ιMulti (M := M) A 3).curryLeft
  have hf := congrArg f h
  simp only [Fin.sum_univ_four, map_smul, map_add, map_zero] at hf
  exact congrArg (fun g : M [⋀^Fin 2]→ₗ[A] (⋀[A]^3 M) => g ![x,y]) hf

private theorem wedge₃_rotate (x y z : M) : wedge₃ A z x y = wedge₃ A x y z := by
  rw [wedge₃_swap12 x z y, wedge₃_swap23 x y z, neg_neg]

theorem signedOmitted_cross (a : Fin 4 → A) (e : Fin 4 → M)
    (h : ∑ i, a i • e i = 0) (j k : Fin 4) :
    a k • signedOmitted A e j = a j • signedOmitted A e k := by
  have h01 := triple_relation a e h (e 2) (e 3)
  have h02 := triple_relation a e h (e 1) (e 3)
  have h03 := triple_relation a e h (e 1) (e 2)
  have h12 := triple_relation a e h (e 0) (e 3)
  have h13 := triple_relation a e h (e 0) (e 2)
  have h23 := triple_relation a e h (e 0) (e 1)
  simp only [wedge₃_repeat1, wedge₃_repeat2, smul_zero, add_zero, zero_add] at h01 h02 h03 h12 h13 h23
  rw [wedge₃_swap12 (e 1) (e 2) (e 3), smul_neg] at h02
  rw [wedge₃_rotate (e 1) (e 2) (e 3)] at h03
  rw [wedge₃_swap12 (e 0) (e 1) (e 3), wedge₃_swap12 (e 0) (e 2) (e 3), smul_neg, smul_neg] at h12
  rw [wedge₃_swap12 (e 0) (e 1) (e 2), wedge₃_rotate (e 0) (e 2) (e 3), smul_neg] at h13
  rw [wedge₃_rotate (e 0) (e 1) (e 2), wedge₃_rotate (e 0) (e 1) (e 3)] at h23
  simp only [add_eq_zero_iff_eq_neg, neg_neg, neg_inj] at h01 h02 h03 h12 h13 h23
  have h12' := congrArg Neg.neg h12
  simp only [neg_neg] at h12'
  rw [signedOmitted_values]
  fin_cases j <;> fin_cases k <;> simp [h01, h02, h03, h12', h13, h23]

end Omitted

end CycleQ2LiteralThreefoldResidueMinors
end

#print axioms CycleQ2LiteralThreefoldResidueMinors.signedOmitted_cross
