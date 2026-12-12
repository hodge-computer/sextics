import Proposal.GeometricWeightedHorizontal

/-! # Alternation of the Euler-contracted chart form -/

noncomputable section

namespace CycleQ2WeightedFormSwaps

open CycleQ2WeightedHorizontal

variable {A M I : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- Interchanging adjacent entries changes the sign of both the ordered wedge
and its Euler contraction, even with arbitrary preceding and following entries. -/
theorem adjacent (a : I → A) (v : I → M) (p : List I) (i j : I) (s : List I) :
    wedge (A := A) v (p ++ i :: j :: s) = -wedge v (p ++ j :: i :: s) ∧
      horizontal a v (p ++ i :: j :: s) = -horizontal a v (p ++ j :: i :: s) := by
  induction p with
  | nil =>
    have h : ExteriorAlgebra.ι A (v i) * ExteriorAlgebra.ι A (v j) =
        -(ExteriorAlgebra.ι A (v j) * ExteriorAlgebra.ι A (v i)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ..)
    dsimp only [List.nil_append, wedge, horizontal]
    simp only [mul_sub, mul_smul_comm, ← mul_assoc, h, neg_mul]
    exact ⟨trivial, by abel⟩
  | cons t p ih =>
    simp only [List.cons_append, wedge, horizontal, ih.1, ih.2, mul_neg, smul_neg]
    exact ⟨trivial, by abel⟩

variable (k : Type*) [CommRing k] [Algebra k A] (w : I → ℕ) (x : I → A) (i j l m : I)

theorem swap₁ : chartForm k w x i [j, l, m] = -chartForm k w x j [i, l, m] := by
  exact Subtype.ext ((adjacent _ _ [] i j [l, m]).2)

theorem swap₂ : chartForm k w x i [j, l, m] = -chartForm k w x i [l, j, m] := by
  exact Subtype.ext ((adjacent _ _ [i] j l [m]).2)

theorem swap₃ : chartForm k w x i [j, l, m] = -chartForm k w x i [j, m, l] := by
  exact Subtype.ext ((adjacent _ _ [i, j] l m []).2)

end CycleQ2WeightedFormSwaps
