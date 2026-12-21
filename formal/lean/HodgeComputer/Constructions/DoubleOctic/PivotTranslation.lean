import HodgeComputer.Constructions.DoubleOctic.Propagation

/-!
# Pivots under modular translations

Fix the order of a finite rational frame before choosing any prime.
The bound for the modular pairing may depend on the vector and its
annihilator. The two translations can use different sets of primes,
provided each set is unbounded. Only the support of a matrix matters.

Adapted from the pivot arguments of fqlx and kejace with OpenAI Codex.
-/

namespace DoubleOctic.PivotTranslation

open DoubleOctic.Pivots
open DoubleOctic.Propagation (bound survives)
noncomputable section

variable {ι : Type*} [Fintype ι] {W : Submodule ℚ (ι → ℚ)} {a b : ι} {number : ι → ℕ}

/-- Under a constant displacement in the order, only the extremal pair can contribute. -/
theorem isolate {p : ℕ} [Fact p.Prime] (injective : Function.Injective number)
    {v l : ι → ℚ} (hv : First number v a) (hl : ∀ j, number b < number j → l j = 0)
    (M : ι → ι → ZMod p)
    (hm : ∀ i j, M i j ≠ 0 → number i + number b = number a + number j) :
    (∑ i, (v i : ZMod p) * ∑ j, M i j * (l j : ZMod p)) =
      (v a : ZMod p) * (M a b * (l b : ZMod p)) := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    intro j _ hj
    by_cases h : M a j = 0
    · rw [h, zero_mul]
    · exact (hj (injective (add_left_cancel (hm a j h)).symm)).elim
  · intro i _ hi
    by_cases h : number i < number a
    · rw [hv.2 _ h, Rat.cast_zero, zero_mul]
    · have ht : number a < number i := lt_of_le_of_ne (le_of_not_gt h)
        (fun he => hi (injective he.symm))
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro j _
      by_cases he : M i j = 0
      · rw [he, zero_mul]
      · have := hm i j he
        rw [hl j (by omega), Rat.cast_zero, mul_zero]

/-- The modular pairing vanishes eventually for each fixed pair of vectors. -/
def Orthogonal (M : ℕ → ι → ι → ℚ) (W : Submodule ℚ (ι → ℚ)) : Prop :=
  ∀ v ∈ W, ∀ l, Kills W l → ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], N < p →
    (∑ i, (v i : ZMod p) * ∑ j, (M p i j : ZMod p) * (l j : ZMod p)) = 0

/-- One direction suffices to transport a pivot along a directed edge. -/
theorem move (injective : Function.Injective number) {M : ℕ → ι → ι → ℚ}
    (h : Orthogonal M W) (ha : Pivot number W a)
    (shifts : ∀ N : ℕ, ∃ p : ℕ, ∃ _ : Fact p.Prime, N < p ∧
      (M p a b : ZMod p) ≠ 0 ∧ ∀ i j, (M p i j : ZMod p) ≠ 0 →
        number i + number b = number a + number j) :
    Pivot number W b := by
  by_contra hb
  obtain ⟨v, hv, hv'⟩ := ha
  obtain ⟨l, hl, he, hl'⟩ := dual_of_missing hb
  obtain ⟨N, hN⟩ := h v hv l hl
  obtain ⟨q, hq, hlt, hne, ht⟩ := shifts (max N (bound (v a)))
  have hx := hN q ((le_max_left _ _).trans_lt hlt)
  have hy := survives (p := q) hv'.1 ((le_max_right _ _).trans_lt hlt)
  rw [isolate injective hv' hl' (fun i j => (M q i j : ZMod q)) ht, he, Rat.cast_one, mul_one] at hx
  exact mul_ne_zero hy hne hx

/-- The two truncated translations give the same pivot status at both endpoints.
The additive code only needs to be injective on the frame itself. -/
theorem across {E : Type*} [Add E] (x : ι → E) (code : E → ℕ)
    (code_add : ∀ a e, code (a + e) = code a + code e)
    (injective : Function.Injective (fun i => code (x i))) (e : E) (he : x a + e = x b)
    (M : ℕ → ι → ι → ℚ) (h : Orthogonal M W)
    (up : ∀ N : ℕ, ∃ p : ℕ, ∃ _ : Fact p.Prime, N < p ∧
      ∀ i j, (M p i j : ZMod p) ≠ 0 ↔ x i + e = x j)
    (down : ∀ N : ℕ, ∃ p : ℕ, ∃ _ : Fact p.Prime, N < p ∧
      ∀ i j, (M p i j : ZMod p) ≠ 0 ↔ x j + e = x i) :
    Pivot (fun i => code (x i)) W a ↔ Pivot (fun i => code (x i)) W b := by
  have hn : code (x a) + code e = code (x b) := (code_add _ _).symm.trans (congrArg code he)
  constructor
  · intro ha
    apply move injective h ha
    intro N
    obtain ⟨q, hq, ht, hs⟩ := up N
    refine ⟨q, hq, ht, (hs a b).mpr he, ?_⟩
    intro i j hij
    have : code (x i) + code e = code (x j) :=
      (code_add _ _).symm.trans (congrArg code ((hs i j).mp hij))
    omega
  · intro hb
    apply move injective h hb
    intro N
    obtain ⟨q, hq, ht, hs⟩ := down N
    refine ⟨q, hq, ht, (hs b a).mpr he, ?_⟩
    intro i j hij
    have : code (x j) + code e = code (x i) :=
      (code_add _ _).symm.trans (congrArg code ((hs i j).mp hij))
    omega

end
end DoubleOctic.PivotTranslation
