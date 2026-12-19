import HodgeComputer.Constructions.DoubleOctic.Represent

/-!
# Polynomial families reduce to the frame

Expand in words in the partial derivatives. Every word is either a
frame element or a multiple of a partial derivative. In the latter case
one reduces the pole by differentiating the complementary factor.
The same operation computes the specialization.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Reduction

open MvPolynomial DoubleOctic.SeedRelation DoubleOctic.Directions DoubleOctic.Euler DoubleOctic.Twist DoubleOctic.Grading
  DoubleOctic.Presentation DoubleOctic.Rank DoubleOctic.Separation DoubleOctic.OddFrame DoubleOctic.Specializes DoubleOctic.Represent
  DoubleOctic.Normal DoubleOctic.Labels
noncomputable section

variable {K : Type} [Field K] [CharZero K] (F : Type*) [Field F] [Algebra (Poly K) F]
  [IsFractionRing (Poly K) F]

def Reduced (t : Test ℚ K) (f : Poly K) (j : ℕ) (p : Poly K) (q : Poly ℚ) : Prop :=
  Rep t f (j ≤ 2) (letter (fieldValue F f) j p) (reduceF q) (if j = 2 then p else 0)

variable {F} {t : Test ℚ K} {f p : Poly K} {j : ℕ} {q : Poly ℚ}

theorem Reduced.scale (h : Reduced F t f j p q) {a : K} {b : ℚ} (ha : t.rel a b) :
    Reduced F t f j (a • p) (b • q) := by
  unfold Reduced
  rw [letter_smul, map_smul]
  have he := Rep.scale h ha
  simpa only [smul_ite, smul_zero] using he

theorem Reduced.divide (a : K) (ha : t.rel a 1) (h : Reduced F t f j (a • p) q) :
    Reduced F t f j p q := by
  apply Rep.divide a ha
  rw [smul_ite, smul_zero, ← letter_smul]
  exact h

theorem sum {ι : Type*} (s : Finset ι) {P : ι → Poly K} {Q : ι → Poly ℚ}
    (h : ∀ i, Reduced F t f j (P i) (Q i)) :
    Reduced F t f j (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  unfold Reduced at *
  rw [map_sum, map_sum]
  have he := rep_sum s h
  by_cases hj : j = 2 <;> simp only [hj, ↓reduceIte, Finset.sum_const_zero] at he ⊢ <;> exact he

theorem small {a : Exp} (hw : wt a = pole j) (hs : Small a) :
    Reduced F t f j (word f a) (monomial a 1) := by
  classical
  let b := pack a hw hs
  have hb : level b = j := level_pack hw hs
  have he : hit a = Pi.single b 1 := reduced b
  rw [word_reduced f a hs, Reduced, reduce_monomial, one_smul, he]
  refine ⟨1, Pi.single b 1, t.ones, t.single b, ?_, fun _ => ?_⟩
  · rw [map_one, one_mul, realize_single, hb]
    change Exact _ _ (_ - letter (fieldValue F f) j (monomial a (1 : K)))
    rw [sub_self]
    exact TwistedDeRham.twistedExact_zero
  · rw [one_smul, highest_single, hb]
    rw [show b.val = a by rfl, sub_self]
    exact (gradient f).zero_mem

variable [CharZero F]

theorem high {i : Fin 4} {B : Poly K} {C : Poly ℚ} (hn : fieldValue F f ≠ 0)
    (h : Reduced F t f j (partialD K i B) (partialD ℚ i C)) :
    Reduced F t f (j+1) (B * partialD K i f) (C * X i ^ 7) := by
  unfold Reduced at *
  rw [reduce_lower]
  apply (h.weaken (b := j + 1 ≤ 2) (by omega)).change (lower rfl hn _ _ _)
  intro hj
  rw [ite_eq_right (show j ≠ 2 by omega), sub_zero]
  split
  · exact (gradient f).mul_mem_left _ (derivative_mem f i)
  · exact (gradient f).zero_mem

theorem word_reduce (hf : Pure octic f) (ht : t.Poly f (fermat ℚ))
    (hn : fieldValue F f ≠ 0)
    (ih : ∀ k, k < j → ∀ (P : Poly K) (Q : Poly ℚ), Pure (pole k) P → t.Poly P Q →
      Reduced F t f k P Q) (a : Label (pole j)) :
    Reduced F t f j (word f a.val) (monomial a.val 1) := by
  by_cases hs : Small a.val
  · exact small a.property hs
  unfold DoubleOctic.OddFrame.Small at hs
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  let b := a.val - Finsupp.single i 7
  have he : b + Finsupp.single i 7 = a.val :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  have hw := a.property
  rw [← he, wt_add, wt_single, seven] at hw
  cases j with
  | zero =>
    have hl := congrArg Prod.fst hw
    fin_cases i <;> simp [wt, varWt, octic, pole] at hl <;> omega
  | succ j =>
    rw [← he, word_step, monomial_add_single]
    apply high hn
    have hp := (word_pure hf b).partialD i
    have hw' : wt b - varWt i = pole j := by
      rw [pole_step] at hw
      apply add_right_cancel (b := octic)
      rw [← hw]
      abel
    rw [hw'] at hp
    have hs := specialize t ht b
    rw [word_fermat] at hs
    exact ih j (by omega) _ _ hp (t.poly_partial hs i)

theorem reduce (hf : Pure octic f) (ht : t.Poly f (fermat ℚ)) (hn : fieldValue F f ≠ 0)
    (hp : Pure (pole j) p) (hq : t.Poly p q) : Reduced F t f j p q := by
  induction j using Nat.strong_induction_on generalizing p q with
  | ind j ih =>
    obtain ⟨c, v, hc, he, hv⟩ := DoubleOctic.Expansion.expand t ht hf hp
    have hq' : Pure (pole j) q := by
      intro a ha
      have h := hq a
      rw [hp a ha] at h
      exact t.zero h
    have hr (a : Label (pole j)) :=
      (word_reduce hf ht hn ih a).scale (hv q hq a)
    have h := sum Finset.univ hr
    rw [he] at h
    apply Reduced.divide c hc
    have he' : (∑ a : Label (pole j), q.coeff a.val • monomial a.val (1 : ℚ)) = q := by
      simp only [smul_monomial, smul_eq_mul, mul_one]
      exact assemble_coeff hq'
    rwa [he'] at h

end
end DoubleOctic.Reduction
