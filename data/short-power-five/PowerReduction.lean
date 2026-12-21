import Proposal.PowerFrame
import Proposal.PowerTwist

/-!
# Rational and Fermat reduction

The graded representation follows DoubleOctic.Represent and DoubleOctic.Reduction.
For the three layers it tracks the degree-18 numerator modulo the gradient.
-/

namespace Power.Represent

open MvPolynomial DoubleOctic.Directions Power.Twist Power.Grading
  Power.OddFrame DoubleOctic.Specializes
open Power.Family
noncomputable section

variable {K : Type} [Field K] {F : Type*} [Field F] [Algebra (Poly K) F]

/-- The sum of the 744 normalized rational functions. -/
def realize (H : F) : Vec K →+ F where
  toFun v := ∑ a : Frame, inc F (v a) * letter H (level a) (monomial a.val (1 : K))
  map_zero' := by simp
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]

theorem realize_smul (H : F) (c : K) (v : Vec K) :
    realize H (c • v) = inc F c * realize H v := by
  simp [realize, Finset.mul_sum, mul_assoc]

theorem realize_single (H : F) (a : Frame) (c : K) :
    realize H (Pi.single a c) = letter H (level a) (monomial a.val c) := by
  classical
  change (∑ b : Frame, inc F ((Pi.single a c : Vec K) b) *
    letter H (level b) (monomial b.val (1 : K))) = _
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), Pi.single_eq_same, letter_monomial _ c a]
  intro b _ hn
  rw [Pi.single_eq_of_ne hn, map_zero, zero_mul]

def highest : Vec K →ₗ[K] Poly K where
  toFun v := ∑ a : Frame, if level a = 3 then monomial a.val (v a) else 0
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  map_smul' c v := by
    simp [Finset.smul_sum, smul_ite, smul_monomial]

theorem highest_single (a : Frame) (c : K) :
    highest (Pi.single a c) = if level a = 3 then monomial a.val c else 0 := by
  change (∑ b : Frame, if level b = 3 then monomial b.val (Pi.single a c b) else 0) = _
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), Pi.single_eq_same]
  intro b _ hn
  simp [Pi.single_eq_of_ne hn]

theorem grad_scale {f p : Poly K} (hp : p ∈ gradient f) (c : K) :
    c • p ∈ gradient f := by
  rw [smul_eq_C_mul]
  exact (gradient f).mul_mem_left _ hp

variable [CharZero K] [IsFractionRing (Poly K) F]

abbrev fieldValue (F : Type*) [Field F] [Algebra (Poly K) F] (f : Poly K) :=
  algebraMap (Poly K) F f

def Rep (t : Test ℚ K) (f : Poly K) (track : Prop) (x : F) (y : Vec ℚ) (p : Poly K) : Prop :=
  ∃ (c : K) (v : Vec K), t.rel c 1 ∧ (∀ a, t.rel (v a) (y a)) ∧
    Exact K (fieldValue F f) (inc F c * x - realize (fieldValue F f) v) ∧
    (track → c • p - highest v ∈ gradient f)

variable {t : Test ℚ K} {f p q : Poly K} {track : Prop} {x z : F} {y w : Vec ℚ}

theorem rep_zero : Rep t f track (0 : F) 0 0 := by
  refine ⟨1, 0, t.ones, fun _ => t.zeros, ?_, ?_⟩
  · rw [mul_zero, map_zero, sub_zero]
    exact TwistedDeRham.twistedExact_zero
  · simp

theorem Rep.add (h : Rep t f track x y p) (h' : Rep t f track z w q) :
    Rep t f track (x+z) (y+w) (p+q) := by
  obtain ⟨a, u, ha, hu, he, hg⟩ := h
  obtain ⟨b, v, hb, hv, he', hg'⟩ := h'
  refine ⟨a*b, b • u + a • v, ?_, fun i => ?_, ?_, fun ht => ?_⟩
  · simpa only [mul_one] using t.mul ha hb
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using t.add (t.mul hb (hu i)) (t.mul ha (hv i))
  · rw [map_mul, map_add, realize_smul, realize_smul]
    convert (he.mul b).add (he'.mul a) using 1
    ring
  · rw [map_add, map_smul, map_smul]
    convert (gradient f).add_mem (grad_scale (hg ht) b) (grad_scale (hg' ht) a) using 1
    module

theorem Rep.scale (h : Rep t f track x y p) {a : K} {b : ℚ} (ha : t.rel a b) :
    Rep t f track (inc F a * x) (b • y) (a • p) := by
  obtain ⟨c, v, hc, hv, he, hg⟩ := h
  refine ⟨c, a • v, hc, fun i => t.mul ha (hv i), ?_, fun ht => ?_⟩
  · rw [realize_smul, mul_left_comm, ← mul_sub]
    exact he.mul _
  · rw [map_smul, smul_comm c a, ← smul_sub]
    exact grad_scale (hg ht) _

theorem Rep.divide (a : K) (ha : t.rel a 1)
    (h : Rep t f track (inc F a * x) y (a • p)) : Rep t f track x y p := by
  obtain ⟨c, v, hc, hv, he, hg⟩ := h
  refine ⟨c*a, v, ?_, hv, ?_, fun ht => ?_⟩
  · simpa only [mul_one] using t.mul hc ha
  · rwa [map_mul, mul_assoc]
  · rw [mul_smul]
    exact hg ht

theorem Rep.change (h : Rep t f track x y p) (hx : Exact K (fieldValue F f) (z-x))
    (hq : track → q-p ∈ gradient f) : Rep t f track z y q := by
  obtain ⟨c, v, hc, hv, he, hg⟩ := h
  refine ⟨c, v, hc, hv, ?_, fun ht => ?_⟩
  · convert (hx.mul c).add he using 1
    ring
  · convert (gradient f).add_mem (grad_scale (hq ht) c) (hg ht) using 1
    module

theorem Rep.weaken (h : Rep t f track x y p) {b : Prop} (hb : b → track) :
    Rep t f b x y p := by
  obtain ⟨c, v, hc, hv, he, hg⟩ := h
  exact ⟨c, v, hc, hv, he, hg ∘ hb⟩

theorem rep_sum {ι : Type*} (s : Finset ι) {u : ι → F} {v : ι → Vec ℚ} {P : ι → Poly K}
    (h : ∀ i, Rep t f track (u i) (v i) (P i)) :
    Rep t f track (∑ i ∈ s, u i) (∑ i ∈ s, v i) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact rep_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end
end Power.Represent

namespace Power.Reduction

open MvPolynomial DoubleOctic.Directions Power.Twist Power.Grading
  Power.OddFrame DoubleOctic.Specializes Power.Represent
  Power.Normal Power.Labels
open Power.Family
noncomputable section

variable {K : Type} [Field K] [CharZero K] (F : Type*) [Field F] [Algebra (Poly K) F]
  [IsFractionRing (Poly K) F]

def Reduced (t : Test ℚ K) (f : Poly K) (j : ℕ) (p : Poly K) (q : Poly ℚ) : Prop :=
  Rep t f (j ≤ 3) (letter (fieldValue F f) j p) (reduceF q) (if j = 3 then p else 0)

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
  by_cases hj : j = 3 <;> simp only [hj, ↓reduceIte, Finset.sum_const_zero] at he ⊢ <;> exact he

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

theorem high {i : Fin 6} {B : Poly K} {C : Poly ℚ} (hn : fieldValue F f ≠ 0)
    (h : Reduced F t f j (partialD K i B) (partialD ℚ i C)) :
    Reduced F t f (j+1) (B * partialD K i f) (C * X i ^ cap i) := by
  unfold Reduced at *
  rw [reduce_lower]
  apply (h.weaken (b := j + 1 ≤ 3) (by omega)).change (lower rfl hn _ _ _)
  intro hj
  rw [ite_eq_right (show j ≠ 3 by omega), sub_zero]
  split
  · exact (gradient f).mul_mem_left _ (derivative_mem f i)
  · exact (gradient f).zero_mem

theorem word_reduce (hf : Pure degree f) (ht : t.Poly f (fermat ℚ))
    (hn : fieldValue F f ≠ 0)
    (ih : ∀ k, k < j → ∀ (P : Poly K) (Q : Poly ℚ), Pure (pole k) P → t.Poly P Q →
      Reduced F t f k P Q) (a : Label (pole j)) :
    Reduced F t f j (word f a.val) (monomial a.val 1) := by
  by_cases hs : Small a.val
  · exact small a.property hs
  unfold Power.OddFrame.Small at hs
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  let b := a.val - Finsupp.single i (cap i)
  have he : b + Finsupp.single i (cap i) = a.val :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  have hw := a.property
  rw [← he, wt_add, wt_single, partialGrade] at hw
  cases j with
  | zero =>
    have hl := congrArg Prod.fst hw
    fin_cases i <;> simp [wt, varWt, degree, pole] at hl <;> omega
  | succ j =>
    rw [← he, word_step, monomial_add_single]
    apply high hn
    have hp := (word_pure hf b).partialD i
    have hw' : wt b - varWt i = pole j := by
      rw [pole_step] at hw
      apply add_right_cancel (b := degree)
      rw [← hw]
      abel
    rw [hw'] at hp
    have hs := specialize t ht b
    rw [word_fermat] at hs
    exact ih j (by omega) _ _ hp (t.poly_partial hs i)

theorem reduce (hf : Pure degree f) (ht : t.Poly f (fermat ℚ)) (hn : fieldValue F f ≠ 0)
    (hp : Pure (pole j) p) (hq : t.Poly p q) : Reduced F t f j p q := by
  induction j using Nat.strong_induction_on generalizing p q with
  | ind j ih =>
    obtain ⟨c, v, hc, he, hv⟩ := Power.Expansion.expand t ht hf hp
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
end Power.Reduction
