import Proposal.Propagation

/-!
# Extending a scalar test beyond the cone

The logarithmic Euler equations commute. At a Laurent exponent outside
the cone, solve the first equation with a negative boundary order.
The terms it uses have smaller total deficit. Commutation then implies
the other four equations. This permits arbitrary translations in the
parameter elimination argument.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Laurent

open scoped Classical

def negSet (a : Lat) := Finset.univ.filter (fun i => facet a i < 0)

theorem nonempty (a : Lat) (ha : ¬closed a) : (negSet a).Nonempty := by
  unfold closed at ha
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

def first (a : Lat) (ha : ¬closed a) := (negSet a).min' (nonempty a ha)

theorem first_neg {a : Lat} (ha : ¬closed a) : facet a (first a ha) < 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (nonempty a ha))).2

theorem first_le {a : Lat} (ha : ¬closed a) {i : Fin 5} (hi : facet a i < 0) :
    first a ha ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

theorem first_shift {a : Lat} (ha : ¬closed a) (j : Col)
    (hj : facet (col j) (first a ha) = 0) :
    ∃ hb : ¬closed (a + col j), first (a + col j) hb = first a ha := by
  have h : facet (a + col j) (first a ha) < 0 := by
    rw [facet_add, hj, add_zero]
    exact first_neg ha
  have hb : ¬closed (a + col j) := fun hb => h.not_ge (hb _)
  refine ⟨hb,le_antisymm (first_le hb h) (first_le ha ?_)⟩
  have hm := first_neg hb
  rw [facet_add] at hm
  exact lt_of_le_of_lt (le_add_of_nonneg_right (closed_col j _)) hm

@[simp] theorem facet_zero (i : Fin 5) : facet 0 i = 0 := by fin_cases i <;> simp [facet]

theorem desc {a : Lat} (ha : ¬closed a) {j : Col} (hj : 0 < facet (col j) (first a ha)) :
    gap 0 (a+col j) < gap 0 a := less_gap (by rw [facet_zero]; exact first_neg ha) hj

variable {K : Type*} [Field K] (t : Col → K)

/-- The residual of the i-th logarithmic Euler equation. -/
def R (i : Fin 5) (l : Lat → K) (a : Lat) :=
  (facet a i : K) * l a + ∑ j, (facet (col j) i : K) * t j * l (a + col j)

private theorem expansion (i k : Fin 5) (l : Lat → K) (a : Lat) :
    R t i (R t k l) a =
    (facet a i : K) * facet a k * l a +
    (∑ j, (((facet a i : K) * facet (col j) k + (facet a k : K) * facet (col j) i +
        (facet (col j) i : K) * facet (col j) k) * t j * l (a + col j))) +
    ∑ j, ∑ r, (facet (col j) i : K) * t j * ((facet (col r) k : K) *
      t r * l (a + col j + col r)) := by
  simp only [R, facet_add, Int.cast_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← mul_assoc, add_assoc, add_assoc]
  congr 1
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem commute (i k : Fin 5) (l : Lat → K) (a : Lat) :
    R t i (R t k l) a = R t k (R t i l) a := by
  rw [expansion, expansion]
  congr 1
  · congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
    rw [add_right_comm a (col j) (col r)]
    ring

/-- Solve one equation using smaller total deficits. -/
def extend (l : Lat → K) (a : Lat) : K :=
  if h : closed a then l a else
    - (∑ j, if _hj : 0 < facet (col j) (first a h) then
        (facet (col j) (first a h) : K) * t j * extend l (a + col j) else 0) /
      (facet a (first a h) : K)
termination_by gap 0 a
decreasing_by exact desc h _hj

theorem extend_on (l : Lat → K) {a : Lat} (h : closed a) : extend t l a = l a := by
  rw [extend, dite_eq_left h]

theorem solved [CharZero K] (l : Lat → K) {a : Lat} (ha : ¬closed a) :
    R t (first a ha) (extend t l) a = 0 := by
  have hn : (facet a (first a ha) : K) ≠ 0 := Int.cast_ne_zero.mpr (first_neg ha).ne
  rw [R,extend,dite_eq_right ha,mul_div_cancel₀ _ hn,neg_add_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · next h =>
    have he := le_antisymm (le_of_not_gt h) (closed_col j _)
    rw [he,Int.cast_zero,zero_mul,zero_mul]

theorem all [CharZero K] (l : Lat → K)
    (hl : ∀ a, closed a → ∀ i, R t i l a = 0) (a : Lat) (i : Fin 5) :
    R t i (extend t l) a = 0 := by
  suffices ∀ n : ℕ, gap 0 a ≤ n → R t i (extend t l) a = 0 from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing a i with
  | ind n ih =>
    intro hn
    by_cases h : closed a
    · have hc (j : Col) : closed (a + col j) :=
        fun k => by rw [facet_add]; exact add_nonneg (h k) (closed_col j k)
      simp only [R,extend_on t l h,extend_on t l (hc _)]
      exact hl _ h _
    let k := first a h
    have hs (j : Col) : R t k (extend t l) (a + col j) = 0 := by
      rcases (closed_col j k).eq_or_lt with hj | hj
      · obtain ⟨hb,he⟩ := first_shift h j hj.symm
        have ht := solved t l hb
        rw [he] at ht
        exact ht
      · exact ih _ ((desc h hj).trans_le hn) _ _ le_rfl
    have hsum : ∑ j, (facet (col j) k : K) * t j * R t i (extend t l) (a + col j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rcases (closed_col j k).eq_or_lt with hj | hj
      · rw [← hj,Int.cast_zero,zero_mul,zero_mul]
      · rw [ih _ ((desc h hj).trans_le hn) _ _ le_rfl, mul_zero]
    have he := commute t k i (extend t l) a
    rw [R,hsum,add_zero,R.eq_def t i (R t k _)] at he
    have hk : R t k (extend t l) a = 0 := solved t l h
    simp only [hk,hs,mul_zero,Finset.sum_const_zero,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr (first_neg h).ne)

theorem balanced [CharZero K] (l : Lat → K)
    (hl : ∀ a, closed a → ∀ i, R t i l a = 0) : Balanced t (extend t l) := by
  intro i a _
  have h := all t l hl a i
  rw [R,add_comm,add_eq_zero_iff_eq_neg] at h
  simpa only [smul_eq_mul,neg_mul] using h

open MvPolynomial Moments

/-- A relation detected by a test on the closed cone forces every
interior symbol to vanish. No independence hypothesis remains. -/
theorem force [CharZero K] [Algebra (MvPolynomial Col ℚ) K]
    [IsFractionRing (MvPolynomial Col ℚ) K] {V : Type*} [AddCommGroup V] [Module K V]
    {T : Parameters Col K} (M : System columns T V)
    (ht : ∀ i, T.t i = algebraMap (MvPolynomial Col ℚ) K (X i))
    (he : Balanced T.t M.m)
    (l : Lat → K) (hl : ∀ a, closed a → ∀ i, R T.t i l a = 0)
    {τ : Type*} (s : Finset τ) (b : τ → Lat) (c : τ → K)
    (hb : ∀ i ∈ s, valid (b i)) (hc : ∀ i ∈ s, closed (b i))
    (hz : ∑ i ∈ s, c i • M.m (b i) = 0) (hn : ∑ i ∈ s, c i * l (b i) ≠ 0)
    (e : Lat) (hv : valid e) (hi : interior e) : M.m e = 0 := by
  by_cases hm : ∀ a, valid a → M.m a ≠ 0
  · have h := M.test ht hm (balanced _ l hl).euler s b c hb hz
    apply (hn _).elim
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i ih
    rw [extend_on _ _ (hc i ih)]
  · push Not at hm
    obtain ⟨a,ha,hm⟩ := hm
    exact propagate M he ha hm e hv hi

end OffPaired.Laurent
