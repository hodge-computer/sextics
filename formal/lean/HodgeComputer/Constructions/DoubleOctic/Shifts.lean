import HodgeComputer.Constructions.DoubleOctic.OddFrame

/-!
# The two Fermat shifts

A prime divides the reduction factor if and only if a positive
multiple of the prime occurs on the descending progression with
difference eight. Together with the forbidden residue seven this gives
a truncated translation in either of the two prime classes.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Shifts

open DoubleOctic.Grading DoubleOctic.OddFrame DoubleOctic.Rank
noncomputable section

variable {p : ℕ}

theorem progression (hp : Nat.Prime p) (n : ℕ) :
    p ∣ weight n ↔ ∃ m, 0 < m ∧ p ∣ m ∧ m < n + 1 ∧ m % 8 = (n+1) % 8 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 8
    · rw [weight_low hn]
      constructor
      · intro h; exact (hp.not_dvd_one h).elim
      · rintro ⟨m, hm, _, hl, he⟩
        omega
    obtain ⟨k, rfl⟩ : ∃ k, n = k+8 := ⟨n-8, by omega⟩
    rw [weight_step, hp.dvd_mul, ih k (by omega)]
    constructor
    · rintro (h | ⟨m, hm, hd, hl, he⟩)
      · exact ⟨k+1, by omega, h, by omega, by omega⟩
      · exact ⟨m, hm, hd, by omega, by omega⟩
    · rintro ⟨m, hm, hd, hl, he⟩
      by_cases h : m = k + 1
      · exact Or.inl (h ▸ hd)
      · exact Or.inr ⟨m, hm, hd, by omega, by omega⟩

theorem crossing (hp : Nat.Prime p) {a : ℕ} (ha : a+1 < p) (e : ℕ) :
    p ∣ weight (a + p*e) ↔ ∃ h < e, (a+1+p*h) % 8 = 0 := by
  rw [progression hp]
  constructor
  · rintro ⟨m, hm, ⟨k, rfl⟩, hl, he⟩
    have hk : k ≤ e := by
      by_contra! hn
      have hb := Nat.mul_le_mul_left p hn
      rw [Nat.mul_succ] at hb
      omega
    have hk' : k ≠ 0 := by rintro rfl; simp at hm
    refine ⟨e-k, by omega, ?_⟩
    have hh : p * (e - k) + p * k = p * e := by rw [← mul_add, Nat.sub_add_cancel hk]
    omega
  · rintro ⟨h, hh, he⟩
    have hb : p * (e - h) + p * h = p * e := by rw [← mul_add, Nat.sub_add_cancel hh.le]
    exact ⟨p * (e-h), Nat.mul_pos hp.pos (by omega), dvd_mul_right _ _, by omega, by omega⟩

theorem remainder {r : ℕ} (hr : p % 8 = r) (a h : ℕ) :
    (a + p*h) % 8 = (a + r*h) % 8 := by
  rw [← hr]
  exact ((Nat.mod_modEq p 8).mul_right h |>.add_left a).symm

theorem forward (hp : Nat.Prime p) (hl : 8 < p) (hr : p % 8 = 1)
    {a b : ℕ} (ha : a < 7) (hb : b < 7) (e : ℕ) :
    (a+p*e)%8 = b ∧ ¬p ∣ weight (a+p*e) ↔ a + e = b := by
  rw [crossing hp (by omega), remainder hr, one_mul]
  constructor
  · rintro ⟨h, hn⟩
    by_contra he
    apply hn
    refine ⟨6-a+1, by omega, ?_⟩
    rw [remainder hr, one_mul]
    omega
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨k, hk, he⟩
    rw [remainder hr, one_mul] at he
    omega

theorem backward (hp : Nat.Prime p) (hl : 8 < p) (hr : p % 8 = 7)
    {a b : ℕ} (ha : a < 7) (hb : b < 7) (e : ℕ) :
    (a+p*e)%8 = b ∧ ¬p ∣ weight (a+p*e) ↔ b + e = a := by
  rw [crossing hp (by omega), remainder hr]
  constructor
  · rintro ⟨h, hn⟩
    by_contra he
    apply hn
    refine ⟨a+1, by omega, ?_⟩
    rw [remainder hr]
    omega
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨k, hk, he⟩
    rw [remainder hr] at he
    omega

def Live (p : ℕ) (e : Exp) (a b : Frame) : Prop :=
  Hits (a.val + p • e) b ∧ ¬ p ∣ amplitude (a.val + p • e)

theorem live_iff (hp : Nat.Prime p) (e : Exp) (a b : Frame) :
    Live p e a b ↔ ∀ i, (a.val i + p * e i) % 8 = b.val i ∧
      ¬ p ∣ weight (a.val i + p * e i) := by
  simp only [Live, Hits, amplitude, hp.prime.dvd_finsetProd_iff, Finset.mem_univ, true_and,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, not_exists, forall_and]

theorem up (hp : Nat.Prime p) (hl : 8 < p) (hr : p % 8 = 1) (e : Exp) (a b : Frame) :
    Live p e a b ↔ a.val + e = b.val := by
  rw [live_iff hp]
  simp only [forward hp hl hr (a.property.1 _) (b.property.1 _)]
  constructor
  · exact fun h => Finsupp.ext h
  · exact fun h i => DFunLike.congr_fun h i

theorem down (hp : Nat.Prime p) (hl : 8 < p) (hr : p % 8 = 7) (e : Exp) (a b : Frame) :
    Live p e a b ↔ b.val + e = a.val := by
  rw [live_iff hp]
  simp only [backward hp hl hr (a.property.1 _) (b.property.1 _)]
  constructor
  · exact fun h => Finsupp.ext h
  · exact fun h i => DFunLike.congr_fun h i

end
end DoubleOctic.Shifts
