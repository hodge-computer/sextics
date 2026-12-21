import Proposal.DeckFrame
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Fermat reduction at opposite primes

A period-four or period-six descending factorial first vanishes when the
translated exponent crosses its missing residue. For primes congruent to
one or minus one modulo twelve this happens simultaneously with the two
truncated shifts used in the pivot argument.
-/

namespace Deck.Shifts

open Deck.Grading Deck.Normal Deck.OddFrame
noncomputable section

variable {p : ℕ}

theorem progression {d : ℕ} (hd : d = 3 ∨ d = 5) (hp : Nat.Prime p) (n : ℕ) :
    p ∣ weight d n ↔ ∃ m, 0 < m ∧ p ∣ m ∧ m < n + 1 ∧ m % (d+1) = (n+1) % (d+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < (d+1)
    · rw [weight_low hn]
      constructor
      · intro h; exact (hp.not_dvd_one h).elim
      · rintro ⟨m, hm, _, hl, he⟩
        rcases hd with rfl | rfl <;> omega
    obtain ⟨k, rfl⟩ : ∃ k, n = k+(d+1) := ⟨n-(d+1), by omega⟩
    rw [weight_step, hp.dvd_mul, ih k (by omega)]
    constructor
    · rintro (h | ⟨m, hm, hz, hl, he⟩)
      · exact ⟨k+1, by omega, h, by omega, by rcases hd with rfl | rfl <;> omega⟩
      · exact ⟨m, hm, hz, by omega, by rcases hd with rfl | rfl <;> omega⟩
    · rintro ⟨m, hm, hz, hl, he⟩
      by_cases h : m = k + 1
      · exact Or.inl (h ▸ hz)
      · exact Or.inr ⟨m, hm, hz, by rcases hd with rfl | rfl <;> omega,
           by rcases hd with rfl | rfl <;> omega⟩

theorem crossing {d : ℕ} (hd : d = 3 ∨ d = 5) (hp : Nat.Prime p) {a : ℕ} (ha : a+1 < p) (e : ℕ) :
    p ∣ weight d (a + p*e) ↔ ∃ h < e, (a+1+p*h) % (d+1) = 0 := by
  rw [progression hd hp]
  constructor
  · rintro ⟨m, hm, ⟨k, rfl⟩, hl, he⟩
    have hk : k ≤ e := by
      by_contra! hn
      have hb := Nat.mul_le_mul_left p hn
      rw [Nat.mul_succ] at hb
      rcases hd with rfl | rfl <;> omega
    have hk' : k ≠ 0 := by rintro rfl; simp at hm
    refine ⟨e-k, by omega, ?_⟩
    have hh : p * (e - k) + p * k = p * e := by rw [← mul_add, Nat.sub_add_cancel hk]
    rcases hd with rfl | rfl <;> omega
  · rintro ⟨h, hh, he⟩
    have hb : p * (e - h) + p * h = p * e := by rw [← mul_add, Nat.sub_add_cancel hh.le]
    exact ⟨p * (e-h), Nat.mul_pos hp.pos (by omega), dvd_mul_right _ _,
      by omega, by rcases hd with rfl | rfl <;> omega⟩

theorem remainder {d r : ℕ} (hr : p % (d+1) = r) (a h : ℕ) :
    (a + p*h) % (d+1) = (a + r*h) % (d+1) := by
  rw [← hr]
  exact ((Nat.mod_modEq p (d+1)).mul_right h |>.add_left a).symm

theorem forward {d : ℕ} (hd : d = 3 ∨ d = 5) (hp : Nat.Prime p) (hl : (d+1) < p) (hr : p % (d+1) = 1)
    {a b : ℕ} (ha : a < d) (hb : b < d) (e : ℕ) :
    (a+p*e)%(d+1) = b ∧ ¬p ∣ weight d (a+p*e) ↔ a + e = b := by
  rw [crossing hd hp (by omega), remainder hr, one_mul]
  constructor
  · rintro ⟨h, hn⟩
    by_contra he
    apply hn
    refine ⟨d-a, by rcases hd with rfl | rfl <;> omega, ?_⟩
    rw [remainder hr, one_mul]
    rcases hd with rfl | rfl <;> omega
  · intro h
    refine ⟨by rcases hd with rfl | rfl <;> omega, ?_⟩
    rintro ⟨k, hk, he⟩
    rw [remainder hr, one_mul] at he
    rcases hd with rfl | rfl <;> omega

theorem backward {d : ℕ} (hd : d = 3 ∨ d = 5) (hp : Nat.Prime p) (hl : (d+1) < p) (hr : p % (d+1) = d)
    {a b : ℕ} (ha : a < d) (hb : b < d) (e : ℕ) :
    (a+p*e)%(d+1) = b ∧ ¬p ∣ weight d (a+p*e) ↔ b + e = a := by
  rw [crossing hd hp (by omega), remainder hr]
  constructor
  · rintro ⟨h, hn⟩
    by_contra he
    apply hn
    refine ⟨a+1, by rcases hd with rfl | rfl <;> omega, ?_⟩
    rw [remainder hr]
    rcases hd with rfl | rfl <;> omega
  · intro h
    refine ⟨by rcases hd with rfl | rfl <;> omega, ?_⟩
    rintro ⟨k, hk, he⟩
    rw [remainder hr] at he
    rcases hd with rfl | rfl <;> omega

theorem limits (i : Fin 5) : cap i = 3 ∨ cap i = 5 := by fin_cases i <;> decide

def Live (p : ℕ) (e : Exp) (a b : Frame) : Prop :=
  Hits (a.val + p • e) b ∧ ¬ p ∣ amplitude (a.val + p • e)

theorem live_iff (hp : Nat.Prime p) (e : Exp) (a b : Frame) :
    Live p e a b ↔ ∀ i, (a.val i + p * e i) % period i = b.val i ∧
      ¬ p ∣ weight (cap i) (a.val i + p * e i) := by
  simp only [Live, Hits, amplitude, hp.prime.dvd_finsetProd_iff, Finset.mem_univ, true_and,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, not_exists, forall_and]

theorem up (hp : Nat.Prime p) (hl : 12 < p) (hr : p % 12 = 1) (e : Exp) (a b : Frame) :
    Live p e a b ↔ a.val + e = b.val := by
  rw [live_iff hp]
  have h (i : Fin 5) := forward (limits i) hp
    (by rcases limits i with h | h <;> rw [h] <;> omega)
    (by rcases limits i with h | h <;> rw [h] <;> omega) (a.property.1 i) (b.property.1 i) (e i)
  simp only [period, h]
  constructor
  · exact fun h => Finsupp.ext h
  · exact fun h i => DFunLike.congr_fun h i

theorem down (hp : Nat.Prime p) (hl : 12 < p) (hr : p % 12 = 11) (e : Exp) (a b : Frame) :
    Live p e a b ↔ b.val + e = a.val := by
  rw [live_iff hp]
  have h (i : Fin 5) := backward (limits i) hp
    (by rcases limits i with h | h <;> rw [h] <;> omega)
    (by rcases limits i with h | h <;> rw [h] <;> omega) (a.property.1 i) (b.property.1 i) (e i)
  simp only [period, h]
  constructor
  · exact fun h => Finsupp.ext h
  · exact fun h i => DFunLike.congr_fun h i

end
end Deck.Shifts

namespace Deck.Primes

theorem one (B : ℕ) : ∃ p, Nat.Prime p ∧ B < p ∧ p % 12 = 1 :=
  Nat.exists_prime_gt_modEq_one B (by decide : 12 ≠ 0)

theorem eleven (B : ℕ) : ∃ p, Nat.Prime p ∧ B < p ∧ p % 12 = 11 := by
  obtain ⟨p, hB, hp, h⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (by decide : 12 ≠ 0) (by decide : Nat.Coprime 11 12)
  exact ⟨p, hp, hB, h⟩

end Deck.Primes
