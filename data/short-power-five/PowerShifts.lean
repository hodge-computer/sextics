import Proposal.PowerFrame

/-!
# Fermat reduction at opposite primes

Apply the one-variable test in DoubleOctic.FermatShifts in every
coordinate, then combine the resulting nonvanishing conditions.
-/

namespace Power.Shifts

open Power.Grading Power.Normal Power.OddFrame
noncomputable section

open DoubleOctic.FermatShifts (weight forward backward)

variable {p : ℕ}

theorem limits (i : Fin 6) : cap i = 3 ∨ cap i = 5 := by fin_cases i <;> decide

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
  have h (i : Fin 6) := forward (limits i) hp
    (by rcases limits i with h | h <;> rw [h] <;> omega)
    (by rcases limits i with h | h <;> rw [h] <;> omega) (a.property.1 i) (b.property.1 i) (e i)
  simp only [period, h]
  constructor
  · exact fun h => Finsupp.ext h
  · exact fun h i => DFunLike.congr_fun h i

theorem down (hp : Nat.Prime p) (hl : 12 < p) (hr : p % 12 = 11) (e : Exp) (a b : Frame) :
    Live p e a b ↔ b.val + e = a.val := by
  rw [live_iff hp]
  have h (i : Fin 6) := backward (limits i) hp
    (by rcases limits i with h | h <;> rw [h] <;> omega)
    (by rcases limits i with h | h <;> rw [h] <;> omega) (a.property.1 i) (b.property.1 i) (e i)
  simp only [period, h]
  constructor
  · exact fun h => Finsupp.ext h
  · exact fun h i => DFunLike.congr_fun h i

end
end Power.Shifts
