import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic

/-!
# The two classes of primes

For primes congruent to seven modulo eight take an odd integer n
congruent to one at all small primes and factor n² - 2. A factor
outside the class of one exists and two is a square modulo it.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Primes

open Nat

theorem factor (m : ℕ) (h : m % 8 ≠ 1) :
    ∃ p, Nat.Prime p ∧ p ∣ m ∧ p % 8 ≠ 1 := by
  induction m using Nat.recOnMul with
  | zero => exact ⟨2, Nat.prime_two, dvd_zero _, by decide⟩
  | one => exact (h rfl).elim
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul a b ha hb =>
    by_cases h₁ : a % 8 = 1
    · have h₂ : b % 8 ≠ 1 := by
        intro hn
        apply h
        rw [Nat.mul_mod, h₁, hn]
      obtain ⟨p, hp, hd, hn⟩ := hb h₂
      exact ⟨p, hp, dvd_mul_of_dvd_right hd _, hn⟩
    · obtain ⟨p, hp, hd, hn⟩ := ha h₁
      exact ⟨p, hp, dvd_mul_of_dvd_left hd _, hn⟩

theorem seven (B : ℕ) : ∃ p, Nat.Prime p ∧ B < p ∧ p % 8 = 7 := by
  let k := (B+2).factorial
  let n := 8*k+1
  let m := n^2 - 2
  have hk : 0 < k := Nat.factorial_pos _
  have he : n^2 = 8*(8*k^2+2*k)+1 := by unfold n; ring
  have hm : m % 8 ≠ 1 := by unfold m; omega
  have ha : m + 2 = n^2 := by unfold m; omega
  obtain ⟨p, hp, hd, hn⟩ := factor m hm
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hs : (n : ZMod p)^2 = 2 := by
    have hz := (ZMod.natCast_eq_zero_iff m p).mpr hd
    rw [← Nat.cast_pow, ← ha, Nat.cast_add, hz, zero_add, Nat.cast_ofNat]
  have hb : B+2 < p := by
    by_contra! h
    have hd' := Nat.dvd_factorial hp.pos h
    have hz : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hd'
    rw [show n = 8*k+1 from rfl, Nat.cast_add, Nat.cast_mul, hz, mul_zero, zero_add,
      Nat.cast_one, one_pow] at hs
    have hc : (0 : ZMod p) = 1 := add_left_cancel (a := 1) (by simpa [one_add_one_eq_two] using hs)
    exact zero_ne_one hc
  refine ⟨p, hp, by omega, ?_⟩
  apply Or.resolve_left _ hn
  exact (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp ⟨n, by rw [← sq, hs]⟩

theorem one (B : ℕ) : ∃ p, Nat.Prime p ∧ B < p ∧ p % 8 = 1 :=
  Nat.exists_prime_gt_modEq_one B (by decide : 8 ≠ 0)

end DoubleOctic.Primes
