import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import HodgeComputer.Constructions.ResidueCalculus.Piola

/-!
# Deck characters of the sixth-root cover

The square and fourth power transform by nontrivial characters for a
suitable choice of multiplier. In the ambient field two choices of the
sixth root suffice to remove an inverse fourth-power term.

The root calculation is from the common cover descent of `fqlx` and
`benediamond` with OpenAI assistance. The ambient argument was prepared
with OpenAI Codex assistance.
-/

namespace FermatCover
open ResidueCalculus

/-- A deck multiplier acting nontrivially on both the square and fourth power. -/
theorem exists_nontrivial_sixth_root :
    ∃ z : ℂ, z ^ 6 = 1 ∧ z ≠ 0 ∧ z ^ 4 ≠ 1 ∧ z ^ 2 ≠ 1 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (show 0 < 2 by decide)
  let z := (s - 1) / 2
  have hq : z ^ 2 + z + 1 = 0 := by
    dsimp [z]
    linear_combination hs / 4
  have h3 : z ^ 3 = 1 := by linear_combination (z - 1) * hq
  have h0 : z ≠ 0 := by intro hz; simp [hz] at h3
  have h1 : z ≠ 1 := by intro hz; norm_num [hz] at hq
  refine ⟨z, ?_, h0, ?_, ?_⟩
  · rw [show 6 = 3 * 2 by decide, pow_mul, h3, one_pow]
  · intro h4
    apply h1
    calc
      z = z ^ 3 * z := by rw [h3, one_mul]
      _ = z ^ 4 := by ring
      _ = 1 := h4
  · intro h2
    have hz2 : z = -2 := by linear_combination hq - h2
    rw [hz2] at h3
    norm_num at h3

namespace Ambient

/-- Cancel the inverse fourth-power term by changing T to ζT. -/
theorem cancel {L : Type} [Field L] [CharZero L]
    (D : Fin 6 → Derivation ℤ L L) (T y u ζ : L)
    (hz : ζ^6 = 1) (hz0 : ζ ≠ 0) (hz4 : ζ^4 ≠ 1)
    (hc : ∀ i, D i ζ = 0)
    (h : ∀ s : L, s^6 = T^6 → ∃ w, fieldDivergence D w = u * (1 - y^4 / s^4)) :
    ∃ w, fieldDivergence D w = u := by
  obtain ⟨v, hv⟩ := h T rfl
  obtain ⟨w, hw⟩ := h (ζ * T) (by rw [mul_pow, hz, one_mul])
  have h4 (i) : D i (ζ^4) = 0 := by simp [Derivation.leibniz_pow, hc]
  have hd (i) : D i (1 - ζ^4)⁻¹ = 0 := by simp [Derivation.leibniz_inv, h4]
  refine ⟨fun i => (1 - ζ^4)⁻¹ * (v i - ζ^4 * w i), ?_⟩
  rw [fieldDivergence_smul]
  simp only [hd, mul_zero, Finset.sum_const_zero, zero_add]
  have he : fieldDivergence D (fun i => v i - ζ^4 * w i) =
      fieldDivergence D v - ζ^4 * fieldDivergence D w := by
    simp only [fieldDivergence, map_sub, Derivation.leibniz, smul_eq_mul, h4,
      mul_zero, add_zero, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [he, hv, hw, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp [sub_ne_zero.mpr (Ne.symm hz4)]
  ring

end Ambient
end FermatCover
