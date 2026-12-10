import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Order.IntermediateValue
import HodgeComputer.Constructions.FermatCover.ConicSeed

/-!
Existence of an exact characteristic-zero seed for `Coupling.split` (`α ≠ β`).
The parameter lies in `(7, 8)`, where all denominators and both Jacobian
polynomials `gEven`, `gOdd` are strictly positive. Existence uses the
intermediate value theorem on the degree-23 polynomial `f`.

From `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT assistance).
-/

noncomputable section

namespace FermatCover.Seed

def splitPoly (r : ℝ) : ℝ :=
  r ^ 23 - 14 * r ^ 22 + 86 * r ^ 21 - 290 * r ^ 20 + 520 * r ^ 19 - 199 * r ^ 18 -
  94566 * r ^ 17 + 1029405 * r ^ 16 - 5018220 * r ^ 15 + 13903481 * r ^ 14 -
  22713424 * r ^ 13 + 17780092 * r ^ 12 + 9399696 * r ^ 11 - 47299809 * r ^ 10 +
  72791853 * r ^ 9 - 73173409 * r ^ 8 + 54302525 * r ^ 7 - 30776930 * r ^ 6 +
  13325391 * r ^ 5 - 4325886 * r ^ 4 + 1016955 * r ^ 3 - 163296 * r ^ 2 + 16038 * r - 729

private theorem m_pos_of_gt_seven {r : ℝ} (hr : 7 < r) : 0 < m r := by
  have hu : 0 < r - 7 := by linarith
  have he : m r = (r - 7) ^ 4 + 24 * (r - 7) ^ 3 + 215 * (r - 7) ^ 2 +
      855 * (r - 7) + 1279 := by unfold m; ring
  rw [he]
  positivity

private theorem gEven_pos_of_gt_seven {r : ℝ} (hr : 7 < r) : 0 < gEven r := by
  have hu : 0 < r - 7 := by linarith
  have he : gEven r =
      16 * (r - 7) ^ 11 + 1152 * (r - 7) ^ 10 + 37616 * (r - 7) ^ 9 +
      735312 * (r - 7) ^ 8 + 9561508 * (r - 7) ^ 7 + 86845684 * (r - 7) ^ 6 +
      562259880 * (r - 7) ^ 5 + 2594920654 * (r - 7) ^ 4 +
      8367064363 * (r - 7) ^ 3 + 17953176796 * (r - 7) ^ 2 +
      23074297147 * (r - 7) + 13459581409 := by unfold gEven; ring
  rw [he]
  positivity

private theorem gOdd_pos_of_gt_seven {r : ℝ} (hr : 7 < r) : 0 < gOdd r := by
  have hu : 0 < r - 7 := by linarith
  have he : gOdd r =
      8 * (r - 7) ^ 11 + 568 * (r - 7) ^ 10 + 18312 * (r - 7) ^ 9 +
      353960 * (r - 7) ^ 8 + 4559408 * (r - 7) ^ 7 + 41110960 * (r - 7) ^ 6 +
      264892829 * (r - 7) ^ 5 + 1220302940 * (r - 7) ^ 4 +
      3941171329 * (r - 7) ^ 3 + 8504139347 * (r - 7) ^ 2 +
      11041457694 * (r - 7) + 6539731204 := by unfold gOdd; ring
  rw [he]
  positivity

private theorem R_pos_of_gt_seven {r : ℝ} (hr : 7 < r) : 0 < R r := by
  have hr0 : 0 < r := by linarith
  have hnum : 1 - r - r ^ 2 < 0 := by nlinarith [sq_nonneg r]
  have hden : 1 - r < 0 := by linarith
  exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr0 hnum) hden

private theorem M_pos_of_gt_seven {r : ℝ} (hr : 7 < r) : 0 < M r := by
  have hr0 : 0 < r := by linarith
  have hd : 0 < r - 1 := by linarith
  unfold M
  exact div_pos (mul_pos (sq_pos_of_pos hr0) (m_pos_of_gt_seven hr)) (sq_pos_of_pos hd)

private theorem split_exists_parameter : ∃ r : ℝ, 7 < r ∧ r < 8 ∧ splitPoly r = 0 := by
  have h7 : splitPoly 7 = -1000427543178133743 := by norm_num [splitPoly]
  have h8 : splitPoly 8 = 37662822436086419543 := by norm_num [splitPoly]
  have hc : Continuous splitPoly := by unfold splitPoly; fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (splitPoly 7) (splitPoly 8) := by
    rw [h7, h8]
    constructor <;> norm_num
  obtain ⟨r, hr, hf⟩ := intermediate_value_Icc (by norm_num : (7 : ℝ) ≤ 8) hc.continuousOn hz
  refine ⟨r, ?_, ?_, hf⟩
  · rcases lt_or_eq_of_le hr.1 with h | h
    · exact h
    · subst r; linarith
  · rcases lt_or_eq_of_le hr.2 with h | h
    · exact h
    · subst r; linarith

private theorem split_parameter_relation {r : ℝ} (hr : 7 < r) (hf : splitPoly r = 0) :
    (a r) ^ 6 / (M r * R r) + (b r) ^ 6 / (M r) ^ 3 = 1 := by
  have hr0 : r ≠ 0 := by linarith
  have hr1 : r - 1 ≠ 0 := by linarith
  have hr1' : 1 - r ≠ 0 := by linarith
  have hm : m r ≠ 0 := ne_of_gt (m_pos_of_gt_seven hr)
  have hquad : 1 - r - r ^ 2 ≠ 0 := by nlinarith [sq_nonneg r]
  unfold a b M R
  field_simp
  unfold splitPoly at hf
  unfold m
  nlinarith only [hf]

/-- Existence of a characteristic-zero conic seed for `Coupling.split`. -/
theorem exists_split_seed : Nonempty (ConicSeed .split) := by
  obtain ⟨r, hl, _, hf⟩ := split_exists_parameter
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (R r : ℂ) (by decide : 0 < 4)
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq ((M r : ℂ) / q ^ 2) (by decide : 0 < 6)
  have hR_pos := R_pos_of_gt_seven hl
  have hM_pos := M_pos_of_gt_seven hl
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hq
    exact (ne_of_gt hR_pos) (by exact_mod_cast hq.symm)
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hk
    have hM : (M r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hM_pos
    exact (div_ne_zero hM (pow_ne_zero 2 hq0)) hk.symm
  have hrel : ((a r : ℂ) / (k * q)) ^ 6 + ((b r : ℂ) / (k ^ 3 * q)) ^ 6 = 1 := by
    have hp : (a r : ℂ) ^ 6 / ((M r : ℂ) * (R r : ℂ)) +
        (b r : ℂ) ^ 6 / (M r : ℂ) ^ 3 = 1 := by
      exact_mod_cast split_parameter_relation hl hf
    have hkq : k ^ 6 * q ^ 2 = (M r : ℂ) := by
      rw [hk]
      field_simp [hq0]
    have hden1 : (k * q) ^ 6 = (M r : ℂ) * (R r : ℂ) := by
      calc
        _ = (k ^ 6 * q ^ 2) * q ^ 4 := by ring
        _ = _ := by rw [hkq, hq]
    have hden2 : (k ^ 3 * q) ^ 6 = (M r : ℂ) ^ 3 := by
      calc
        _ = (k ^ 6 * q ^ 2) ^ 3 := by ring
        _ = _ := by rw [hkq]
    simpa only [div_pow, hden1, hden2] using hp
  exact ⟨{
    r := r
    r_ne_zero := by linarith
    r_ne_one := by linarith
    gEven_ne_zero := ne_of_gt (gEven_pos_of_gt_seven hl)
    gOdd_ne_zero := ne_of_gt (gOdd_pos_of_gt_seven hl)
    q := q
    k := k
    q_ne_zero := hq0
    k_ne_zero := hk0
    q_power := hq
    k_power := hk
    baseBeta := (b r : ℂ) / (k ^ 3 * q)
    base_relation := hrel
    second_eq := rfl
  }⟩

end FermatCover.Seed
end
