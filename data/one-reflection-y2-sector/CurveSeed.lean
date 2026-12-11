import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Order.IntermediateValue
import HodgeComputer.Constructions.FermatCover.ConicSeed

/-!
An exact characteristic-zero seed for `FermatCover.Coupling.paired` on the
one-reflection quotient (`β = α`).

Adapted for `one-reflection-y2-sector` from `fqlx`'s accepted Fermat-cover
conic family (prepared with OpenAI ChatGPT assistance). The members with equal
coupling coefficients form the roots of the degree-8 polynomial `g`, which has
a root in `(-13, -12)` where all denominators and both Jacobian polynomials
`gEven`, `gOdd` are sign-definite. Adaptation prepared with Claude Code
assistance for `DiamondJM`.
-/

noncomputable section

namespace OneReflectionSeed

open FermatCover FermatCover.Seed

/-- The members of the conic family whose two coupling coefficients coincide. -/
def g (r : ℝ) : ℝ :=
  r ^ 8 + 7 * r ^ 7 - 58 * r ^ 6 + 149 * r ^ 5 - 178 * r ^ 4 + 115 * r ^ 3 -
  44 * r ^ 2 + 10 * r - 1

private theorem m_pos {r : ℝ} (hr : r < -12) : 0 < m r := by
  have hu : 0 < -12 - r := by linarith
  have he : m r = (-12 - r) ^ 4 + 52 * (-12 - r) ^ 3 + 1013 * (-12 - r) ^ 2 +
      8759 * (-12 - r) + 28354 := by unfold m; ring
  rw [he]
  positivity

private theorem gEven_neg {r : ℝ} (hr : r < -12) : gEven r < 0 := by
  have hu : 0 < -12 - r := by linarith
  have he : gEven r =
      -(16 * (-12 - r) ^ 11 + 2192 * (-12 - r) ^ 10 + 136416 * (-12 - r) ^ 9 +
      5090544 * (-12 - r) ^ 8 + 126558340 * (-12 - r) ^ 7 + 2201052768 * (-12 - r) ^ 6 +
      27324568596 * (-12 - r) ^ 5 + 242133834850 * (-12 - r) ^ 4 +
      1500925474335 * (-12 - r) ^ 3 + 6198277334931 * (-12 - r) ^ 2 +
      15347215258480 * (-12 - r) + 17260636595663) := by unfold gEven; ring
  rw [he, neg_lt_zero]
  positivity

private theorem gOdd_neg {r : ℝ} (hr : r < -12) : gOdd r < 0 := by
  have hu : 0 < -12 - r := by linarith
  have he : gOdd r =
      -(8 * (-12 - r) ^ 11 + 1104 * (-12 - r) ^ 10 + 69232 * (-12 - r) ^ 9 +
      2604112 * (-12 - r) ^ 8 + 65278240 * (-12 - r) ^ 7 + 1145004320 * (-12 - r) ^ 6 +
      14339540461 * (-12 - r) ^ 5 + 128215108903 * (-12 - r) ^ 4 +
      802107007547 * (-12 - r) ^ 3 + 3343590558276 * (-12 - r) ^ 2 +
      8358193880792 * (-12 - r) + 9491727662881) := by unfold gOdd; ring
  rw [he, neg_lt_zero]
  positivity

private theorem exists_parameter : ∃ r : ℝ, -13 < r ∧ r < -12 ∧ g r = 0 := by
  have h13 : g (-13) = 35869443 := by norm_num [g]
  have h12 : g (-12) = -35000185 := by norm_num [g]
  have hc : Continuous g := by unfold g; fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (g (-12)) (g (-13)) := by
    rw [h12, h13]
    constructor <;> norm_num
  obtain ⟨r, hr, hg⟩ := intermediate_value_Icc' (by norm_num : (-13 : ℝ) ≤ -12)
    hc.continuousOn hz
  refine ⟨r, ?_, ?_, hg⟩
  · rcases lt_or_eq_of_le hr.1 with h | h
    · exact h
    · subst r; linarith
  · rcases lt_or_eq_of_le hr.2 with h | h
    · exact h
    · subst r; linarith

private theorem M_pos {r : ℝ} (hr : r < -12) : 0 < M r := by
  have hr0 : r ≠ 0 := by linarith
  have hd : r - 1 ≠ 0 := by linarith
  unfold M
  exact div_pos (mul_pos (by positivity) (m_pos hr)) (by positivity)

private theorem parameter_relation {r : ℝ} (hr : r < -12) (hg : g r = 0) :
    (M r) ^ 2 = R r * (1 - r) ^ 6 := by
  have h1 : r - 1 ≠ 0 := by linarith
  have h2 : 1 - r ≠ 0 := by linarith
  have key : r ^ 3 * (m r) ^ 2 = (1 - r - r ^ 2) * (1 - r) ^ 9 := by
    unfold g at hg
    unfold m
    linear_combination hg
  unfold M R
  rw [div_pow, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 h1)) h2]
  linear_combination r * (1 - r) * key

/-- Existence of a characteristic-zero conic seed for `Coupling.paired`. -/
theorem exists_paired_seed : Nonempty (ConicSeed .paired) := by
  obtain ⟨r, _, hu, hg⟩ := exists_parameter
  have hM : (M r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (M_pos hu)
  have h1r : (1 - r : ℝ) ≠ 0 := by linarith
  have h1 : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast h1r
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq ((M r : ℂ) / (1 - (r : ℂ)) ^ 3) (by decide : 0 < 2)
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (1 - (r : ℂ)) (by decide : 0 < 2)
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hq
    exact (div_ne_zero hM (pow_ne_zero 3 h1)) hq.symm
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hk
    exact h1 hk.symm
  have hrel : ((M r : ℂ)) ^ 2 = (R r : ℂ) * (1 - (r : ℂ)) ^ 6 := by
    exact_mod_cast parameter_relation hu hg
  have hq4 : q ^ 4 = (R r : ℂ) := by
    calc
      q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = ((M r : ℂ) / (1 - (r : ℂ)) ^ 3) ^ 2 := by rw [hq]
      _ = (R r : ℂ) := by
        rw [div_pow, hrel]
        field_simp
  have hk6 : k ^ 6 = (M r : ℂ) / q ^ 2 := by
    calc
      k ^ 6 = (k ^ 2) ^ 3 := by ring
      _ = (1 - (r : ℂ)) ^ 3 := by rw [hk]
      _ = (M r : ℂ) / q ^ 2 := by
        rw [hq]
        field_simp
  obtain ⟨bb, hbb⟩ := IsAlgClosed.exists_pow_nat_eq (1 - ((a r : ℂ) / (k * q)) ^ 6) (by decide : 0 < 6)
  have hsecond : ((a r : ℂ) / (k * q)) = (b r : ℂ) / (k ^ 3 * q) := by
    have hab : (a r : ℂ) * (1 - (r : ℂ)) = (b r : ℂ) := by
      have h : a r * (1 - r) = b r := by
        unfold a b
        field_simp
      exact_mod_cast h
    rw [div_eq_div_iff (mul_ne_zero hk0 hq0) (mul_ne_zero (pow_ne_zero 3 hk0) hq0)]
    linear_combination (a r : ℂ) * k * q * hk + (k * q) * hab
  exact ⟨{
    r := r
    r_ne_zero := by linarith
    r_ne_one := by linarith
    gEven_ne_zero := ne_of_lt (gEven_neg hu)
    gOdd_ne_zero := ne_of_lt (gOdd_neg hu)
    q := q
    k := k
    q_ne_zero := hq0
    k_ne_zero := hk0
    q_power := hq4
    k_power := hk6
    baseBeta := bb
    base_relation := by rw [hbb]; ring
    second_eq := hsecond
  }⟩

end OneReflectionSeed
end
