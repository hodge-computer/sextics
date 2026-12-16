import Proposal.KleinPoint

/-!
# The open set needed by the lift

The entries of the chart and the inverse determinant are regular at
the generic point of F = 0. Nonvanishing at one point gives a direct
test that their denominators avoid the prime. The choice of the cubic
root is immaterial.
Prepared with OpenAI Codex.
-/

namespace KleinOpen

open HodgeSubmission KleinInput DoubleOctic.Legal KleinPoint KleinRadix KleinTangent
  PolynomialEncoding.SignedExpressions KleinMinor ResidueCalculus MvPolynomial Set

noncomputable section

theorem root : ∃ h : ℂ, h^3+h^2-2*h-1 = 0 := by
  let f : ℝ → ℝ := fun x => x^3+x^2-2*x-1
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (f 1) (f 2) by norm_num [f])
  refine ⟨r, ?_⟩
  simpa [f] using congrArg Complex.ofReal hr

theorem inc_at (r : ℂ) (j : Fin 6) (i : ℕ) :
    ringEval (args r) (inc j i) = integerPartial j (args r i) := by
  match i with
  | 0 => simp [inc, args, ringEval]
  | 1 =>
    fin_cases j <;> simp [inc, args, ringEval, pderiv_X]
  | n+2 =>
    by_cases h : n < 5
    · rw [inc, args, dite_eq_left h, integerPartial_apply, pderiv_X, Pi.single_apply]
      simp [h, Fin.ext_iff, eq_comm, apply_ite (ringEval (args r)), ringEval]
    · simp [inc, args, h, ringEval]

theorem derivative (r : ℂ) :
    form r (diff (inc 1) KleinAngular.F) = pderiv 1 F := by
  rw [← sextic r, form, diff_eval _ _ _ (inc_at r 1)]
  rfl

variable {r : ℂ} (hr : r^3+r^2-2*r-1 = 0)

include hr in
theorem avoids {q : R} (h : eval sample q ≠ 0) : ¬ F ∣ q := by
  rintro ⟨b, rfl⟩
  exact h (by rw [map_mul, on_cone hr, zero_mul])

include hr in
theorem transverse : ¬ F ∣ pderiv 1 F :=
  avoids hr (by rw [← derivative r, normal hr]; exact one_ne_zero)

include hr in
theorem factors :
    2*r^2-r+1 ≠ 0 ∧ 3-2*r^2-r ≠ 0 ∧ r^2+r+1 ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · suffices (7 : ℂ) = 0 by norm_num at this
    linear_combination (2*r-3)*hr + (4-r^2)*h
  · suffices (7 : ℂ) = 0 by norm_num at this
    linear_combination (-6*r-1)*hr + (-3*r^2-2*r+2)*h
  · suffices (7 : ℂ) = 0 by norm_num at this
    linear_combination (3*r+2)*hr + (-3*r^2-2*r+9)*h

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

def input (r : ℂ) := algebraMap R K ∘ args r

theorem acts (r : ℂ) (j : Fin 6) (i : ℕ) :
    ringEval (input K r) (inc j i) = dz K j (input K r i) := by
  rw [input, ← map_form, Function.comp_apply, dz_map, form, inc_at, integerPartial_apply]

theorem regular (r : ℂ) (e : E) :
    ringEval (input K r) e ∈ localRing K prime_F := by
  rw [input, ← map_form]
  exact (localRing K prime_F).algebraMap_mem _

include hr in
omit [IsFractionRing R K] in
theorem input_root : input K r 0 ^ 3 + input K r 0 ^ 2 - 2 * input K r 0 - 1 = 0 := by
  have ht := congrArg ((algebraMap R K).comp (C (σ := Fin 6) (R := ℂ))) hr
  simpa only [map_add, map_pow, map_mul, map_sub, map_one, map_ofNat, map_zero,
    RingHom.comp_apply, input, Function.comp_apply, args] using ht

include hr in
theorem unit (e : E) (h : eval sample (form r e) ≠ 0) :
    ringEval (input K r) e ≠ 0 ∧ (ringEval (input K r) e)⁻¹ ∈ localRing K prime_F := by
  rw [input, ← map_form]
  have he := avoids hr h
  refine ⟨?_, 1, form r e, (away_iff prime_F _).mpr he, by rw [map_one, one_mul]⟩
  exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
    fun hh => he (hh.symm ▸ dvd_zero _)

theorem z5 (r : ℂ) : input K r 1 ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (X_ne_zero _)

include hr

theorem pencil_unit : ringEval (input K r) KleinAngular.L ≠ 0 ∧
    (ringEval (input K r) KleinAngular.L)⁻¹ ∈ localRing K prime_F :=
  unit hr K _ (by rw [evaluate_L hr]; exact mul_ne_zero (by norm_num) (factors hr).1)

theorem cross_ne : ringEval (input K r) KleinAngular.c ≠ 0 :=
  (unit hr K _ (by rw [evaluate_c hr]; exact mul_ne_zero (by norm_num) (factors hr).1)).1

theorem m_unit : ringEval (input K r) KleinAngular.m ≠ 0 ∧
    (ringEval (input K r) KleinAngular.m)⁻¹ ∈ localRing K prime_F :=
  unit hr K _ (by rw [evaluate_m hr]; exact mul_ne_zero (by norm_num) (factors hr).2.1)

theorem omega_unit : ringEval (input K r) KleinEnergy.omegaF ≠ 0 ∧
    (ringEval (input K r) KleinEnergy.omegaF)⁻¹ ∈ localRing K prime_F :=
  unit hr K _ (by rw [evaluate_omega hr]; exact mul_ne_zero (by norm_num) (factors hr).2.2)

end
end KleinOpen
