import KleinStrict
import KleinSpecializeCoefficients
import KleinRationalProjection
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# A strict certificate with rational coefficients for the Klein sextic

Identify the rational input with the protected complex polynomials.
After specializing the coefficients to a number field, project a
solution with rational denominator back to the rationals.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace KleinRational

open MvPolynomial HodgeSubmission HodgeComputer HodgeTestbed
  KleinAxis KleinTransfer KleinRadix PolynomialEncoding.SignedExpressions

def args : ℕ → P ℚ
  | 0 => 0
  | 1 => X 5
  | i+2 => if hi : i < 5 then X (⟨i, by omega⟩ : I) else 0

def sextic : P ℚ := ringEval args KleinAngular.F
def source : P ℚ := (X 0*X 3 + X 1*X 4 + X 2*X 5)^3

theorem eval_args (i : ℕ) : extend ℂ (args i) = KleinInput.args 0 i := by
  match i with
  | 0 => simp [args, KleinInput.args]
  | 1 => simp [args, KleinInput.args, extend]
  | i+2 =>
    simp only [args, KleinInput.args]
    split <;> simp [extend]

theorem eval_form (e : E) :
    extend ℂ (ringEval args e) = KleinInput.form 0 e := by
  unfold KleinInput.form
  induction e <;> simp only [ringEval, eval_args, map_add, map_neg, map_sub, map_mul, map_pow,
    map_intCast, map_natCast, *]

theorem sextic_eq : extend ℂ sextic = F := (eval_form _).trans (KleinInput.sextic _)

theorem source_eq : extend ℂ source = A := by
  rw [KleinInput.source 0, KleinInput.quad]
  simp only [source, extend, map_pow, map_add, map_mul, map_X]

theorem solution : KleinStrict.Solution sextic source := by
  refine KleinSpecializeCoefficients.descend ?_ fun K _ _ _ =>
    KleinRationalProjection.descend (K := K)
  rw [sextic_eq, source_eq]
  exact KleinStrict.solution

theorem unit {p : P ℚ} (h : IsUnit (extend ℂ p)) : IsUnit p := by
  rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced,
    totalDegree_eq_zero_iff_eq_C, extend, coeff_map] at h
  rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced, totalDegree_eq_zero_iff_eq_C]
  refine ⟨isUnit_iff_ne_zero.mpr (fun hz => h.1.ne_zero (by rw [hz, map_zero])), ?_⟩
  apply injective ℂ
  rw [extend, map_C]
  exact h.2

theorem legal {D : P ℚ} (hd : KleinDivision.Fixed (axis ℚ) D) :
    IsRelPrime F (extend ℂ D) ∧ IsRelPrime sextic D := by
  have he : KleinDivision.Fixed (axis ℂ) (extend ℂ D) :=
    ⟨(map_ne_zero_iff _ (injective ℂ)).mpr hd.ne,
      by rw [← KleinMultiple.axis_extend, hd.zero, map_zero]⟩
  have hf := KleinAxis.degree KleinInput.degree_F (by rw [KleinStrict.value]; exact one_ne_zero)
  have h := KleinStrict.legal KleinInput.prime_F hf he
  refine ⟨h, fun p hp hq => unit (h ?_ (map_dvd (extend ℂ) hq))⟩
  rw [← sextic_eq]
  exact map_dvd _ hp

theorem verify {j : ℕ} {D : P ℚ} {N : I → P ℚ}
    (hd : KleinDivision.Fixed (axis ℚ) D) (hD : D.IsHomogeneous j)
    (hN : ∀ i, (N i).IsHomogeneous (j+1))
    (hn : directional sextic N = source*D) (hv : divergenceNumerator D N = 0) :
    Verify F A d q (extend ℂ D) (fun i => extend ℂ (N i)) 0 := by
  have he : KleinDivision.Fixed (axis ℂ) (extend ℂ D) :=
    ⟨(map_ne_zero_iff _ (injective ℂ)).mpr hd.ne,
      by rw [← KleinMultiple.axis_extend, hd.zero, map_zero]⟩
  have hf := KleinAxis.degree KleinInput.degree_F (by rw [KleinStrict.value]; exact one_ne_zero)
  apply KleinStrict.verify KleinInput.degree_F KleinInput.degree_A KleinInput.prime_F hf he
    (hD.map _) (fun i => (hN i).map _)
  · rw [← sextic_eq, ← source_eq, ← map_mul, ← hn]
    simp only [extend, directional, map_sum, map_mul, pderiv_map]
  · have h := congrArg (extend ℂ) hv
    simpa only [extend, divergenceNumerator, divergence, directional,
      map_sum, map_sub, map_mul, pderiv_map, map_zero] using h

/-- A rational, strict version of the protected existential goal, with
its complex scalar extension verified for the original input. -/
theorem strict_rational :
    ∃ (j : ℕ) (D : P ℚ) (N : I → P ℚ),
      D ≠ 0 ∧ IsRelPrime sextic D ∧ D.IsHomogeneous j ∧
      (∀ i, (N i).IsHomogeneous (j+1)) ∧
      directional sextic N = source*D ∧ divergenceNumerator D N = 0 ∧
      Verify F A d q (extend ℂ D) (fun i => extend ℂ (N i)) 0 := by
  obtain ⟨j, D, N, hd, hD, hN, hn, hv⟩ := solution
  exact ⟨j, D, N, hd.ne, (legal hd).2, hD, hN, hn, hv, verify hd hD hN hn hv⟩

end KleinRational
end
