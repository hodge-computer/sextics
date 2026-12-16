import Proposal.KleinOpen
import HodgeComputer.Constructions.StrictCertificate.RationalDescent

/-!
# A certificate for the conjugate Klein invariant sector

The open-set checks finish the hypotheses of the double-octic lift for
the generated target, establishing `Submission.certificate` in the exact
sense of `HodgeComputer.HasCertificate`. Downstream, the shared
`StrictCertificate` descent library strengthens the same result to a
strict rational certificate with zero quotient and a `Y`-even
denominator.
Prepared with OpenAI Codex.
-/

noncomputable section

namespace KleinCertificate

open HodgeSubmission KleinInput DoubleOctic.Legal KleinOpen KleinRadix
  PolynomialEncoding.SignedExpressions KleinDiscriminant DoubleOctic.Pullback
  DoubleOctic.Tower

variable (K : Type*) [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  {r : ℂ} (hr : r^3+r^2-2*r-1 = 0)

omit [CharZero K] in
theorem inverse_nat (n : ℕ) : (n : K)⁻¹ ∈ localRing K prime_F := by
  let f : ℂ →+* K := (algebraMap R K).comp MvPolynomial.C
  have h : f ((n : ℂ)⁻¹) ∈ localRing K prime_F :=
    (localRing K prime_F).algebraMap_mem _
  rwa [map_inv₀, map_natCast] at h

include hr

omit [CharZero K] in
theorem chart_regular (j : I) : chart (input K r) j ∈ localRing K prime_F := by
  let S := localRing K prime_F
  have h (e : E) : ringEval (input K r) e / 14 ∈ S := by
    rw [div_eq_mul_inv]
    exact S.mul_mem (KleinOpen.regular K r e) (inverse_nat K 14)
  have ht (i : Fin 4) : tail (chart (input K r)) i ∈ S := by
    rw [KleinMatch.affine]
    fin_cases i
    · exact h KleinAngular.x
    · exact h KleinAngular.y
    · exact h KleinAngular.u
    · exact h KleinAngular.v
  cases j using Fin.cases with
  | zero => exact KleinOpen.regular K r KleinAngular.F
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      rw [show Fin.succ (0 : Fin 5) = (1 : I) by rfl, KleinMatch.parameter, div_eq_mul_inv]
      exact S.mul_mem (KleinOpen.regular K r KleinAngular.W) (pencil_unit hr K).2
    | succ i => exact ht i

theorem jacobian : (jac (chart (input K r))).det ≠ 0 ∧
    (jac (chart (input K r))).det⁻¹ ∈ localRing K prime_F := by
  have hj : (jac (chart (input K r))).det =
      16/7 * ringEval (input K r) KleinAngular.m * ringEval (input K r) KleinEnergy.omegaF :=
    angular_det _ _ (input_root hr K) (z5 K r) (acts K r) (cross_ne hr K) (pencil_unit hr K).1
  rw [hj]
  have hm := m_unit hr K
  have hw := omega_unit hr K
  let S := localRing K prime_F
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) hm.1) hw.1, ?_⟩
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_div, div_eq_mul_inv]
  exact S.mul_mem hw.2 (S.mul_mem hm.2 (S.mul_mem (by simp) (inverse_nat K 16)))

include K in
theorem on_open : HodgeComputer.HasCertificate F 1 A := by
  obtain ⟨hj, hu⟩ := jacobian K hr
  refine KleinCriterion.certificate (input K r) degree_F degree_A prime_F 1 (transverse hr)
    ?_ ?_ (input_root hr K) (z5 K r) (pencil_unit hr K).1 (cross_ne hr K)
    (acts K r) (chart_regular K hr) hj hu
  · rw [input, ← map_form, sextic]
  · rw [source r, map_pow, map_form]; rfl

end KleinCertificate

namespace Submission

/-- The protected q = 1 conjugate Klein invariant instance. -/
theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨r, hr⟩ := KleinOpen.root
  exact KleinCertificate.on_open (FractionRing DoubleOctic.Legal.R) hr

section StrictRational

open MvPolynomial HodgeSubmission HodgeComputer HodgeTestbed
  StrictCertificate.Axis StrictCertificate.CoeffMap
  StrictCertificate.Sign StrictCertificate.Average
  StrictCertificate.RationalDescent
  KleinRadix PolynomialEncoding.SignedExpressions

private def ratArgs : ℕ → P ℚ
  | 0 => 0
  | 1 => X 5
  | i+2 => if hi : i < 5 then X (⟨i, by omega⟩ : I) else 0

/-- The protected Klein sextic as a polynomial over `ℚ`. -/
def sexticQ : P ℚ := ringEval ratArgs KleinAngular.F

/-- The protected source `Q³` as a polynomial over `ℚ`. -/
def sourceQ : P ℚ := (X 0*X 3 + X 1*X 4 + X 2*X 5)^3

private theorem eval_ratArgs (i : ℕ) : extend ℂ (ratArgs i) = KleinInput.args 0 i := by
  match i with
  | 0 => simp [ratArgs, KleinInput.args]
  | 1 => simp [ratArgs, KleinInput.args, extend]
  | i+2 =>
    simp only [ratArgs, KleinInput.args]
    split <;> simp [extend]

private theorem eval_ratForm (e : E) :
    extend ℂ (ringEval ratArgs e) = KleinInput.form 0 e := by
  unfold KleinInput.form
  induction e <;> simp only [ringEval, eval_ratArgs, map_add, map_neg, map_sub, map_mul, map_pow,
    map_intCast, map_natCast, *]

theorem sexticQ_eq : extend ℂ sexticQ = F := (eval_ratForm _).trans (KleinInput.sextic _)

theorem sourceQ_eq : extend ℂ sourceQ = A := by
  rw [KleinInput.source 0, KleinInput.quad]
  simp only [sourceQ, extend, map_pow, map_add, map_mul, map_X]

private theorem eval_point_F : eval (StrictCertificate.Axis.point ℂ) F = 1 := by
  norm_num [F, StrictCertificate.Axis.point]

private theorem flip_sexticQ : τ sexticQ = sexticQ := by
  apply injective ℂ
  rw [extend_flip, sexticQ_eq]
  norm_num [F, map_ofNat, flip_X, weight, coeffSign]
  ring

private theorem flip_sourceQ : τ sourceQ = -sourceQ := by
  norm_num [sourceQ, τ, flip_X, weight, coeffSign]
  ring

/-- Strict rational certificate over `ℚ` with zero residual quotient,
verified over `ℂ` against the protected input. -/
theorem strict_rational :
    ∃ (j : ℕ) (D : P ℚ) (N : I → P ℚ),
      D ≠ 0 ∧ IsRelPrime sexticQ D ∧ D.IsHomogeneous j ∧
      (∀ i, (N i).IsHomogeneous (j+1)) ∧
      directional sexticQ N = sourceQ*D ∧ divergenceNumerator D N = 0 ∧
      Verify F A d q (extend ℂ D) (fun i => extend ℂ (N i)) 0 := by
  have hf : (extend ℂ sexticQ).IsHomogeneous 6 := sexticQ_eq.symm ▸ KleinInput.degree_F
  have ha : (extend ℂ sourceQ).IsHomogeneous 6 := sourceQ_eq.symm ▸ KleinInput.degree_A
  have hp : Prime (extend ℂ sexticQ) := sexticQ_eq.symm ▸ KleinInput.prime_F
  have he : eval (StrictCertificate.Axis.point ℂ) (extend ℂ sexticQ) ≠ 0 := by
    rw [sexticQ_eq, eval_point_F]; exact one_ne_zero
  have hc : HasCertificate (extend ℂ sexticQ) 1 (extend ℂ sourceQ) := by
    rw [sexticQ_eq, sourceQ_eq]; exact certificate
  simpa only [sexticQ_eq, sourceQ_eq, d, q] using
    strict_rational_of_certificate hf ha hp he hc

/-- Strict rational certificate over `ℚ` with a `Y`-even denominator and
standard block signs on the six numerators. -/
theorem even_denominator :
    ∃ (j : ℕ) (D : P ℚ) (N : I → P ℚ),
      D ≠ 0 ∧ IsRelPrime sexticQ D ∧ D.IsHomogeneous (j+j) ∧
      (∀ i, (N i).IsHomogeneous (j+j+1)) ∧ τ D = D ∧
      (∀ i, τ (N i) = if i.val < 3 then -N i else N i) ∧
      directional sexticQ N = sourceQ*D ∧ divergenceNumerator D N = 0 ∧
      Verify F A d q (extend ℂ D) (fun i => extend ℂ (N i)) 0 := by
  have hf : (extend ℂ sexticQ).IsHomogeneous 6 := sexticQ_eq.symm ▸ KleinInput.degree_F
  have ha : (extend ℂ sourceQ).IsHomogeneous 6 := sourceQ_eq.symm ▸ KleinInput.degree_A
  have hp : Prime (extend ℂ sexticQ) := sexticQ_eq.symm ▸ KleinInput.prime_F
  have he : eval (StrictCertificate.Axis.point ℂ) (extend ℂ sexticQ) ≠ 0 := by
    rw [sexticQ_eq, eval_point_F]; exact one_ne_zero
  have hc : HasCertificate (extend ℂ sexticQ) 1 (extend ℂ sourceQ) := by
    rw [sexticQ_eq, sourceQ_eq]; exact certificate
  simpa only [sexticQ_eq, sourceQ_eq, d, q] using
    even_denominator_of_certificate hf ha hp he flip_sexticQ flip_sourceQ hc

end StrictRational

end Submission
end
