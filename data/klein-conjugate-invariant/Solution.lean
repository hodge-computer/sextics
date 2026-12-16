import Proposal.KleinOpen

/-!
# A certificate for the conjugate Klein invariant sector

The open-set checks finish the hypotheses of the double-octic lift for
the generated target, establishing `Submission.certificate` in the exact
sense of `HodgeComputer.HasCertificate`.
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

end Submission
end
