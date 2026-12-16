import HodgeComputer.Constructions.StrictCertificate.Strict
import HodgeComputer.Constructions.StrictCertificate.SpecializeCoefficients
import HodgeComputer.Constructions.StrictCertificate.RationalProjection
import HodgeComputer.Constructions.StrictCertificate.Average
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Rational descent and block-sign averaging for strict certificates

Given a prime rational sextic and rational source admitting a complex
pole-one certificate and transverse to the line `(1,1,0,0,0,0)`,
specialize the strict complex data to a number field via Zariski's
lemma, pass to a rational homogeneous multiple of the denominator, and
project the six numerators to `ℚ`. When the sextic is `Y`-even and the
source is `Y`-odd, averaging under the block sign produces a `Y`-even
rational denominator and block-signed rational numerators.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.RationalDescent

open MvPolynomial HodgeComputer HodgeTestbed
  StrictCertificate.Axis StrictCertificate.CoeffMap
  StrictCertificate.Strict
  StrictCertificate.Sign StrictCertificate.Average

theorem unit {p : P ℚ} (h : IsUnit (extend ℂ p)) : IsUnit p := by
  rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced,
    totalDegree_eq_zero_iff_eq_C, extend, coeff_map] at h
  rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced, totalDegree_eq_zero_iff_eq_C]
  refine ⟨isUnit_iff_ne_zero.mpr (fun hz => h.1.ne_zero (by rw [hz, map_zero])), ?_⟩
  apply injective ℂ
  rw [extend, map_C]
  exact h.2

theorem legal {sextic : P ℚ} {D : P ℚ}
    (hf : (extend ℂ sextic).IsHomogeneous 6) (hp : Prime (extend ℂ sextic))
    (he : eval (point ℂ) (extend ℂ sextic) ≠ 0)
    (hd : StrictCertificate.Division.Fixed (axis ℚ) D) :
    IsRelPrime (extend ℂ sextic) (extend ℂ D) ∧ IsRelPrime sextic D := by
  have hde : StrictCertificate.Division.Fixed (axis ℂ) (extend ℂ D) :=
    ⟨(map_ne_zero_iff _ (injective ℂ)).mpr hd.ne,
      by rw [← StrictCertificate.Multiple.axis_extend, hd.zero, map_zero]⟩
  have hdeg := degree hf he
  have h := StrictCertificate.Strict.legal hp hdeg hde
  refine ⟨h, fun p hp' hq => unit (h ?_ (map_dvd (extend ℂ) hq))⟩
  exact map_dvd _ hp'

theorem verify_rational {sextic source : P ℚ} {j : ℕ} {D : P ℚ} {N : I → P ℚ}
    (hf : (extend ℂ sextic).IsHomogeneous 6) (ha : (extend ℂ source).IsHomogeneous 6)
    (hp : Prime (extend ℂ sextic)) (he : eval (point ℂ) (extend ℂ sextic) ≠ 0)
    (hd : StrictCertificate.Division.Fixed (axis ℚ) D) (hD : D.IsHomogeneous j)
    (hN : ∀ i, (N i).IsHomogeneous (j+1))
    (hn : directional sextic N = source*D) (hv : divergenceNumerator D N = 0) :
    Verify (extend ℂ sextic) (extend ℂ source) 6 1
      (extend ℂ D) (fun i => extend ℂ (N i)) 0 := by
  have hde : StrictCertificate.Division.Fixed (axis ℂ) (extend ℂ D) :=
    ⟨(map_ne_zero_iff _ (injective ℂ)).mpr hd.ne,
      by rw [← StrictCertificate.Multiple.axis_extend, hd.zero, map_zero]⟩
  have hdeg := degree hf he
  apply StrictCertificate.Strict.verify hf ha hp hdeg hde (hD.map _) (fun i => (hN i).map _)
  · rw [← map_mul, ← hn]
    simp only [extend, directional, map_sum, map_mul, pderiv_map]
  · have h := congrArg (extend ℂ) hv
    simpa only [extend, divergenceNumerator, divergence, directional,
      map_sum, map_sub, map_mul, pderiv_map, map_zero] using h

theorem solution_of_certificate {sextic source : P ℚ}
    (hf : (extend ℂ sextic).IsHomogeneous 6) (ha : (extend ℂ source).IsHomogeneous 6)
    (he : eval (point ℂ) (extend ℂ sextic) ≠ 0)
    (hcert : HasCertificate (extend ℂ sextic) 1 (extend ℂ source)) :
    Solution sextic source :=
  StrictCertificate.SpecializeCoefficients.descend (of_certificate hf ha he hcert)
    fun K _ _ _ => StrictCertificate.RationalProjection.descend (K := K)

/-- A rational, strict version of a pole-one existence theorem, with
its complex scalar extension verified against the original input. -/
theorem strict_rational_of_certificate {sextic source : P ℚ}
    (hf : (extend ℂ sextic).IsHomogeneous 6) (ha : (extend ℂ source).IsHomogeneous 6)
    (hp : Prime (extend ℂ sextic)) (he : eval (point ℂ) (extend ℂ sextic) ≠ 0)
    (hcert : HasCertificate (extend ℂ sextic) 1 (extend ℂ source)) :
    ∃ (j : ℕ) (D : P ℚ) (N : I → P ℚ),
      D ≠ 0 ∧ IsRelPrime sextic D ∧ D.IsHomogeneous j ∧
      (∀ i, (N i).IsHomogeneous (j+1)) ∧
      directional sextic N = source*D ∧ divergenceNumerator D N = 0 ∧
      Verify (extend ℂ sextic) (extend ℂ source) 6 1
        (extend ℂ D) (fun i => extend ℂ (N i)) 0 := by
  obtain ⟨j, D, N, hd, hD, hN, hn, hv⟩ := solution_of_certificate hf ha he hcert
  exact ⟨j, D, N, hd.ne, (legal hf hp he hd).2, hD, hN, hn, hv,
    verify_rational hf ha hp he hd hD hN hn hv⟩

theorem extend_flip (p : P ℚ) : extend ℂ (flip ℚ p) = flip ℂ (extend ℂ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [flip_C, extend, map_C, flip_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have hi : extend ℂ (weight ℚ i) = weight ℂ i := by
      unfold extend weight coeffSign
      split <;> simp
    rw [map_mul, map_mul, hp, map_mul, map_mul, flip_X, map_mul, hi,
      show extend ℂ (X i) = X i from MvPolynomial.map_X _ _, flip_X]

/-- Strict rational certificate data with a denominator even under the
`Y` block sign and numerators matching the standard sign convention. -/
theorem even_denominator_of_certificate {sextic source : P ℚ}
    (hf : (extend ℂ sextic).IsHomogeneous 6) (ha : (extend ℂ source).IsHomogeneous 6)
    (hp : Prime (extend ℂ sextic)) (he : eval (point ℂ) (extend ℂ sextic) ≠ 0)
    (hF_even : τ sextic = sextic) (hA_odd : τ source = -source)
    (hcert : HasCertificate (extend ℂ sextic) 1 (extend ℂ source)) :
    ∃ (j : ℕ) (D : P ℚ) (N : I → P ℚ),
      D ≠ 0 ∧ IsRelPrime sextic D ∧ D.IsHomogeneous (j+j) ∧
      (∀ i, (N i).IsHomogeneous (j+j+1)) ∧ τ D = D ∧
      (∀ i, τ (N i) = if i.val < 3 then -N i else N i) ∧
      directional sextic N = source*D ∧ divergenceNumerator D N = 0 ∧
      Verify (extend ℂ sextic) (extend ℂ source) 6 1
        (extend ℂ D) (fun i => extend ℂ (N i)) 0 := by
  obtain ⟨j, D, N, hd, hD, hN, hn, hv⟩ := solution_of_certificate hf ha he hcert
  obtain ⟨E, R, hE_fix, hE, hR, hr, hz, hb, hs⟩ :=
    symmetrize hF_even hA_odd hd hD hN hn hv
  exact ⟨j, E, R, hE_fix.ne, (legal hf hp he hE_fix).2, hE, hR, hb, hs, hr, hz,
    verify_rational hf ha hp he hE_fix hE hR hr hz⟩

end StrictCertificate.RationalDescent
end
