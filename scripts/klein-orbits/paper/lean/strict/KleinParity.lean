import KleinAverage
import KleinRational

/-!
# A rational Klein certificate with the block sign

The denominator is even in Y. The first three numerator entries are
odd and the last three are even. The strict identities hold over ℚ
and the scalar extension is a certificate for the protected input.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace KleinParity

open MvPolynomial HodgeSubmission HodgeComputer HodgeTestbed KleinAxis
  KleinCoeffMap KleinRational KleinSign KleinAverage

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

theorem flip_F : τ sextic = sextic := by
  apply injective ℂ
  rw [extend_flip, sextic_eq]
  norm_num [F, map_ofNat, flip_X, weight, coeffSign]
  ring

theorem flip_A : τ source = -source := by
  norm_num [source, τ, flip_X, weight, coeffSign]
  ring

/-- Strict rational data with a denominator even under the Y block sign. -/
theorem even_denominator :
    ∃ (j : ℕ) (D : P ℚ) (N : I → P ℚ),
      D ≠ 0 ∧ IsRelPrime sextic D ∧ D.IsHomogeneous (j+j) ∧
      (∀ i, (N i).IsHomogeneous (j+j+1)) ∧ τ D = D ∧
      (∀ i, τ (N i) = if i.val < 3 then -N i else N i) ∧
      directional sextic N = source*D ∧ divergenceNumerator D N = 0 ∧
      Verify F A d q (extend ℂ D) (fun i => extend ℂ (N i)) 0 := by
  obtain ⟨j, D, N, hd, hD, hN, hn, hv⟩ := KleinRational.solution
  obtain ⟨E, R, he, hE, hR, hr, hz, hb, hs⟩ := symmetrize flip_F flip_A hd hD hN hn hv
  exact ⟨j, E, R, he.ne, (legal he).2, hE, hR, hb, hs, hr, hz, verify he hE hR hr hz⟩

end KleinParity
end
