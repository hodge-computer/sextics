import Proposal.PowerTwist

/-!
# From ordinary divergence to the normalized connection

The public family has coefficient one on p⁶. Scaling all its independent
parameters by six gives six times the normalized family. At the fourth
pole this changes the given divergence by a constant multiple.
-/

namespace Power.Family
open MvPolynomial Power.Grading Power.Labels Power.Normal DoubleOctic.Directions
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

theorem family_six (r : Base → K) :
    family (fun i ↦ 6 * r i) = 6 * normalized r := by
  have h (i : Fin 6) : (6 : Poly K) * (C ((period i : K)⁻¹) * X i ^ period i) = X i ^ 6 := by
    rw [← mul_assoc, show (6 : Poly K) = C (6 : K) from (map_ofNat _ _).symm, ← map_mul,
      show (period i : K) = 6 by norm_num [period, cap], mul_inv_cancel₀ (by norm_num),
      map_one, one_mul]
    rfl
  have g (a : Exp) (c : K) : (6 : Poly K) * monomial a c = monomial a (6 * c) := by
    rw [show (6 : Poly K) = C (6 : K) from (map_ofNat _ _).symm, ← smul_eq_C_mul,
      smul_monomial, smul_eq_mul]
  simp only [family, normalized, perturb, fermat, mul_add, Finset.mul_sum, h, g]

theorem six_normalized (r : Base → K) : family r = 6 * normalized (fun i ↦ r i / 6) := by
  have h (i : Base) : 6 * (r i / 6) = r i := by field_simp
  simpa only [h] using family_six (fun i ↦ r i / 6)

theorem universal_six {L : Type} [Field L] [CharZero L] [Algebra (MvPolynomial Base ℚ) L] :
    universalForm L = 6 * genericForm L := family_six _

theorem gradient_six (f : Poly K) : gradient (6 * f) = gradient f := by
  have h (i : Fin 6) : partialD K i (6 * f) = 6 * partialD K i f := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul (partialD K i) 6 f
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change partialD K i (6 * f) ∈ gradient f
    rw [h]
    exact Ideal.mul_mem_left _ _ (derivative_mem _ i)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hm := Ideal.mul_mem_left _ (C ((6 : K)⁻¹)) (derivative_mem (6 * f) i)
    rwa [h, ← mul_assoc, show (6 : Poly K) = C (6 : K) from (map_ofNat _ _).symm,
      ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul] at hm

theorem pure_family (r : Base → K) : Pure degree (family r) := by
  rw [six_normalized]
  have hc := pure_C (6 : K)
  rw [map_ofNat] at hc
  simpa using hc.mul (pure_normalized (fun i ↦ r i / 6))

theorem pure_universalForm {L : Type} [Field L] [CharZero L] [Algebra (MvPolynomial Base ℚ) L] :
    Pure degree (universalForm L) := pure_family _

theorem universal_radical {L : Type} [Field L] [CharZero L] [Algebra (MvPolynomial Base ℚ) L]
    [IsFractionRing (MvPolynomial Base ℚ) L] :
    (gradient (universalForm L)).radical =
      RingHom.ker (DoubleOctic.Parameters.zeroEval L (Fin 6)).toRingHom := by
  rw [universal_six, gradient_six]
  exact radical _ (at_zero DoubleOctic.Differential.free) pure_genericForm

end
end Power.Family

namespace Power.Twist
open MvPolynomial TwistedDeRham Power.Family Power.Grading Power.Labels
noncomputable section

private theorem from_current {F : Type*} [Field F] {D : Fin 6 → Derivation ℤ F F}
    {H P : F} (hH : H ≠ 0) (w : Fin 6 → F) (hw : (∑ i, D i (w i)) = P / H ^ 4) :
    TwistedExact 1 D H (symb 1 H 3 P) := by
  rw [symb, mul_div_assoc]
  apply TwistedExact.scale _ _ (fun i => d_rise (D i) 1 3)
  refine ⟨fun i => H * w i, ?_⟩
  have hop (i : Fin 6) : op 1 H (D i) (H * w i) = H * D i (w i) := by
    rw [op_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Rat.cast_one]
    field_simp
    exact add_sub_cancel_right _ _
  simp only [hop, ← Finset.mul_sum, hw]
  field_simp

variable {K : Type} [Field K] [CharZero K] [Algebra (MvPolynomial Base ℚ) K]
  [IsFractionRing (MvPolynomial Base ℚ) K] {F : Type*} [Field F] [CharZero F]
  [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

theorem raw_seed (seed : Seed K F) :
    ∃ G : Poly K, Pure (18, 1, 0) G ∧ G ∉ gradient (genericForm K) ∧
      Exact K (generic K F) (letter (generic K F) 3 G) := by
  obtain ⟨G, hp, hn, w, he⟩ := seed
  rw [universal_six, gradient_six] at hn
  rw [universal_six, map_mul, map_ofNat] at he
  refine ⟨G, hp, hn, from_current generic_ne (fun i ↦ inc F (6 : K) ^ 4 * w i) ?_⟩
  have hc (i : Fin 6) : dx K F i (inc F (6 : K) ^ 4) = 0 := by
    rw [← map_pow, dx_inc]
  simp only [Derivation.leibniz, hc, mul_zero, add_zero, smul_eq_mul, ← Finset.mul_sum]
  rw [show (∑ i, dx K F i (w i)) = _ from he, map_ofNat, generic]
  field_simp

end
end Power.Twist
