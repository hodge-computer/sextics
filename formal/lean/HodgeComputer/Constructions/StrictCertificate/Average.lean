import HodgeComputer.Constructions.StrictCertificate.Sign

/-!
# Averaging a strict rational certificate under the block sign

Choose a common, invariant denominator before subtracting the transformed
field. A factor two in the new denominator clears the average.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.Average

open MvPolynomial HodgeTestbed StrictCertificate.Axis StrictCertificate.Division StrictCertificate.Sign
  StrictCertificate.RadialCorrection

abbrev Q := P ℚ
abbrev τ := flip ℚ

def oddPart (R : I → Q) (i : I) := R i - act ℚ R i

theorem sign (R : I → Q) (i : I) : act ℚ (oddPart R) i = -oddPart R i := by
  change weight ℚ i * τ (R i - act ℚ R i) = -(R i - act ℚ R i)
  rw [map_sub, mul_sub, show weight ℚ i * τ (act ℚ R i) = R i from twice_act ℚ R i]
  change act ℚ R i - R i = _
  ring

variable {F A E : Q} {R : I → Q} {j : ℕ}

theorem twice_den (D : Q) (N : I → Q) :
    divergenceNumerator (2*D) N = 2*divergenceNumerator D N := by
  have h : directional (2 : Q) N = 0 := by
    rw [← map_ofNat (C (σ := I) (R := ℚ))]
    simp only [directional, pderiv_C, zero_mul, Finset.sum_const_zero]
  rw [divergenceNumerator, directional_product, h, divergenceNumerator]
  ring

theorem normal (hf : τ F = F) (ha : τ A = -A) (he : τ E = E)
    (hn : directional F R = A*E) : directional F (oddPart R) = A*(2*E) := by
  have h := StrictCertificate.Sign.normal ℚ F R
  rw [hf, hn, map_mul, ha, he] at h
  unfold oddPart
  rw [direction_sub, hn, h]
  ring

theorem div (he : τ E = E) (hv : divergenceNumerator E R = 0) :
    divergenceNumerator (2*E) (oddPart R) = 0 := by
  have h := StrictCertificate.Sign.divnum ℚ E R
  rw [he, hv, map_zero] at h
  unfold oddPart
  rw [twice_den, div_sub, hv, h, sub_zero, mul_zero]

theorem parity (R : I → Q) (i : I) :
    τ (oddPart R i) = if i.val < 3 then -oddPart R i else oddPart R i := by
  have h := sign R i
  rw [act, weight, coeffSign] at h
  by_cases hi : i.val < 3 <;> simpa [hi, τ] using h

theorem symmetrize {D : Q} {N : I → Q} (hf : τ F = F) (ha : τ A = -A)
    (hd : Fixed (axis ℚ) D) (hD : D.IsHomogeneous j)
    (hN : ∀ i, (N i).IsHomogeneous (j+1))
    (hn : directional F N = A*D) (hv : divergenceNumerator D N = 0) :
    ∃ (E : Q) (R : I → Q), Fixed (axis ℚ) E ∧ E.IsHomogeneous (j+j) ∧
      (∀ i, (R i).IsHomogeneous (j+j+1)) ∧ directional F R = A*E ∧
      divergenceNumerator E R = 0 ∧ τ E = E ∧
      ∀ i, τ (R i) = if i.val < 3 then -R i else R i := by
  let B := τ D * D
  let M := fun i => τ D * N i
  have hb : Fixed (axis ℚ) B := (StrictCertificate.Sign.fixed hd).mul hd
  have hB : B.IsHomogeneous (j+j) := (StrictCertificate.Sign.homogeneous hD).mul hD
  have hM (i : I) : (M i).IsHomogeneous (j+j+1) := by
    rw [Nat.add_assoc]
    exact (StrictCertificate.Sign.homogeneous hD).mul (hN i)
  have hb' : τ B = B := by
    unfold B τ
    rw [map_mul, twice, mul_comm]
  have hn' : directional F M = A*B := by
    unfold M B
    rw [directional_mul, hn]
    ring
  have hv' : divergenceNumerator B M = 0 := by
    unfold B M
    rw [divergenceNumerator_mul, hv, mul_zero]
  have h2 : Fixed (axis ℚ) (2 : Q) := ⟨by norm_num, by
    rw [← map_ofNat (C (σ := I) (R := ℚ))]
    exact constant (isHomogeneous_C _ _)⟩
  refine ⟨2*B, oddPart M, h2.mul hb, ?_,
    fun i => (hM i).sub (act_homogeneous hM i), normal hf ha hb' hn', div hb' hv',
    ?_, parity M⟩
  · rw [← map_ofNat (C (σ := I) (R := ℚ))]
    exact hB.C_mul _
  · rw [map_mul, hb', map_ofNat]

end StrictCertificate.Average
end
