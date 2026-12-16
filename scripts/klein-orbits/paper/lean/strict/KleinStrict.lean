import KleinRadialCorrection
import KleinCertificate

/-!
# Strengthening the protected theorem

A homogeneous certificate at pole one gives a strict homogeneous
certificate. The new denominator is independent of the chosen line
coordinate, a fact we retain for descent of coefficients.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace KleinStrict

open MvPolynomial KleinAxis KleinOrder KleinDivision KleinRadialCorrection
  HodgeTestbed HodgeComputer

variable {k : Type*} [Field k]

def Solution (F A : P k) : Prop :=
  ∃ (j : ℕ) (E : P k) (R : I → P k), Fixed (axis k) E ∧ E.IsHomogeneous j ∧
    (∀ i, (R i).IsHomogeneous (j+1)) ∧ directional F R = A*E ∧
    divergenceNumerator E R = 0

theorem strengthen [CharZero k] {F A D : P k} {N : I → P k} {m : ℕ}
    (hf : F.IsHomogeneous 6) (ha : A.IsHomogeneous 6) (hdeg : Degree (axis k) F 6)
    (hD : D.IsHomogeneous m) (hd : D ≠ 0) (hp : IsRelPrime F D)
    (hN : ∀ i, (N i).IsHomogeneous (m+1)) (h : F^2 ∣ clearedDefect F A D N) :
    Solution F A := by
  obtain ⟨j, E, R, he, hE, hr⟩ := KleinCut.cut hf hdeg hD hd hp hN
  have hd' := KleinDefect.carry h hp (N := N) (R := R) (E := E) (fun i => (hr i).2.2)
  have hz := KleinDefect.vanish hf ha hdeg (fun i => (hr i).2.1) he hd'
  exact ⟨j+j, den E, num E R, fixed he, corrected hf hE (fun i => (hr i).1) hz⟩

theorem of_certificate {F A : P ℂ} (hf : F.IsHomogeneous 6) (ha : A.IsHomogeneous 6)
    (he : eval (point ℂ) F ≠ 0) (h : HasCertificate F 1 A) : Solution F A := by
  obtain ⟨D, N, Q, h⟩ := h
  rw [hf.totalDegree h.hypersurface_ne_zero] at h
  apply strengthen hf ha (degree hf he) h.denominator_homogeneous h.denominator_ne_zero
    h.denominator_legal (N := N)
  · intro i
    have hi : Homogeneous (N i) ((D.totalDegree+1 : ℕ) : ℤ) := by
      convert h.numerator_homogeneous i using 1
      push_cast
      omega
    simpa using hi.isHomogeneous (by omega)
  · exact ⟨Q, by simpa [defect, clearedDefect] using h.identity⟩

theorem legal [CharZero k] {F E : P k} (hp : Prime F) (hdeg : Degree (axis k) F 6)
    (he : Fixed (axis k) E) : IsRelPrime F E :=
  hp.irreducible.isRelPrime_iff_not_dvd.mpr fun h =>
    he.ne (hdeg.vanish (finite k) he.degree.bound (by decide) h)

theorem verify {F A E : P ℂ} {R : I → P ℂ} {j : ℕ}
    (hf : F.IsHomogeneous 6) (ha : A.IsHomogeneous 6) (hp : Prime F)
    (hdeg : Degree (axis ℂ) F 6) (he : Fixed (axis ℂ) E)
    (hE : E.IsHomogeneous j) (hR : ∀ i, (R i).IsHomogeneous (j+1))
    (hn : directional F R = A*E) (hv : divergenceNumerator E R = 0) :
    Verify F A 6 1 E R 0 := by
  refine ⟨hp.ne_zero, hf, ?_, he.ne, ?_, ?_, legal hp hdeg he, ?_⟩
  · exact Homogeneous.of_isHomogeneous ha
  · rwa [hE.totalDegree he.ne]
  · intro i
    rw [hE.totalDegree he.ne]
    convert Homogeneous.of_isHomogeneous (hR i) using 1
    push_cast
    omega
  · rw [defect, hn, hv]
    ring

open HodgeSubmission

theorem value : eval (point ℂ) F = 1 := by
  norm_num [F, point]

theorem solution : Solution F A :=
  of_certificate KleinInput.degree_F KleinInput.degree_A (by rw [value]; exact one_ne_zero)
    Submission.certificate

/-- The protected proposition with the two strict identities and zero quotient. -/
theorem strict_complex :
    ∃ (D : P ℂ) (N : I → P ℂ), Verify F A 6 1 D N 0 ∧
      directional F N = A*D ∧ divergenceNumerator D N = 0 := by
  obtain ⟨_, D, N, hd, hD, hN, hn, hv⟩ := solution
  have hdeg := degree KleinInput.degree_F (by rw [value]; exact one_ne_zero)
  exact ⟨D, N, verify KleinInput.degree_F KleinInput.degree_A KleinInput.prime_F
    hdeg hd hD hN hn hv, hn, hv⟩

end KleinStrict
end
