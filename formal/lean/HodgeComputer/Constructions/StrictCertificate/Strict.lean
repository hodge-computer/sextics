import HodgeComputer.Verify
import HodgeComputer.Constructions.StrictCertificate.RadialCorrection
import HodgeComputer.Constructions.StrictCertificate.StrictData

/-!
# Strengthening an ordinary certificate to a strict certificate

A homogeneous certificate at pole one with a transverse direction
gives a strict homogeneous certificate with zero quotient. The new
denominator is independent of the chosen line coordinate, a fact
retained for coefficient descent to the rationals.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.Strict

open MvPolynomial StrictCertificate.Axis StrictCertificate.DirectionalOrder
  StrictCertificate.Division StrictCertificate.RadialCorrection
  HodgeTestbed HodgeComputer

variable {k : Type*} [Field k]

theorem strengthen [CharZero k] {F A D : P k} {N : I → P k} {m : ℕ}
    (hf : F.IsHomogeneous 6) (ha : A.IsHomogeneous 6) (hdeg : Degree (axis k) F 6)
    (hD : D.IsHomogeneous m) (hd : D ≠ 0) (hp : IsRelPrime F D)
    (hN : ∀ i, (N i).IsHomogeneous (m+1)) (h : F^2 ∣ clearedDefect F A D N) :
    Solution F A := by
  obtain ⟨j, E, R, he, hE, hr⟩ := StrictCertificate.Cut.cut hf hdeg hD hd hp hN
  have hd' := StrictCertificate.Defect.carry h hp (N := N) (R := R) (E := E) (fun i => (hr i).2.2)
  have hz := StrictCertificate.Defect.vanish hf ha hdeg (fun i => (hr i).2.1) he hd'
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

/-- Any complex `HasCertificate` at pole one with `eval (point ℂ) F ≠ 0`
upgrades to a strict complex certificate with zero residual quotient. -/
theorem strict_complex {F A : P ℂ} (hf : F.IsHomogeneous 6) (ha : A.IsHomogeneous 6)
    (hp : Prime F) (he : eval (point ℂ) F ≠ 0) (h : HasCertificate F 1 A) :
    ∃ (D : P ℂ) (N : I → P ℂ), Verify F A 6 1 D N 0 ∧
      directional F N = A*D ∧ divergenceNumerator D N = 0 := by
  obtain ⟨_, D, N, hd, hD, hN, hn, hv⟩ := of_certificate hf ha he h
  have hdeg := degree hf he
  exact ⟨D, N, verify hf ha hp hdeg hd hD hN hn hv, hn, hv⟩

end StrictCertificate.Strict
end
