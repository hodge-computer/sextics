import Proposal.PhysicalField
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A first-order certificate depends only on the restriction of its field.
The target denominator and numerator can therefore be chosen on the sextic. -/

noncomputable section
namespace SymmetricSexticResidual
open MvPolynomial HodgeTestbed

private theorem changeNumerator (F A D : Poly6) (N V : Fin 6 → Poly6) :
    clearedDefect F A D (fun i => N i + F * V i) =
      clearedDefect F A D N + F ^ 2 * divergenceNumerator D V := by
  have hdir (p : Poly6) :
      directional p (fun i => N i + F * V i) = directional p N + F * directional p V := by
    rw [← directional_mul]
    simp only [directional, mul_add, Finset.sum_add_distrib]
  have hdiv : divergence (fun i => N i + F * V i) =
      divergence N + (directional F V + F * divergence V) := by
    rw [← divergence_mul]
    simp only [divergence, map_add, Finset.sum_add_distrib]
  rw [clearedDefect, divergenceNumerator, hdir, hdiv, hdir, clearedDefect,
    divergenceNumerator, divergenceNumerator]
  ring

private theorem scaleDefect (F A D H : Poly6) (N : Fin 6 → Poly6) :
    clearedDefect F A (H*D) (fun i => H * N i) = H^2 * clearedDefect F A D N := by
  rw [clearedDefect, directional_mul, divergenceNumerator_mul, clearedDefect]
  ring

/-- Replacing a normalized fraction by any homogeneous representative of its
restriction preserves the ordinary certificate, with exactly the prescribed denominator. -/
theorem verify_of_restriction {D Q : Poly6} {N : Fin 6 → Poly6}
    (hD : residueMap D ≠ 0) (he : Equations sextic source D N Q)
    {m : ℕ} (H : Poly6) (M : Fin 6 → Poly6) (hH : residueMap H ≠ 0)
    (hh : H.IsHomogeneous m) (hm : ∀ i, (M i).IsHomogeneous (m + 1))
    (h : ∀ i, residueMap (M i) = residueMap H * (residueMap (N i) / residueMap D)) :
    ∃ R, HodgeComputer.Verify (n := 5) sextic source 6 1 H M R := by
  have hrel (p : Poly6) (hp : residueMap p ≠ 0) : IsRelPrime sextic p :=
    (ResidueCalculus.legal_of_residue_ne_zero residueMap sextic p
      sextic_irreducible residueMap_eq_zero_iff hp).2
  have hdiff (i : Fin 6) : sextic ∣ D * M i - H * N i := by
    rw [← residueMap_eq_zero_iff, map_sub, map_mul, map_mul, h i]
    field_simp
    ring
  choose V hV using hdiff
  have hfun : (fun i => D * M i) = fun i => H * N i + sextic * V i := by
    funext i
    rw [← hV i]
    ring
  have hdiv : sextic ^ 2 ∣ D ^ 2 * clearedDefect sextic source H M := by
    rw [← scaleDefect, hfun, mul_comm D H, changeNumerator, scaleDefect]
    exact dvd_add (dvd_mul_of_dvd_right he.square_dvd_clearedDefect _) (dvd_mul_right _ _)
  have hhD : IsRelPrime (sextic ^ 2) (D ^ 2) := (hrel D hD).pow_left.pow_right
  obtain ⟨R,hR⟩ := hhD.dvd_of_dvd_mul_left hdiv
  have h0 : H ≠ 0 := fun hz => hH (by rw [hz, map_zero])
  refine ⟨R, sextic_prime.ne_zero, sextic_isHomogeneous, ?_, h0, ?_, ?_, hrel H hH, ?_⟩
  · simpa using HodgeComputer.Homogeneous.of_isHomogeneous source_isHomogeneous
  · rw [hh.totalDegree h0]
    exact hh
  · intro i
    rw [hh.totalDegree h0]
    convert HodgeComputer.Homogeneous.of_isHomogeneous (hm i) using 1
    push_cast
    omega
  · simpa only [HodgeComputer.defect, Nat.cast_one, one_mul, clearedDefect] using hR

private theorem eulerDirectional {P : Poly6} {d : ℕ} (hP : P.IsHomogeneous d) :
    directional P X = (d : Poly6) * P := by
  rw [directional, ← nsmul_eq_mul, ← hP.sum_X_mul_pderiv]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem radialShift (M : Fin 6 → Poly6) {D B : Poly6} {d : ℕ}
    (hD : D.IsHomogeneous d) (hB : B.IsHomogeneous d) :
    clearedDefect sextic source D (fun i => M i + B * X i) =
      clearedDefect sextic source D M := by
  have hdir (p : Poly6) :
      directional p (fun i => M i + B * X i) = directional p M + B * directional p X := by
    rw [← directional_mul]
    simp only [directional, mul_add, Finset.sum_add_distrib]
  have hdiv : divergence (fun i => M i + B * X i) =
      divergence M + (directional B X + B * divergence X) := by
    rw [← divergence_mul]
    simp only [divergence, map_add, Finset.sum_add_distrib]
  have hX : divergence (R := ℂ) (σ := Fin 6) X = 6 := by
    simp [divergence]
  rw [clearedDefect, divergenceNumerator, hdir, hdiv, hdir, clearedDefect,
    divergenceNumerator, eulerDirectional sextic_isHomogeneous,
    eulerDirectional hD, eulerDirectional hB, hX]
  push_cast
  ring

/-- It suffices to represent the field on the projective hypersurface.
An Euler multiple with degree-zero coefficient can have its own poles. -/
theorem verify_of_projective_restriction {D Q : Poly6} {N : Fin 6 → Poly6}
    (hD : residueMap D ≠ 0) (he : Equations sextic source D N Q)
    {m k : ℕ} (H : Poly6) (M : Fin 6 → Poly6) (hH : residueMap H ≠ 0)
    (hh : H.IsHomogeneous m) (hm : ∀ i, (M i).IsHomogeneous (m + 1))
    (B C : Poly6) (hb : B.IsHomogeneous k) (hc : C.IsHomogeneous k) (hC : residueMap C ≠ 0)
    (h : ∀ i, residueMap (M i) = residueMap H *
      (residueMap (N i) / residueMap D - residueMap B / residueMap C * residueMap (X i))) :
    ∃ R, HodgeComputer.Verify (n := 5) sextic source 6 1 H M R := by
  have hhc : residueMap (C * H) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hC hH
  have hh' := hc.mul hh
  have hb' := hb.mul hh
  let L : Fin 6 → Poly6 := fun i => C * M i + B * H * X i
  have hl (i : Fin 6) : (L i).IsHomogeneous (k + m + 1) := by
    apply IsHomogeneous.add
    · rw [add_assoc]
      exact hc.mul (hm i)
    · exact hb'.mul (isHomogeneous_X ℂ i)
  have hr (i : Fin 6) : residueMap (L i) = residueMap (C * H) *
      (residueMap (N i) / residueMap D) := by
    simp only [L, map_add, map_mul, h]
    field_simp
    ring
  obtain ⟨R,hR⟩ := verify_of_restriction hD he (C*H) L hhc hh' hl hr
  have hd : sextic^2 ∣ C^2 * clearedDefect sextic source H M := by
    rw [← scaleDefect, ← radialShift (fun i => C * M i) hh' hb']
    refine ⟨R, ?_⟩
    simpa only [HodgeComputer.defect, Nat.cast_one, one_mul, clearedDefect, L] using hR.identity
  have hrel (p : Poly6) (hp : residueMap p ≠ 0) : IsRelPrime sextic p :=
    (ResidueCalculus.legal_of_residue_ne_zero residueMap sextic p
      sextic_irreducible residueMap_eq_zero_iff hp).2
  have hhC : IsRelPrime (sextic ^ 2) (C ^ 2) := (hrel C hC).pow_left.pow_right
  obtain ⟨R',hR'⟩ := hhC.dvd_of_dvd_mul_left hd
  have h0 : H ≠ 0 := fun hz => hH (by rw [hz, map_zero])
  refine ⟨R', sextic_prime.ne_zero, sextic_isHomogeneous, ?_, h0, ?_, ?_, hrel H hH, ?_⟩
  · simpa using HodgeComputer.Homogeneous.of_isHomogeneous source_isHomogeneous
  · rw [hh.totalDegree h0]
    exact hh
  · intro i
    rw [hh.totalDegree h0]
    convert HodgeComputer.Homogeneous.of_isHomogeneous (hm i) using 1
    push_cast
    omega
  · simpa only [HodgeComputer.defect, Nat.cast_one, one_mul, clearedDefect] using hR'

end SymmetricSexticResidual
