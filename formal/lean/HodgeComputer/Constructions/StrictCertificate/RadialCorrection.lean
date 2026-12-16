import HodgeComputer.Constructions.StrictCertificate.Defect

/-!
# Removing divergence by a radial correction

For a homogeneous field with zero cleared defect, subtract one sixth
of its divergence times the radial vector. We multiply the new
denominator by six so that the proof stays polynomial.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.RadialCorrection

open MvPolynomial HodgeTestbed StrictCertificate.Axis StrictCertificate.DirectionalOrder StrictCertificate.Division

variable {k : Type*} [Field k] {F A D H : P k} {N : I → P k} {m : ℕ}

theorem euler (h : H.IsHomogeneous m) :
    directional H X = (m : P k)*H := by
  unfold directional
  simpa only [mul_comm (X _), nsmul_eq_mul] using h.sum_X_mul_pderiv

theorem radial : divergence (X : I → P k) = 6 := by
  simp [divergence, I]

theorem radial_div (hD : D.IsHomogeneous m) (hH : H.IsHomogeneous m) :
    divergenceNumerator D (fun i => H*X i) = 6*D*H := by
  rw [divergenceNumerator, divergence_mul, directional_mul, euler hH, euler hD, radial]
  ring

theorem div_sub (D : P k) (N M : I → P k) :
    divergenceNumerator D (fun i => N i-M i) =
      divergenceNumerator D N - divergenceNumerator D M := by
  simp only [divergenceNumerator, directional, divergence, map_sub, mul_sub,
    Finset.sum_sub_distrib]
  ring

theorem direction_sub (F : P k) (N M : I → P k) :
    directional F (fun i => N i-M i) = directional F N - directional F M := by
  simp only [directional, mul_sub, Finset.sum_sub_distrib]

theorem homogeneous (hD : D.IsHomogeneous m) (hN : ∀ i, (N i).IsHomogeneous (m+1)) :
    (divergenceNumerator D N).IsHomogeneous (m+m) := by
  apply IsHomogeneous.sub
  · apply hD.mul
    apply IsHomogeneous.sum
    exact fun i _ => ResidueCalculus.pderiv_isHomogeneous (hN i) i
  · apply IsHomogeneous.sum
    intro i _
    cases m with
    | zero =>
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hD
      rw [hD, pderiv_C, zero_mul]
      exact isHomogeneous_zero _ _ _
    | succ m =>
      convert (ResidueCalculus.pderiv_isHomogeneous hD i).mul (hN i) using 1
      omega

def den (D : P k) := 6*D*D
def num (D : P k) (N : I → P k) (i : I) := 6*D*N i - divergenceNumerator D N*X i

theorem six (hD : D.IsHomogeneous m) : ((6 : P k)*D).IsHomogeneous m := by
  rw [← map_ofNat (C (σ := I) (R := k))]
  exact hD.C_mul _

theorem corrected (hF : F.IsHomogeneous 6) (hD : D.IsHomogeneous m)
    (hN : ∀ i, (N i).IsHomogeneous (m+1)) (h : clearedDefect F A D N = 0) :
    (den D).IsHomogeneous (m+m) ∧
    (∀ i, (num D N i).IsHomogeneous (m+m+1)) ∧
    directional F (num D N) = A*den D ∧ divergenceNumerator (den D) (num D N) = 0 := by
  have hH := homogeneous hD hN
  have hd := (six hD).mul hD
  refine ⟨hd, fun i => ?_, ?_, ?_⟩
  · rw [num, Nat.add_assoc]
    exact ((six hD).mul (hN i)).sub (by
      rw [← Nat.add_assoc]
      exact hH.mul (isHomogeneous_X _ _))
  · unfold num den
    rw [direction_sub, directional_mul, directional_mul, euler hF, Nat.cast_ofNat]
    unfold clearedDefect at h
    linear_combination -6 * h
  · unfold num den
    rw [div_sub, divergenceNumerator_mul, radial_div hd hH]
    ring

theorem fixed [CharZero k] (hD : Fixed (axis k) D) : Fixed (axis k) (den D) := by
  have h6 : Fixed (axis k) (6 : P k) := ⟨by norm_num, by
    rw [← map_ofNat (C (σ := I) (R := k))]
    exact constant (isHomogeneous_C _ _)⟩
  exact (h6.mul hD).mul hD

end StrictCertificate.RadialCorrection
end
