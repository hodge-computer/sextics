import Proposal.RootFrame

/-!
Clearing the four coefficients in the physical frame gives a polynomial
vector of degree 409. The trace of each linear field contributes its
constant divergence to the product rule.
-/

set_option autoImplicit false
noncomputable section
namespace Reflection408
open HodgeComputer HodgeTestbed MvPolynomial ReflectionLift

private def vector (I J B T : Poly) : Fin 6 → Poly :=
  ![X 0*I, J, C (2:ℂ)⁻¹*(X 2*T), C (3:ℂ)⁻¹*(X 3*(B+T)),
    C (6:ℂ)⁻¹*(X 4*(C 4*B+T)), X 5*I]

private theorem vector_hom (I J B T : Poly)
    (hi : Homogeneous I 408) (hj : Homogeneous J 409)
    (hb : Homogeneous B 408) (ht : Homogeneous T 408) (i : Fin 6) :
    Homogeneous (vector I J B T i) 409 := by
  have hX (j : Fin 6) : Homogeneous (X j) 1 :=
    Homogeneous.of_isHomogeneous (isHomogeneous_X _ _)
  fin_cases i
  · exact (hX 0).mul hi
  · exact hj
  · exact ((hX 2).mul ht).C_mul _
  · exact ((hX 3).mul (hb.add ht)).C_mul _
  · exact ((hX 4).mul ((hb.C_mul 4).add ht)).C_mul _
  · exact (hX 5).mul hi

private theorem φ_C_inv (c : ℂ) : φ (C c⁻¹) = (φ (C c))⁻¹ := map_inv₀ (φ.comp C) c

private theorem vector_directional (f I J B T : Poly) :
    φ (directional f (vector I J B T)) =
    φ I * E (φ f) + φ J * Y (φ f) + φ B * P (φ f) + φ T * Q (φ f) := by
  simp only [directional, vector, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, E_map, Y_map, P_map, Q_map,
    map_add, map_mul, φ_C_inv, map_ofNat, map_zero]
  norm_num
  ring

private theorem vector_divergence (I J B T : Poly) :
    φ (divergence (vector I J B T)) =
    E (φ I) + 2*φ I + Y (φ J) + P (φ B) + φ B + Q (φ T) + φ T := by
  simp only [divergence, vector, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, E_map, Y_map, P_map, Q_map,
    pderiv_mul, map_add, map_mul, φ_C_inv, map_ofNat, map_zero]
  have h4 : pderiv 4 (4 : Poly) = 0 := (pderiv 4).map_natCast 4
  norm_num [pderiv_X, Pi.single_apply, Fin.ext_iff, h4]
  ring

private theorem cleared (D F A I J B T : K) (hne : D ≠ 0)
    (hid : frameDefect E Y P Q F (I/D) (J/D) (B/D) (T/D) = A) :
    A * D^2 - D * (I * E F + J * Y F + B * P F + T * Q F) +
    F * (D * (E I + 2*I + Y J + P B + B + Q T + T) -
      (I * E D + J * Y D + B * P D + T * Q D)) = 0 := by
  rw [← hid, frameDefect]
  simp only [Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem physical (D I J B T : Poly)
    (hD : Homogeneous D 408) (hi : Homogeneous I 408) (hj : Homogeneous J 409)
    (hb : Homogeneous B 408) (ht : Homogeneous T 408)
    (hne : D ≠ 0) (hle : IsRelPrime HodgeSubmission.F D)
    (hid : frameDefect E Y P Q (φ HodgeSubmission.F)
      (φ I/φ D) (φ J/φ D) (φ B/φ D) (φ T/φ D) = φ HodgeSubmission.A) :
    HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  have hd : D.IsHomogeneous 408 := hD.isHomogeneous (by decide)
  have hd' : D.totalDegree = 408 := hd.totalDegree hne
  apply Verify.hasCertificate (d := 6) (D := D) (N := vector I J B T) (Q := 0)
  refine ⟨primeF.ne_zero, homF, ?_, hne, hd' ▸ hd, ?_, hle, ?_⟩
  · have x (i : Fin 6) : (X i : Poly).IsHomogeneous 1 := isHomogeneous_X _ _
    exact Homogeneous.of_isHomogeneous ((((x 0).pow 3).mul (x 3)).mul (x 4) |>.mul (x 5))
  · rw [hd']
    exact vector_hom I J B T hi hj hb ht
  · have hφ : φ D ≠ 0 := fun h => hne (inj (h.trans (map_zero φ).symm))
    apply inj
    simp only [defect, HodgeSubmission.q, Nat.cast_one, one_mul, mul_zero,
      divergenceNumerator, map_add, map_sub, map_mul, map_pow, map_zero]
    rw [vector_directional, vector_directional, vector_divergence]
    exact cleared _ _ _ _ _ _ _ hφ hid

end Reflection408
