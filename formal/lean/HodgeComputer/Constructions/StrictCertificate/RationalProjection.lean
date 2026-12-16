import HodgeComputer.Constructions.StrictCertificate.Multiple
import HodgeComputer.Constructions.DoubleOctic.Projection
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear descent with the denominator fixed

Once the denominator is rational, both strict equations are linear in
the six numerators. A coefficient functional fixing one therefore
descends the equations and preserves homogeneity.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.RationalProjection

open MvPolynomial HodgeTestbed StrictCertificate.Axis DoubleOctic.Projection StrictCertificate.CoeffMap StrictCertificate.Multiple

variable {K : Type*} [Field K] [Algebra ℚ K] (l : K →ₗ[ℚ] ℚ)

theorem project_extend (h : l 1 = 1) (x : P ℚ) : project l (extend K x) = x := by
  ext a
  rw [project_coeff, extend, coeff_map, ← mul_one (algebraMap ℚ K _), ← Algebra.smul_def,
    map_smul, h, smul_eq_mul, mul_one]

theorem project_direction (x : P ℚ) (N : I → P K) :
    project l (directional (extend K x) N) = directional x (fun i => project l (N i)) := by
  simp only [directional, map_sum, extend, pderiv_map, project_mul]

theorem project_div (D : P ℚ) (N : I → P K) :
    project l (divergenceNumerator (extend K D) N) =
      divergenceNumerator D (fun i => project l (N i)) := by
  rw [divergenceNumerator, map_sub, project_direction, divergenceNumerator, extend,
    project_mul, divergence, divergence, map_sum]
  have hh (i : I) : project l (pderiv i (N i)) = pderiv i (project l (N i)) :=
    project_partial l i (N i)
  simp only [hh]

theorem project_homogeneous {j : ℕ} {p : P K} (h : p.IsHomogeneous j) :
    (project l p).IsHomogeneous j := by
  intro a ha
  apply h
  intro hz
  exact ha (by rw [project_coeff, hz, map_zero])

theorem descend [Module.Finite ℚ K] {F A : P ℚ}
    (h : StrictCertificate.Strict.Solution (extend K F) (extend K A)) : StrictCertificate.Strict.Solution F A := by
  obtain ⟨j, D, N, hd, hD, hN, hn, hv⟩ := h
  obtain ⟨s, E, H, he, hE, hH, hEq⟩ := homogeneous_multiple hd hD
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : K) ≠ 0)
  let M := fun i => H*N i
  have h₁ : directional (extend K F) M = extend K (A*E) := by
    rw [map_mul, hEq]
    unfold M
    rw [directional_mul, hn]
    ring
  have h₂ : divergenceNumerator (extend K E) M = 0 := by
    rw [hEq, mul_comm D, divergenceNumerator_mul, hv, mul_zero]
  refine ⟨j+s, E, fun i => project l (M i), he, hE, fun i => ?_, ?_, ?_⟩
  · apply project_homogeneous
    rw [show j+s+1 = s+(j+1) by omega]
    exact hH.mul (hN i)
  · rw [← project_direction, h₁, project_extend l hl]
  · rw [← project_div, h₂, map_zero]

end StrictCertificate.RationalProjection
end
