import HodgeComputer.Constructions.EllipticPoints.OpenRing
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Smooth affine opens for comparison

Off w = 0 the cyclic chart is standard étale over the polynomial ring
in the four base coordinates. Every further principal localization is
smooth of finite presentation over the complex numbers.
-/

noncomputable section
namespace EllipticPoints.Affine
open Polynomial CyclicCover.Skew

def etalePair : StandardEtalePair Poly where
  f := J
  monic_f := monic_X_pow_sub_C _ (by decide)
  g := X
  cond := by
    refine ⟨C (algebraMap ℂ Poly (6:ℂ)⁻¹),0,5,?_⟩
    rw [J, derivative_sub, derivative_X_pow, derivative_C, sub_zero, mul_zero, add_zero,
      mul_right_comm, ← map_mul]
    have he : (↑(6 : ℕ) : Poly) * algebraMap ℂ Poly (6:ℂ)⁻¹ = 1 := by
      rw [← map_natCast (algebraMap ℂ Poly), ← map_mul]
      norm_num
    rw [he, map_one, one_mul]

theorem chart_etale : Algebra.Etale Poly U :=
  Algebra.Etale.of_equiv etalePair.equivAwayAdjoinRoot

theorem chart_smooth : Algebra.Smooth ℂ U := by
  let : Algebra.Etale Poly U := chart_etale
  let : Algebra.Smooth ℂ Poly := {}
  exact Algebra.Smooth.comp ℂ Poly U

theorem away_smooth (t : U) : Algebra.Smooth ℂ (Localization.Away t) := by
  let : Algebra.Smooth ℂ U := chart_smooth
  let : Algebra.Smooth U (Localization.Away t) := Algebra.Smooth.of_isLocalization_Away t
  exact Algebra.Smooth.comp ℂ U _

theorem away_finite_type (t : U) : Algebra.FiniteType ℂ (Localization.Away t) := by
  let := away_smooth t
  infer_instance

end EllipticPoints.Affine
