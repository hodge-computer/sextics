import Proposal.GeometricLiteralAbelJacobiContraction
import Proposal.GeometricLiteralAbelJacobiMovingNormal
import Proposal.GeometricLiteralAbelJacobiSeedLift

/-! Smoothness of the marked curve's affine coordinate rings from its
Jacobian minor cover. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2LiteralAbelJacobiSmoothNormal

open CategoryTheory AlgebraicGeometry CycleQ2SeedConeSection
  CycleQ2LiteralAbelJacobiSeedLift CycleQ2LiteralAbelJacobiFamily
  CycleQ2SpecializedProjectiveCurve CycleQ2SpecializedCurveCoordinateChart
  CycleQ2LiteralAbelJacobiMovingNormal

attribute [local instance] CycleQ2LiteralAbelJacobiContraction.seedChartCommRing

/-- The residue chart on which the moving normal is evaluated is an actual
smooth complex algebra whenever the original seed minors cover the curve. -/
theorem seedChart_smooth_of_minors (t : Fin 3 → ℂ) (h : SeedMinorCover t) (i : Fin 4) :
    Algebra.Smooth ℂ (A t i) := by
  have hf := (smooth_neighborhood_of_seed_minors t h).1
  have hs := ((firstOrderCurve_smooth_iff_flat_and_smooth_seed t).mp hf).2
  have hc : Smooth ((specializedCoordinateAffineChart seed t i).inv ≫
      (specializedCoordinatePatch seed t i).ι ≫ specializedCurveToBase seed t) := by
    infer_instance
  rw [specializedCoordinateAffineChart_overBase] at hc
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hc)

end CycleQ2LiteralAbelJacobiSmoothNormal
end
#print axioms CycleQ2LiteralAbelJacobiSmoothNormal.seedChart_smooth_of_minors
