import Proposal.GeometricCurveNormalContraction
import Proposal.GeometricLiteralAbelJacobiEvaluationFiberSectionsContraction
import Proposal.GeometricLiteralAbelJacobiEvaluationVelocity

/-!
# Independence of tangent evaluation from the choice of time lift

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Independence of the time lift on affine opens of the moving curve

On an affine open of the infinitesimal moving curve, its closed fibre is
obtained by dividing its coordinate ring by epsilon. Two velocities that
evaluate epsilon to one agree on that entire ideal. Their difference
descends to the closed smooth curve, where the exterior square of the
cotangent module vanishes. Consequently the two evaluations agree on
every two-form of the infinitesimal family over this affine open.
-/

noncomputable section
namespace CycleQ2LiteralAbelJacobiEvaluationOverlap

open scoped DualNumber TensorProduct
open CategoryTheory AlgebraicGeometry
open CycleQ2LiteralAbelJacobiContraction CycleQ2CurveNormalContraction

section Quotient

variable {S C : Type} [CommRing S] [CommRing C] [Algebra ℂ S] [Algebra ℂ C]
  [Algebra S C] [IsScalarTower ℂ S C]

/-- On a common closed curve, the epsilon normalization determines evaluation on every two-form. -/
theorem contract_eq_of_epsilon (e : S) (hs : Function.Surjective (algebraMap S C))
    (hk : RingHom.ker (algebraMap S C) = Ideal.span {e})
    [Subsingleton (⋀[C]^2 (KaehlerDifferential ℂ C))]
    (v w : Derivation ℂ S C) (hv : v e = 1) (hw : w e = 1) :
    contractRestrict v = contractRestrict w := by
  apply contractRestrict_eq_of_normal_eq v w hs
  apply LinearMap.ext
  intro z
  obtain ⟨p, rfl⟩ := (RingHom.ker (algebraMap S C)).toCotangent_surjective z
  rw [normalComponent_equation, normalComponent_equation]
  have he : algebraMap S C e = 0 := (le_of_eq hk.symm) (Ideal.subset_span (Set.mem_singleton e))
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp ((le_of_eq hk) p.property)
  rw [ha, v.leibniz, w.leibniz, Algebra.smul_def e, Algebra.smul_def e, he, zero_mul, zero_mul, hv, hw]

end Quotient

end CycleQ2LiteralAbelJacobiEvaluationOverlap
end

/-!
## Independence of the normalized velocity on an affine germ open

Sections of the first-order curve and its seed carry the complex coefficients
used by the projective differential sheaves. On each affine open, two velocities
normalized on the time parameter induce the same contraction in these rings.
-/

noncomputable section

namespace CycleQ2LiteralAbelJacobiEvaluationFiberVelocity

open AlgebraicGeometry CycleQ2FirstOrderCurve
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiEvaluationOverlap
  CycleQ2LiteralAbelJacobiEvaluationFiberSections CycleQ2LiteralAbelJacobiEvaluationFiberSectionsContraction
  CycleQ2LiteralAbelJacobiEvaluationVelocity CycleQ2LiteralAbelJacobiEvaluationSeedForms

attribute [local instance] CycleQ2LiteralAbelJacobiEvaluationVelocity.germAlgebra
  CycleQ2LiteralAbelJacobiEvaluationVelocity.seedSectionAlgebra
  CycleQ2LiteralAbelJacobiEvaluationVelocity.reductionOn

variable (t : Fin 3 → ℂ) (W : (firstOrderCurve t).Opens)

attribute [local instance] sectionTower

private theorem seedAlgebra_eq : targetComplexAlgebra t W = seedSectionAlgebra t W := by
  apply Algebra.algebra_ext
  intro c
  change seedCoefficient t W c = CycleQ2GeometricDifferentialSheaf.coefficientOn
    (CycleQ2SpecializedProjectiveCurve.specializedCurve CycleQ2SeedConeSection.seed t).sheaf
    (CycleQ2LiteralMovingResidueAdjunction.AffineFrame.curveCoefficient t)
    (CycleQ2FirstOrderCurveSeedFiber.seedCurveToFirstOrderCurve t ⁻¹ᵁ W) c
  rw [CycleQ2LiteralMovingResidueAdjunction.AffineFrame.curveCoefficient, curve_structure]
  rfl

/-- The actual chart-section algebras with the original projective complex coefficients. -/
theorem contraction_unique (hW : IsAffineOpen W) (ht : AlgebraicIndependent ℚ t)
    (v w : Derivation ℂ (GermRing t W) (SeedRing t W))
    (hv : v (epsilonSection t W) = 1) (hw : w (epsilonSection t W) = 1) :
    contractRestrict v = contractRestrict w := by
  have : Subsingleton (⋀[SeedRing t W]^2 (KaehlerDifferential ℂ (SeedRing t W))) := by
    rw [← seedAlgebra_eq t W]
    exact seed_sections_exterior_two t W hW ht
  exact contract_eq_of_epsilon (epsilonSection t W) (restriction_surjective t W hW)
    (restriction_kernel t W hW) v w hv hw

end CycleQ2LiteralAbelJacobiEvaluationFiberVelocity
end
