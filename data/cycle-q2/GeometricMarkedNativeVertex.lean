import Proposal.GeometricNativeDoublePoleVertex
import Proposal.GeometricMarkedChartSupport

/-! The first upper basis label on the native affine normal patch. -/
noncomputable section
namespace CycleQ2MarkedNativeVertex

open MvPolynomial CycleQ2NativeDoublePoleVertex
open CycleQ2NormalWeightedCotangent (A)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicWeightedAffineEquation (Coeff chart)
open CycleQ2NativeFrameResidue (patchPolynomial spatialNormal coefficient freeVolume)
open CycleQ2NativeNormalResidue (Patch)
open CycleQ2GenericWeightedSpatialDenominator (universalAffine)
open CycleQ2MarkedChartSupport (regularForm chartTest chartTest_eq)
open CycleQ2WeightedPoleJets (normalNumerator normalNumerator_succ normalNumerator_zero)

def numerator : poly := weightedHomogeneousComponent ![1, 1, 1, 1, 2] 6
  (monomial (CycleQ2FermatJacobian.exponent (CycleQ2FermatHiggs.basisMonomial 0)) (1 : Coeff))

theorem numerator_homogeneous : numerator.IsWeightedHomogeneous ![1, 1, 1, 1, 2] 6 :=
  weightedHomogeneousComponent_mem _ _ _

theorem chart_numerator : chart numerator = chartTest := rfl

private theorem normal_chartTest {R : Type} [CommRing R] : pderiv 0 (chartTest (R := R)) = 0 := by
  rw [chartTest_eq]
  norm_num [Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply, Fin.ext_iff]

/-- The existing marked-class chart test is exactly the actual first projective
vertex on the generic sextic, with the native orientation and Hessian sign. -/
theorem regular_vertex (g : A) :
    CycleQ2WeightedVertexOrientation.vertexForm K CycleQ2GeometricIncidenceProj.geometricWeight
      (coords g) (generic sextic) (generic numerator) 1 (inverseNormal g) =
      regularForm (K := K) (patchPolynomial g) universalAffine (inverseNormal g) := by
  refine (vertex_eq_frame g numerator).trans ?_
  rw [chart_numerator]
  change (patchPolynomial g (normalNumerator 1 chartTest) * (inverseNormal g)^3) • _ = _
  rw [normalNumerator_succ 0, normalNumerator_zero]
  simp only [HoldoutConstruction.integerPartial_apply, normal_chartTest, mul_zero,
    Nat.zero_add, Nat.cast_one, one_mul, zero_sub, map_neg, map_mul, regularForm]
  rfl

end CycleQ2MarkedNativeVertex

#print axioms CycleQ2MarkedNativeVertex.regular_vertex
