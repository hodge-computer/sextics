import Proposal.GeometricProtectedPencilAtlas
import Proposal.GeometricWeightedChartPullback

/-! Restriction of the projective generic-fiber residue to the protected function field. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace CycleQ2ProtectedPencilPoint
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham MvPolynomial
open CycleQ2ProtectedPencilAtlas
open CycleQ2ProtectedPencilVertex (homogeneousCoords value vertex)
open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2PencilFiberBoundary (F spatialForm)
open CycleQ2HodgeEuler (chart chartMap dehom conePartial partial_succAbove)
open CycleQ2WeightedChartTransition
open CycleQ2AffineResidueEvaluation (specBase sectionAlg affineClass affineClass_zero_iff_exact)

private abbrev affineValue : MvPolynomial (Fin 4) F →ₐ[F] E := aeval (Fin.tail homogeneousCoords)
private theorem eval_comp : affineValue.comp (dehom (R := F) 0) = value := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.succAboveCases (0 : Fin 5) ?_ (fun j => ?_) i
  · change affineValue (dehom (0 : Fin 4) (X (0 : Fin 4).castSucc)) = value (X 0)
    rw [CycleQ2HodgeEuler.dehom_X_self, map_one, value, aeval_X]
    rfl
  · change affineValue (dehom (0 : Fin 4) (X ((0 : Fin 4).castSucc.succAbove j))) = _
    rw [CycleQ2HodgeEuler.dehom_X_succAbove]
    change aeval (Fin.tail homogeneousCoords) (X j : MvPolynomial (Fin 4) F) = value (X _)
    rw [aeval_X,value,aeval_X]
    rfl

private theorem affine_zero : affineValue (CycleQ2HodgeEuler.F coefficients 0) = 0 := by
  change affineValue (dehom 0 (CycleQ2GeometricHodgeThreefold.equation coefficients)) = _
  rw [equation_eq]
  exact (AlgHom.congr_fun eval_comp f).trans CycleQ2ProtectedPencilVertex.equation_vanishes

def chartPoint : chart coefficients 0 →ₐ[F] E :=
  Ideal.Quotient.liftₐ _ affineValue
    ((Ideal.span_singleton_le_iff_mem _).mpr (show _ ∈ RingHom.ker affineValue.toRingHom from affine_zero))

theorem eval_at (q : MvPolynomial (Fin 5) F) :
    chartPoint (chartMap coefficients 0 (dehom 0 q)) = value q := AlgHom.congr_fun eval_comp q

def point := affinePoint coefficients 0 chartPoint.toRingHom

theorem point_over : point ≫ structureMap = specBase F E := affinePoint_overBase _ _ _

private theorem normal_at : IsUnit (value (pderiv 1 f)) :=
  isUnit_iff_ne_zero.mpr fun h => by
    have e := CycleQ2ProtectedPencilVertex.inverse_gradient
    rw [h,mul_zero] at e
    exact zero_ne_one e

abbrev firstPatch : Fin cover.m := (0 : Fin 16)

theorem in_patch : ⊤ ≤ point ⁻¹ᵁ cover.open_ firstPatch := by
  apply affinePoint_le_gradient coefficients 0 chartPoint.toRingHom 0
  rw [← partial_succAbove, conePartial]
  change IsUnit (chartPoint (chartMap coefficients 0 (dehom 0 (pderiv 1 (CycleQ2GeometricHodgeThreefold.equation coefficients)))))
  rw [eval_at,equation_eq]
  exact normal_at

abbrev U := cover.open_ firstPatch
private theorem ha : U ≤ CycleQ2GeometricHodgeThreefold.coordinateOpen coefficients 0 := atlas.le_chart firstPatch
abbrev pullSections : Sec structureMap U →ₐ[F] Sec (specBase F E) ⊤ := secPullback point_over in_patch
abbrev x := atlas.x 0 U ha
abbrev u := atlas.u 0 U ha

private theorem hx (q : MvPolynomial (Fin 5) F) :
    pullSections (evaluateAlg coefficients 0 U ha q) = sectionAlg F E (value q) :=
  (affinePoint_secPullback coefficients 0 chartPoint U ha in_patch q).trans
    (congrArg (sectionAlg F E) (eval_at q))

theorem pull_coordinates : pullSections ∘ x = sectionAlg F E ∘ homogeneousCoords := by
  funext i
  rw [Function.comp_apply, Function.comp_apply]
  exact (hx (X i)).trans (congrArg (sectionAlg F E) (aeval_X homogeneousCoords i))

private abbrev qNormal := pderiv 1 (CycleQ2GeometricHodgeThreefold.equation coefficients)
private theorem hf : pullSections (evaluateAlg coefficients 0 U ha qNormal) = sectionAlg F E (value (pderiv 1 f)) := by
  exact (hx qNormal).trans (congrArg (fun z => sectionAlg F E (value (pderiv 1 z))) equation_eq)
private theorem inverse_on_patch : u 1 * evaluateAlg coefficients 0 U ha qNormal = 1 := by
  apply Ring.inverse_mul_cancel
  exact evaluate_normal_isUnit coefficients 0 U 0 (show U ≤ _ from le_rfl)
theorem pull_inverse : pullSections (u 1) = sectionAlg F E (CycleQ2ProtectedPencilVertex.normalInverse 1) := by
  apply left_inv_eq_right_inv (a := sectionAlg F E (value (pderiv 1 f)))
  · rw [← hf, ← map_mul, inverse_on_patch, map_one]
  · rw [mul_comm, ← map_mul, CycleQ2ProtectedPencilVertex.inverse_gradient, map_one]

end CycleQ2ProtectedPencilPoint
#print axioms CycleQ2ProtectedPencilPoint.pull_inverse
