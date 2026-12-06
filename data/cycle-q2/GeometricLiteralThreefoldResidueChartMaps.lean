import Proposal.GeometricLiteralThreefoldResidueMinors
import Proposal.GeometricFixedOverlapCharts

/-!
# The two hypersurface chart maps on a fixed-sextic overlap

Both ambient coordinate evaluations descend to the fixed sextic on the
same overlap algebra. The ambient differential of each equation is the
sum of its actual partial derivatives times the restricted coordinate
differentials. The weighted chart change scales this conormal by the
sixth power of the inverse overlap coordinate.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldResidueChartMaps

open MvPolynomial CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralThreefoldResidueFrame
  CycleQ2LiteralThreefoldResidueCoordinates
open scoped TensorProduct

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable (S : Type) [CommRing S] [Algebra R S]

@[simp] theorem chartMap_gradient (i : Fin 4) (x : Option (Fin 3) → R)
    (hx : algebraMap R S (aeval x (seedF i)) = 0) (l : Fin 4) :
    chartMap S i x hx (gradient i l) =
      algebraMap R S (aeval x (pderiv ((_root_.finSuccEquiv 3) l) (seedF i))) := rfl

/-- The four ambient differentials restricted to the fixed hypersurface.
These live in the scalar extension of the ambient module. -/
def restrictedDifferentials (x : Option (Fin 3) → R) (l : Fin 4) :
    S ⊗[R] KaehlerDifferential ℂ R :=
  (1 : S) ⊗ₜ[R] KaehlerDifferential.D ℂ R (x ((_root_.finSuccEquiv 3) l))

/-- Passing to the intrinsic cotangent module recovers the differential
of the actual quotient-chart coordinate. -/
theorem map_restrictedDifferentials [Algebra ℂ S] [IsScalarTower ℂ R S] (i : Fin 4)
    (x : Option (Fin 3) → R) (hx : algebraMap R S (aeval x (seedF i)) = 0) (l : Fin 4) :
    KaehlerDifferential.mapBaseChange ℂ R S (restrictedDifferentials S x l) =
      CycleQ2LiteralThreefoldResidueMinors.coordinateForm i (chartMapAlgHom S i x hx) l := by
  rw [restrictedDifferentials, KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  apply congrArg (KaehlerDifferential.D ℂ S)
  exact (chartMap_coordinate S i x hx _).symm

theorem chartConormal_gradient (i : Fin 4) (x : Option (Fin 3) → R)
    (hx : algebraMap R S (aeval x (seedF i)) = 0) :
    (1 : S) ⊗ₜ[R] KaehlerDifferential.D ℂ R (aeval x (seedF i)) =
      ∑ l : Fin 4, chartMap S i x hx (gradient i l) • restrictedDifferentials S x l := by
  rw [CycleQ2LiteralThreefoldResidueMinors.differential_polynomial (aeval x), TensorProduct.tmul_sum]
  rw [← Equiv.sum_comp (_root_.finSuccEquiv 3) (fun j => (1 : S) ⊗ₜ[R]
    ((aeval x (pderiv j (seedF i))) • KaehlerDifferential.D ℂ R (aeval x (X j))))]
  apply Finset.sum_congr rfl
  intro j _
  rw [TensorProduct.tmul_smul, chartMap_gradient]
  simp only [restrictedDifferentials, aeval_X, IsScalarTower.algebraMap_smul]

variable (i : Fin 4) (k : Fin 3) (B : Type) [CommRing B] [Algebra (AmbientOverlap k) B]

/-- The gradient rows in the coordinate orders of the two original affine
charts represent ambient conormals differing by the chart factor. -/
theorem overlap_gradient_change (hf : algebraMap (AmbientOverlap k) B
    (aeval (overlapCoordinates k) (seedF i)) = 0) :
    let j := i.succAbove k
    let x := overlapCoordinates k
    let t := overlapInverse k
    let y := changedCoordinate i j x t
    (∑ l : Fin 4, chartMap B j y (targetEquation_zero i k B hf) (gradient j l) •
      restrictedDifferentials B y l) =
      (algebraMap (AmbientOverlap k) B t)^6 •
        (∑ l : Fin 4, chartMap B i x hf (gradient i l) • restrictedDifferentials B x l) := by
  dsimp only
  rw [← chartConormal_gradient, ← chartConormal_gradient]
  exact conormal_change i (i.succAbove k) (overlapCoordinates k) (overlapInverse k)
    (by simpa only [Fin.insertNth_apply_succAbove] using overlapInverse_mul k)
    _ (CycleQ2GeometricIncidenceProj.pointEquationF_homogeneous _) hf

end CycleQ2LiteralThreefoldResidueChartMaps
end

#print axioms CycleQ2LiteralThreefoldResidueChartMaps.chartMapAlgHom
#print axioms CycleQ2LiteralThreefoldResidueChartMaps.chartConormal_gradient
#print axioms CycleQ2LiteralThreefoldResidueChartMaps.overlap_gradient_change
#print axioms CycleQ2LiteralThreefoldResidueChartMaps.fixedSourceMap_eq
