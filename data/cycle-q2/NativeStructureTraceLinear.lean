import Proposal.GenericTwistTorusChart
import Proposal.GenericRelativeSectionAlgebra
import Proposal.GeometricWeightedChartSectionAlgebra

/-!
# The original native top structure trace is linear over the actual base

SOURCE-ONLY: not yet elaborated or kernel checked.

This identifies the coefficient action used by the native Laurent trace with
the structural coefficient field used by the actual relative de Rham complex.
The trace itself and its multiplication formula already exist in the pinned
proposal. No alternative trace is introduced.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeStructureTraceLinear

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham (Sec secStrHom)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2HodgeTwistAnchor (torus torus_le commonCoefficient)
open CycleQ2WeightedChartTransition (evaluate evaluate_C evaluate_C_sec)
open CycleQ2HodgeTwistTorusChart
open CycleQ2SmoothRelativeFrames (sectionCoefficients)

variable {K : Type} [Field K] (φ : CoeffRing →+* K)

/-- The map defining the old Laurent coefficient action equals the actual
relative coefficient map, on the original projective torus. -/
theorem commonCoefficient_eq_structural :
    commonCoefficient φ =
      sectionCoefficients (toBase φ) (torus φ) := by
  ext a
  have he := evaluate_C_sec φ 0 (torus φ) (torus_le φ 0) a
  change @Eq Γ(threefold φ,torus φ)
    (evaluate φ 0 (torus φ) (torus_le φ 0) (MvPolynomial.C a))
    (secStrHom (toBase φ) (torus φ) a) at he
  exact (evaluate_C φ 0 (torus φ) (torus_le φ 0) a).symm.trans he

/-- Linearity of the existing actual top-structure section trace for the
structural field action, the one entering the native de Rham module. -/
def structureTraceLinear (h : IsUnit (φ vertexCoefficient)) :
    letI : Algebra K Γ(threefold φ,torus φ) :=
      (sectionCoefficients (toBase φ) (torus φ)).toAlgebra
    Γ(threefold φ,torus φ) →ₗ[K] K := by
  letI : Algebra K Γ(threefold φ,torus φ) :=
    (sectionCoefficients (toBase φ) (torus φ)).toAlgebra
  refine
    { toFun := structureTopSectionTrace φ h
      map_add' := (structureTopSectionTrace φ h).map_add
      map_smul' := ?_ }
  intro a s
  change structureTopSectionTrace φ h
      (sectionCoefficients (toBase φ) (torus φ) a * s) =
    a * structureTopSectionTrace φ h s
  rw [← commonCoefficient_eq_structural φ]
  exact structureTopSectionTrace_mul_constant φ h a s

@[simp] theorem structureTraceLinear_apply
    (h : IsUnit (φ vertexCoefficient)) (s : Γ(threefold φ,torus φ)) :
    structureTraceLinear φ h s = structureTopSectionTrace φ h s := rfl

end CycleQ2NativeStructureTraceLinear

#print axioms CycleQ2NativeStructureTraceLinear.structureTraceLinear
