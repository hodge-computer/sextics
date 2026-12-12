import Proposal.NativeGenericFixedH3Geometry
import Proposal.NativeGenericWeightedFixedH3
import Proposal.NativeWeightedFixedH3Transport

/-!
# The required fixed space on the original generic incidence ambient

The four geometric column proofs supply the bound on the original
weighted model. The checked generic comparison transports that bound
onto the literal pullback-minus-identity kernel used in Solution.lean.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeGenericFixedH3Inferred
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham Module
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericOrbitAction
open CycleQ2GenericHodgeModel (genericHodgeIso)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField)

attribute [local instance 2000] Field.toCommRing

local instance modelSeparatedForBound : (threefold coeff).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

local instance nativeSeparatedForBound : genericAmbient.IsSeparated :=
  CycleQ2SchemeIsoSeparated.target genericHodgeIso

open CycleQ2NativeGenericFixedH3Dimension (vertex_unit action_intertwines)

/-- The original ambient bound, with the inherited scalar structures
inferred directly from the checked abstract theorem. -/
abbrev bound (coverT : Nonempty (FinAffineCover genericAmbient)) :=
  let coverM : Nonempty (FinAffineCover (threefold coeff)) :=
    ⟨CycleQ2NativeFixedDeRham.coordinateCover coeff vertex_unit⟩
  CycleQ2NativeWeightedFixedH3Transport.finite_finrank_le
    (K := K) (T := genericAmbient) (τ := generator.hom)
    coeff vertex_unit CycleQ2GenericNativeCanonicalTwoHOne.chartGradientUnit
    primitive primitive_root.pow_eq_one primitive_ne_one
    (CycleQ2NativeGenericJacobianFrameImage.frame_unit 6 1)
    ambientToField genericHodgeIso CycleQ2GenericHodgeModel.genericHodgeIso_over
    generator_over action_intertwines coverM coverT

end CycleQ2NativeGenericFixedH3Inferred
end
#print axioms CycleQ2NativeGenericFixedH3Inferred.bound
