import Proposal.NativeGenericFixedH3Geometry
import Proposal.NativeGenericWeightedFixedH3
import Proposal.NativeWeightedFixedH3Transport

/-!
# The fixed-space bound on the generic incidence threefold

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The required fixed space on the original generic incidence ambient

The four geometric column proofs supply the bound on the original
weighted model. The checked generic comparison transports that bound
onto the literal pullback-minus-identity kernel used in Solution.lean.
-/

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

/-!
## The required fixed space on the original generic incidence ambient

The four geometric column proofs supply the bound on the original
weighted model. The checked generic comparison transports that bound
onto the literal pullback-minus-identity kernel used in Solution.lean.
-/

noncomputable section
namespace CycleQ2NativeGenericFixedH3Dimension
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham Module
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericOrbitAction
open CycleQ2GenericHodgeModel (genericHodgeIso)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField)

attribute [local instance 2000] Field.toCommRing
attribute [local instance 2000] CommRing.toCommSemiring CommSemiring.toSemiring

local instance modelSeparatedForBound : (threefold coeff).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

local instance nativeSeparatedForBound : genericAmbient.IsSeparated :=
  CycleQ2SchemeIsoSeparated.target genericHodgeIso

/-- The exact original fixed kernel, with its geometric column bounds
supplied by the native residue, conormal, and trace constructions. -/
theorem required_fixed_space (coverT : Nonempty (FinAffineCover genericAmbient)) :
    Module.Finite K (LinearMap.ker
      (@H_dR_pullback K (Field.toCommRing : CommRing K)
        genericAmbient genericAmbient nativeSeparatedForBound nativeSeparatedForBound
        ambientToField ambientToField generator.hom generator_over coverT coverT 3 -
        LinearMap.id)) ∧
      finrank K (LinearMap.ker
        (@H_dR_pullback K (Field.toCommRing : CommRing K)
          genericAmbient genericAmbient nativeSeparatedForBound nativeSeparatedForBound
          ambientToField ambientToField generator.hom generator_over coverT coverT 3 -
          LinearMap.id)) ≤ 66 := by
  exact CycleQ2NativeGenericFixedH3Inferred.bound coverT

end CycleQ2NativeGenericFixedH3Dimension
end
