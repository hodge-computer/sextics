import Proposal.NativeFixedDeRham
import Proposal.SchemeIsoFixedDeRham
import Proposal.SchemeIsoSeparated
import Proposal.GeometricGenericOrbitAction

/-!
# Original generic incidence geometry for fixed-space transport

The weighted model is related to the incidence ambient fiber by the
published genericHodgeIso. Its original cyclic action is conjugated by
that same isomorphism. The conclusion is the literal fixed kernel on
the incidence fiber, for any cover witness used by the submission.

Prepared with OpenAI ChatGPT assistance. Development elaboration and
independent kernel replay are recorded separately from full verification.
-/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
namespace CycleQ2NativeGenericFixedH3Dimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham Module
open CycleQ2MonicGenericAmbientChart (K genericCoeff_vertex)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericOrbitAction
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_over)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField)

attribute [local instance 2000] Field.toCommRing

local instance modelSeparated : (threefold coeff).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

local instance nativeSeparated : genericAmbient.IsSeparated :=
  CycleQ2SchemeIsoSeparated.target genericHodgeIso

theorem vertex_unit : IsUnit (coeff vertexCoefficient) := by
  rw [genericCoeff_vertex]
  exact isUnit_one

theorem action_intertwines :
    genericHodgeIso.hom ≫ generator.hom =
      (modelIso coeff primitive primitive_root.pow_eq_one).hom ≫ genericHodgeIso.hom := by
  change genericHodgeIso.hom ≫ (genericHodgeIso.inv ≫ _ ≫ genericHodgeIso.hom) = _
  rw [Iso.hom_inv_id_assoc]

#print axioms action_intertwines

end CycleQ2NativeGenericFixedH3Dimension
end

#print axioms CycleQ2NativeGenericFixedH3Dimension.action_intertwines
