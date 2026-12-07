import Proposal.GeometricGenericOrbitAction
import Proposal.GeometricProjectiveCoordinatePullback
import Proposal.GeometricGenericDoublePoleAtlas

/-! # The sixteen gradient opens are invariant under the diagonal automorphism

On each weight-one chart, the normalized partial derivative of the invariant sextic
is an eigenvector. Its eigenvalue is a unit, so its basic open is unchanged by pullback.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2GenericOrbitAction
open AlgebraicGeometry CategoryTheory
open CycleQ2GenericDoublePoleAtlas (gradientPatch indices)
open CycleQ2MonicGenericSmooth (coeff)

/-- The physical generator preserves every open in the original sixteen-patch residue atlas. -/
theorem primitive_preimage_gradientPatch (i : Fin 16) :
    (modelIso coeff primitive primitive_root.pow_eq_one).hom ⁻¹ᵁ gradientPatch i = gradientPatch i :=
  model_preimage_gradient coeff primitive primitive_root.pow_eq_one (indices i).1 (indices i).2

end CycleQ2GenericOrbitAction
end
#print axioms CycleQ2GenericOrbitAction.primitive_preimage_gradientPatch
