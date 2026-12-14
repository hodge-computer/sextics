import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Proposal.NativeFixedDeRham
import Proposal.SchemeIsoFixedDeRham
import Proposal.GeometricGenericOrbitAction

/-!
# Equivariance of the generic threefold isomorphism

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-! Separatedness transported along an actual scheme isomorphism, with
the composition factors provided explicitly before specialization.
-/
noncomputable section
namespace CycleQ2SchemeIsoSeparated
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

theorem target {X Y : Scheme.{u}} [X.IsSeparated] (e : X ≅ Y) : Y.IsSeparated := by
  refine ⟨?_⟩
  have hi : IsSeparated e.inv := IsSeparated.isSeparated_of_mono e.inv
  have ht : IsSeparated (terminal.from X) :=
    Scheme.IsSeparated.isSeparated_terminal_from
  have hc : IsSeparated (e.inv ≫ terminal.from X) :=
    IsSeparated.stableUnderComposition.comp_mem e.inv (terminal.from X) hi ht
  exact (terminal.comp_from e.inv) ▸ hc

end CycleQ2SchemeIsoSeparated
end

/-!
## Original generic incidence geometry for fixed-space transport

The weighted model is related to the incidence ambient fiber by the
published genericHodgeIso. Its original cyclic action is conjugated by
that same isomorphism. The conclusion is the literal fixed kernel on
the incidence fiber, for any cover witness used by the submission.
-/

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

end CycleQ2NativeGenericFixedH3Dimension
end
