import HodgeComputer.Constructions.CechDeRham.CornerTrace
import Proposal.CurveRegularFormRestriction
import Proposal.GeometricMarkedFilteredPullback
import Proposal.GeometricNativeUpperFrame
import Proposal.SharedNativeTraceLinear

/-!
# Evaluating the incidence cup on the monic model

One may restrict the parameter to a single affine open and simultaneously move the
threefold back to its monic model. On this product the column is the specific double-pole
cocycle, while the trace reads the four coordinate charts. The test below uses ordinary
forms before quotienting by the exact ones.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceTraceRow

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K genericCoeff_vertex)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2GenericHodgeModel (genericHodgeIso_over)
open CycleQ2GenericHodgeCanonicalTrace (normalGradient_span)
open CycleQ2GenericSharedCanonicalTrace (modelTrace hasCoordinateCover originalTrace)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2NativeUpperFrame (upperPolynomial upperPolynomial_homogeneous upperClass)
open CycleQ2NativeDoublePoleVertex (generic)

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated
local instance : SmoothOfRelativeDimension 3 (toBase coeff) :=
  CycleQ2MonicGenericSmooth.explicit_projective_smooth

/-- The four weight-one opens on the monic threefold, in their original order. -/
abbrev coordinates := CycleQ2SharedNativeTraceLinear.coordinateCover coeff genericCoeff_vertex

/-- No rescaling of the spatial trace is needed after pulling the column back to the model. -/
def coefficientTrace : CornerFunctional (toBase coeff) coordinates 2 2 K where
  index := CycleQ2SharedNativeTraceLinear.I coeff genericCoeff_vertex
  toLinearMap := CycleQ2SharedNativeTraceLinear.orderedSectionTrace coeff normalGradient_span
    genericCoeff_vertex
  exact := CycleQ2SharedNativeTraceLinear.orderedSectionTrace_differential coeff normalGradient_span
    genericCoeff_vertex
  face := CycleQ2SharedNativeTraceLinear.orderedSectionTrace_face coeff normalGradient_span
    genericCoeff_vertex

theorem modelTrace_eq : modelTrace = coefficientTrace.onH_dR hasCoordinateCover 5 rfl := rfl

/-- The actual first upper column on the sixteen gradient opens. -/
def column : CycleQ2DoublePoleCech.ResidueSections (toBase coeff) gradientCover :=
  CycleQ2GenericDoublePoleResidue.residueSections (generic (upperPolynomial 0))
    (upperPolynomial_homogeneous 0)

theorem upperClass_model (hT : Nonempty (FinAffineCover genericAmbient)) :
    H_dR_pullback genericHodgeIso_over hasCoordinateCover hT 3 (upperClass 0) =
      column.cohomologyClass hasCoordinateCover :=
  CycleQ2NativeGenericDoublePoleResidue.model_pullback (generic (upperPolynomial 0))
    (upperPolynomial_homogeneous 0)

end CycleQ2IncidenceTraceRow
