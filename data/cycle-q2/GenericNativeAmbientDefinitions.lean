import Proposal.GenericMonicGradientCertificate
import Proposal.GeometricIncidenceSexticModel
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Original declarations extracted for the actual generic fixed-space
comparison. Public names and mathematical definitions are retained.
Prepared with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace CycleQ2IncidenceTimeCurve
def sexticBase : Scheme := Spec (CommRingCat.of SexticRing)
end CycleQ2IncidenceTimeCurve
namespace CycleQ2LiteralIncidenceNormalizedSlice
open CycleQ2IncidenceTimeCurve
def monicBase : Scheme := Spec (CommRingCat.of MonicRing)
def toRaw : monicBase ⟶ sexticBase := Spec.map (CommRingCat.ofHom rawToMonic)
end CycleQ2LiteralIncidenceNormalizedSlice
namespace CycleQ2LiteralIncidenceCylinderMap
open CycleQ2IncidenceFamilyContainment
def universalAmbientToBase := weightedThreefoldToBase universalPoint
end CycleQ2LiteralIncidenceCylinderMap
namespace CycleQ2LiteralIncidenceRelativeCylinder
open CycleQ2IncidenceTimeCurve CycleQ2LiteralIncidenceCylinderMap
variable {B : Scheme} (i : B ⟶ sexticBase)
abbrev ambient := pullback i universalAmbientToBase
end CycleQ2LiteralIncidenceRelativeCylinder
namespace CycleQ2LiteralIncidenceRelativeCorrespondence
open CycleQ2LiteralIncidenceRelativeCylinder CycleQ2LiteralIncidenceNormalizedSlice
open CycleQ2LiteralIncidenceCylinderMap
abbrev ambientStructure : ambient toRaw ⟶ monicBase :=
  pullback.fst toRaw universalAmbientToBase
end CycleQ2LiteralIncidenceRelativeCorrespondence
namespace CycleQ2LiteralIncidenceGenericCorrespondence
open CycleQ2LiteralIncidenceNormalizedSlice CycleQ2LiteralIncidenceRelativeCorrespondence
abbrev genericField := FractionRing MonicRing

def genericPoint : Spec (CommRingCat.of genericField) ⟶ monicBase :=
  Spec.map (CommRingCat.ofHom (algebraMap MonicRing genericField))
/-- The ambient fibre and the closed graph over the generic normalized coefficients. -/
abbrev genericAmbient := pullback ambientStructure genericPoint
end CycleQ2LiteralIncidenceGenericCorrespondence
namespace CycleQ2MonicGenericAmbientChart
open CycleQ2LiteralIncidenceNormalizedSlice
abbrev basePoint : Spec (CommRingCat.of K) ⟶ monicBase :=
  Spec.map (CommRingCat.ofHom (algebraMap MonicRing K))
end CycleQ2MonicGenericAmbientChart
namespace CycleQ2NativeWeightedCover
open CycleQ2LiteralIncidenceRelativeCorrespondence CycleQ2LiteralIncidenceGenericCorrespondence
open CycleQ2MonicGenericAmbientChart (K)
abbrev ambientToField : genericAmbient ⟶ Spec (CommRingCat.of K) :=
  pullback.snd ambientStructure genericPoint
end CycleQ2NativeWeightedCover

end
