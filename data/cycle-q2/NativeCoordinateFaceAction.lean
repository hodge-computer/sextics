import Proposal.GeometricProjectiveCoordinatePullback
import Proposal.GeometricChartSectionPullback

/-!
# Original scheme pullback on finite coordinate faces

Exact extraction of the face-preservation and face-restriction declarations
from NativeStructureTraceAction. Their original public names and actual
scheme maps are retained, so twist actions need no top-trace dependency.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeStructureTraceAction
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericOrbitAction (modelIso model_preimage_coordinate)
variable {K : Type} [Field K] (φ : CoeffRing →+* K) (z : K) (hz : z^3 = 1)
private abbrev Face (S : Finset (Fin 4)) := S.inf (coordinateOpen φ)
private abbrev g := (modelIso φ z hz).hom

/-- Every actual nonempty or empty coordinate intersection is preserved. -/
theorem preimage_face (S : Finset (Fin 4)) :
    g φ z hz ⁻¹ᵁ Face φ S = Face φ S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Face]
  | insert i S hi ih =>
    simpa only [Face,Finset.inf_insert,Scheme.Hom.preimage_inf,
      model_preimage_coordinate] using congrArg (coordinateOpen φ i ⊓ ·) ih

private theorem stable (S : Finset (Fin 4)) :
    Face φ S ≤ g φ z hz ⁻¹ᵁ Face φ S := (preimage_face φ z hz S).ge

/-- Pullback on the original scheme section rings, with the original
four-open family. -/
def facePull (S : Finset (Fin 4)) :
    Γ(threefold φ,Face φ S) →+* Γ(threefold φ,Face φ S) :=
  ((g φ z hz).appLE (Face φ S) (Face φ S) (stable φ z hz S)).hom

theorem facePull_restrict (S T : Finset (Fin 4)) (h : Face φ T ≤ Face φ S)
    (s : Γ(threefold φ,Face φ S)) :
    facePull φ z hz T ((threefold φ).presheaf.map (homOfLE h).op s) =
      (threefold φ).presheaf.map (homOfLE h).op (facePull φ z hz S s) :=
  CycleQ2ChartSectionPullback.restriction_square (g φ z hz)
    h (stable φ z hz S) h (stable φ z hz T) s

end CycleQ2NativeStructureTraceAction
end

#print axioms CycleQ2NativeStructureTraceAction.facePull_restrict
