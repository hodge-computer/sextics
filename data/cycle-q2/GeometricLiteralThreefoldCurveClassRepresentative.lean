import Proposal.GeometricLiteralMovingCurveDifferential
import Proposal.GeometricClosedEmbeddingCechOne
import Proposal.GeometricLiteralThreefoldCurveTestSections

/-!
# The differential of the moving curve on the twelve-open cover

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Detecting the surface Kodaira–Spencer class on the moving curve

Contract a tangent class with the canonical form of the retained cubic,
then restrict the resulting differential to the moving curve. For the
Kodaira–Spencer class of the independent ambient test this gives the
curve's actual differential class. The proof compares its native cover
with the refinement on which the moving divisor has its explicit frames.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralMovingCurveKodairaSpencer

open CategoryTheory CategoryTheory.Abelian TopologicalSpace AlgebraicGeometry
  CycleQ2FiniteCechHOne CycleQ2LiteralSheafOneClasses
  CycleQ2LiteralNativeKodairaSpencerCocycle CycleQ2LiteralNativeChernCocycle
  CycleQ2LiteralNativeGaugeSections CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralAbelJacobiContractedCocycle CycleQ2LiteralAbelJacobiMovingFaces
  CycleQ2LiteralMovingDivisorChern CycleQ2SeedSectionSheafCurveBinding
  CycleQ2ClosedEmbeddingCohomology CycleQ2LiteralMovingResidueCurve
  CycleQ2LiteralMovingCurveDifferentialNonzero CycleQ2SeedSectionAffineInjective
  CycleQ2LiteralMovingResidueClass CycleQ2LiteralMovingQuotientTrace

local instance (T : TopCat.{0}) : HasExt.{1} (T.Sheaf AddCommGrpCat.{0}) := HasExt.standard _
local instance (T : TopCat.{0}) : HasExt.{1}
    (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) := HasExt.standard _
local instance (X : Scheme.{0}) : HasExt.{1}
    (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

variable (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)

/-- Restriction of the contraction with the canonical cubic to ordinary
differentials on the original moving curve. -/
def restrictContraction : tangentAddSheaf.H' 1 ⊤ →+ (curveForms t).H' 1 ⊤ :=
  (pushHEquiv (curveToSurface t).base (curveToSurface t).isClosedEmbedding
    (curveForms t) 1).symm.toAddMonoidHom.comp
    (((Ext.mk₀ (pullbackForms t)).postcomp _ (add_zero 1)).comp
      ((Ext.mk₀ contractionMap).postcomp _ (add_zero 1)))

theorem pivotClass_eq_contracted :
    cechOneClass pivotCover pivotCover_covers pivotOne pivotOne_closed = contractedClass :=
  cechOneClass_refinement cover pivotCover parentVertex pivot_le_native cover_covers
    pivotCover_covers contractedOne contractedOne_closed

theorem restrictContraction_kodairaSpencer :
    restrictContraction t kodairaSpencerDerivedClass = curveClass t := by
  unfold curveClass
  rw [pivotClass_eq_contracted, contractedClass_eq_image]
  rfl

/-- Evaluation on the original ambient-test tangent via the actual
differential on the curve and its conormal wedge. -/
theorem differentialTrace_restrictContraction :
    differentialTrace t ht (restrictContraction t kodairaSpencerDerivedClass) =
      residueTrace t ht (residueClass t ht pivotOne pivotOne_closed) := by
  rw [restrictContraction_kodairaSpencer]
  exact congrArg (residueTrace t ht) (curveClass_residue t ht)

end CycleQ2LiteralMovingCurveKodairaSpencer
end

end

/-!
## The detected differential on the original twelve curve opens

The differential class whose residue is computed by the moving divisor
has the pullback of the twelve native surface edges as its representative
in the cohomology of the central curve itself.
-/

section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace CycleQ2LiteralThreefoldCurveClassRepresentative

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
  CycleQ2InjectiveCech CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent CycleQ2FiniteCechHOne
  CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralAbelJacobiContractedCocycle
  CycleQ2LiteralNativeGaugeSections CycleQ2LiteralMovingCurveDifferentialNonzero
  CycleQ2LiteralMovingCurveKodairaSpencer CycleQ2LiteralMovingResidueCurve
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame
  CycleQ2SeedSectionSheafCurveBinding CycleQ2LiteralNativeDifferentialSections
  CycleQ2LiteralAbelJacobiMovingFaces CycleQ2ClosedEmbeddingCechOne
open CycleQ2FiniteCechOrbitPullback (pullOne pullOne_closed edgeValue_pullOne pullTo)

local instance (Z : TopCat.{0}) : HasExt.{1} (AbSheaf Z) := HasExt.standard _
local instance (Z : Scheme.{0}) : HasExt.{1} (AbSheaf Z) := HasExt.standard _

variable (t : Fin 3 → ℂ)

def beta : One (curveForms t) (vertexOpen t) :=
  pullOne (curveToSurface t).base (pullbackForms t) cover contractedOne

theorem beta_closed : IsOneCocycle (curveForms t) (vertexOpen t) (beta t) :=
  pullOne_closed _ _ _ _ contractedOne_closed

theorem curveClass_eq_beta : curveClass t =
    cechOneClass (vertexOpen t) (vertexOpen_cover t) (beta t) (beta_closed t) := by
  let j := curveToSurface t
  let e := CycleQ2ClosedEmbeddingCohomology.pushHEquiv j.base j.isClosedEmbedding (curveForms t) 1
  let f : CycleQ2LiteralNativeChernCocycle.differentialAddSheaf.H' 1 ⊤ → (curveForms t).H' 1 ⊤ :=
    fun ξ => e.symm (ξ.comp (Ext.mk₀ (pullbackForms t)) (add_zero 1))
  exact (congrArg f pivotClass_eq_contracted).trans
    (restrict_cech j.base j.isClosedEmbedding (pullbackForms t) cover cover_covers contractedOne contractedOne_closed)

theorem beta_edge (u v : CycleQ2LiteralProjectiveIntersections.Vertex) (P : Surface.Opens)
    (hu : P ≤ cover u) (hv : P ≤ cover v) (W : (Curve t).Opens)
    (h : W ≤ (curveToSurface t) ⁻¹ᵁ P) :
    edgeValue (curveForms t) (vertexOpen t) (beta t) u v W
      (fun _ hx => hu (h hx)) (fun _ hx => hv (h hx)) =
      pullTo (curveToSurface t).base (pullbackForms t) h (contractedValue u v P hu hv) := by
  exact (edgeValue_pullOne (curveToSurface t).base (pullbackForms t) cover contractedOne u v h hu hv).trans
    (congrArg (pullTo (curveToSurface t).base (pullbackForms t) h) (edgeValue_contractedOne u v P hu hv))

end CycleQ2LiteralThreefoldCurveClassRepresentative
end

end
