import Proposal.GeometricCartierResidueClasses
import Proposal.GeometricLiteralThreefoldCurvePairing
import Proposal.GeometricLiteralThreefoldSurfaceAdjunction

/-!
# The marked coefficient of the signed graph residue

Evaluate the first projective test class on the marked tangent. The boundary
of the resulting graph residue on the common Cartier cover is the negative
of the moving Chern class paired with the retained cubic. Taking the next
boundary on the threefold gives a nonzero ambient Laurent coefficient.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2MarkedCoefficient

open CategoryTheory AlgebraicGeometry
open CycleQ2CartierResidueComparison CycleQ2CartierCommonCover
open CycleQ2FiniteCechHOne (cechOneClass)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2LiteralAbelJacobiEvaluationDerived (timeHodge)
open CycleQ2LiteralAbelJacobiQPullbackDerived (qHodge)
open CycleQ2MarkedGradientCover (projectiveTestClass projectiveTestClass_eq)
open CycleQ2LiteralThreefoldCurvePairing (signed_class trace_of_signed_class)
open CycleQ2LiteralMovingCurveDifferentialNonzero
open CycleQ2LiteralMovingResidueExact (residueConnecting)
open CycleQ2LiteralMovingResidueConnecting (residueConnecting_contracted)
open CycleQ2LiteralMovingDivisorChern (movingClass)
open CycleQ2LiteralCotangentShortExact (cotangentAdditiveShortExact)
open CycleQ2CanonicalCubicDiagram (cubicH2)
open CycleQ2IncidenceFirstOrderCanonicalH2 (firstOrderWeightedCubic)
open CycleQ2LiteralCubicCanonicalRestriction (surfaceGysin)
open CycleQ2LiteralCubicProjectiveCocycle (ambientResidueTrace marked_surfaceGysin_ne_zero)

local instance (X : TopCat.{0}) : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf X) := HasExt.standard _

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) (reg : ∀ i, ChartRegular t i)

theorem marked_trace :
    differentialTrace t reg (timeHodge t ht V hV (qHodge V t projectiveTestClass)) =
      -differentialTrace t reg (curveClass t) ∧
    differentialTrace t reg (timeHodge t ht V hV (qHodge V t projectiveTestClass)) ≠ 0 := by
  rw [projectiveTestClass_eq]
  exact trace_of_signed_class t ht V hV reg (signed_class t ht V hV)

/-- The surface class of the signed residue on the marked Cartier cover. -/
def markedBoundary :=
  residueConnecting t reg ⊤
    (cechOneClass closedOpen closed_cover (signedGraphResidue t ht V hV reg)
      (signedGraphResidue_closed t ht V hV reg))

theorem markedBoundary_eq :
    markedBoundary t ht V hV reg =
      -cubicH2 firstOrderWeightedCubic
        ((movingClass t reg).comp cotangentAdditiveShortExact.extClass rfl) := by
  have h := signedGraphResidue_class_eq_marked_column t ht V hV reg
  rw [projectiveTestClass_eq, signed_class t ht V hV, map_neg] at h
  erw [CategoryTheory.Abelian.Ext.neg_comp, curveClass_residue t reg] at h
  exact (congrArg (residueConnecting t reg ⊤) h).trans
    ((map_neg (residueConnecting t reg ⊤) _).trans
      (congrArg Neg.neg (residueConnecting_contracted t reg)))

/-- The ordered Laurent coefficient after the curve and surface residue boundaries. -/
def markedCoefficient : ℂ :=
  ambientResidueTrace (surfaceGysin (markedBoundary t ht V hV reg))

theorem markedCoefficient_ne_zero : markedCoefficient t ht V hV reg ≠ 0 := by
  unfold markedCoefficient
  erw [markedBoundary_eq, map_neg surfaceGysin, map_neg ambientResidueTrace]
  apply neg_ne_zero.mpr
  intro hz
  exact marked_surfaceGysin_ne_zero t reg
    (ambientResidueTrace.injective (hz.trans (map_zero _).symm))

end CycleQ2MarkedCoefficient
end

#print axioms CycleQ2MarkedCoefficient.marked_trace
#print axioms CycleQ2MarkedCoefficient.markedCoefficient_ne_zero
