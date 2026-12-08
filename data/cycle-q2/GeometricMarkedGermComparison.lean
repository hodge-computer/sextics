import Proposal.GeometricCechBoundaryRealization
import Proposal.GeometricMarkedGermClass
import Proposal.GeometricMarkedProjectiveCharts

/-! The marked cover and the actual sheaf realization of the native first-order row.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiQPullback
open CycleQ2MarkedGradientCover (Vertex idx)
open CycleQ2GenericDoublePoleAtlas (indices)
open CycleQ2IncidenceChartDerivatives (chartIndex_ne_self)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The projective gradient index associated to an original marked pivot. -/
def markedIndex (v : Vertex) : Fin 16 := indices.symm (v.1, v.1.predAbove (idx v))

theorem markedIndex_patch (v : Vertex) :
    markedToProjective ⁻¹ᵁ patch coefficients (markedIndex v) = CycleQ2MarkedGradientCover.patch v := by
  change markedToProjective ⁻¹ᵁ CycleQ2WeightedChartTransition.gradientOpen coefficients
    (indices (markedIndex v)).1 (indices (markedIndex v)).2 = _
  simp only [markedIndex, Equiv.apply_symm_apply]
  exact marked_gradient_preimage _ _ _ (Fin.succAbove_predAbove (chartIndex_ne_self v.1 v.2))

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

theorem markedGerm_patch (v : Vertex) : markedGermCover t V hV v =
    markedProjection V t hV ⁻¹ᵁ patch coefficients (markedIndex v) := by
  have proj : markedProjection V t hV = germToTime t V hV ≫ toThreefold V t ≫ markedToProjective := by
    simpa only [markedProjection, germToTime, Category.assoc] using markedToMoving_traceProjection V t hV
  rw [proj, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, markedIndex_patch]

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.markedGerm_patch

namespace CycleQ2RelativeColumn
open CategoryTheory Opposite AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialSheaf
open CycleQ2LiteralAbelJacobiQPullback CycleQ2GeometricSchemeDifferentialMap
open CycleQ2GeometricModuleLocalIso CycleQ2GeometricSheafLocalIso CycleQ2InjectiveCech
open CycleQ2ExteriorSectionNaturality CycleQ2GeometricExteriorSheaf CycleQ2ExteriorPullComposition

variable {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ))

private theorem nativeScalar (W : X.Opens) (z : ℂ) :
    algebraMap ℂ (Sec s W) z = coefficientOn X.sheaf (schemeCoefficient s) W z := rfl

/-- The native section ring maps its ordinary two-forms to the sheaf of two-forms. -/
def nativeTwoRealization (W : X.Opens) :
    deRhamSec s W 2 →+ Sections (addSheaf (forms X (schemeCoefficient s) 2)) W :=
  (exteriorSectionLift X.sheaf (schemeCoefficient s) (differentialSheaf X.sheaf (schemeCoefficient s))
    (universalDifferential X.sheaf (schemeCoefficient s)) W (RingHom.id (Sec s W)) (nativeScalar s W) 2).toAddMonoidHom

theorem nativeTwoRealization_restrict {V W : X.Opens} (h : W ≤ V) (x : deRhamSec s V 2) :
    res (addSheaf (forms X (schemeCoefficient s) 2)) h (nativeTwoRealization s V x) =
      nativeTwoRealization s W (deRhamSecRes s h 2 x) := by
  change _ = nativeTwoRealization s W (deRhamMap (secRes s h) 2 x)
  rw [CycleQ2MarkedHomogeneousLifts.map_two]
  exact exteriorSectionLift_restriction X.sheaf (schemeCoefficient s) _ (universalDifferential X.sheaf _)
    V (RingHom.id (Sec s V)) (nativeScalar s V) W h (RingHom.id (Sec s W)) (nativeScalar s W)
    (secRes s h) (fun _ => rfl) 2 x

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.nativeTwoRealization_restrict

namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2GeometricModuleLocalIso CycleQ2GeometricSheafLocalIso CycleQ2InjectiveCech
open CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent
open CycleQ2MarkedGradientCover (Vertex)
open CycleQ2LiteralAbelJacobiEvaluationGerm (germStructure germTwoForms)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
abbrev nativeGermCover := fun i => markedProjection V t hV ⁻¹ᵁ patch coefficients i

private theorem germ_over : markedProjection V t hV ≫ CycleQ2GeometricHodgeThreefold.toBase coefficients =
    germStructure t ≫ Spec.map (CommRingCat.ofHom incidenceSeed) :=
  (markedProjection_over V t hV).trans (congrArg (fun s => s ≫ _) (markedStructure_eq_germ V t hV))

abbrev nativeGermRow := fiberRow coefficients incidenceSeed (germStructure t)
  (markedProjection V t hV) (germ_over t V hV) 0

abbrev realizedGermRow := realizedRow (germStructure t) (nativeGermCover t V hV) 2
  (addSheaf (germTwoForms t)) (nativeTwoRealization (germStructure t)) (nativeGermRow t V hV)

/-- Agreement of the native two-form edges up to a vertex coboundary suffices
to rule out a native primitive on the original first-order curve. -/
theorem nativeGerm_no_boundary_of_comparison (ht : AlgebraicIndependent ℚ t)
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i)
    (g : CycleQ2FiniteCechDescent.Zero (addSheaf (germTwoForms t)) (markedGermCover t V hV))
    (hg : ∀ i j W hi hj,
      edgeValue _ (markedGermCover t V hV) (markedGermEdges t V hV) i j W hi hj =
        edgeValue _ (nativeGermCover t V hV) (realizedGermRow t V hV) (markedIndex i) (markedIndex j) W
          (hi.trans (markedGerm_patch t V hV i).le) (hj.trans (markedGerm_patch t V hV j).le) +
          (res _ hj (g j) - res _ hi (g i))) :
    ¬ ∃ x, cechDiff (germStructure t) (nativeGermCover t V hV) 2 0 x = nativeGermRow t V hV :=
  nonboundary_of_realized_comparison (germStructure t) (nativeGermCover t V hV) 2
    (addSheaf (germTwoForms t)) (nativeTwoRealization (germStructure t))
    (fun h y => nativeTwoRealization_restrict (germStructure t) h y)
    (markedGermCover t V hV) markedIndex (fun i => (markedGerm_patch t V hV i).le)
    (nativeGermRow t V hV) (markedGermEdges t V hV) (markedGerm_no_primitive t V hV ht hreg) g hg

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.nativeGerm_no_boundary_of_comparison
