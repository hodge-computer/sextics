import Proposal.GeometricOrderedFaceDescent
import Proposal.GeometricMarkedColumnBoundary
import Proposal.GeometricMarkedGermDetection

/-! The ordered Cartier faces on the original marked divisor and their sign in
the native first column's closed-surface trace. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2MarkedCartierFaceSign
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
open CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent CycleQ2LiteralMovingDivisorChern
  CycleQ2LiteralAbelJacobiMovingFaces CycleQ2LiteralMovingResidueBoundary CycleQ2LiteralMovingResidueClass
  CycleQ2LiteralMovingResidueExact CycleQ2SeedSectionAffineInjective CycleQ2CanonicalCubicDiagram
  CycleQ2LiteralCotangentShortExact CycleQ2LiteralSheafOneClasses CycleQ2IncidenceFirstOrderCanonicalH2
  CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralAbelJacobiQPullbackDerived
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover CycleQ2MarkedColumnSpread

local instance (X : Scheme.{0}) : HasExt.{1}
    (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _
local instance (X : TopCat.{0}) : HasExt.{1} (X.Sheaf AddCommGrpCat.{0}) := HasExt.standard _
local instance : LinearOrder VertexIndex := LinearOrder.lift' (Fintype.equivFin VertexIndex)
  (Fintype.equivFin VertexIndex).injective

variable (t : Fin 3 → ℂ) (reg : ∀ i, ChartRegular t i)

abbrev faces := mapTwo pivotCover cubicMap (movingCup t reg)

theorem faces_closed : IsTwoCocycle (residueComplex t).X₁ pivotCover (faces t reg) := by
  obtain ⟨d,_⟩ := CycleQ2FiniteCechConnecting.exists_descent_of_lift pivotCover (residueShortExact t reg)
    pivotCover_covers (poleOne t reg pivotOne) (faces t reg) (pole_boundary t reg)
  exact d.closed pivotCover

/-- Class of the actual ordered positive-divisor faces on the marked pivot cover. -/
def positiveFaceClass : CycleQ2LiteralCotangentTrace.CanonicalH2 :=
  CycleQ2OrderedFaceDescent.sheafClass _ pivotCover (faces t reg) (faces_closed t reg) pivotCover_covers

theorem positiveFaceClass_eq :
    positiveFaceClass t reg = (3 : ℕ) • cubicH2 firstOrderWeightedCubic
      (chernDerivedClass.comp cotangentAdditiveShortExact.extClass rfl) := by
  have h := CycleQ2OrderedFaceDescent.sheafClass_connecting pivotCover (residueShortExact t reg)
    pivotCover_covers (poleOne t reg pivotOne) (faces t reg) (faces_closed t reg) (pole_boundary t reg)
  change residueConnecting t reg ⊤ (residueClass t reg pivotOne pivotOne_closed) = positiveFaceClass t reg at h
  exact h.symm.trans ((CycleQ2LiteralMovingResidueConnecting.residueConnecting_contracted t reg).trans
    (CycleQ2LiteralMovingChernTrace.movingClass_cubic_product t reg))

/-- The established native marked boundary has the opposite sign to the
positive-divisor face class represented on the original projective surface. -/
theorem marked_boundary_sign (ht : AlgebraicIndependent ℚ t) (V : parameterScheme.Opens)
    (hV : seedBasePoint ∈ V) :
    markedSurfaceBoundary t reg (timeHodge t ht V hV (qHodge V t markedClass)) = -positiveFaceClass t reg := by
  rw [positiveFaceClass_eq, marked_column_boundary t reg ht V hV]

theorem positiveFaceClass_ne_zero : positiveFaceClass t reg ≠ 0 := by
  intro h
  apply CycleQ2LiteralMovingChernTrace.movingClass_cubic_trace_ne_zero t reg
  rw [CycleQ2LiteralMovingChernTrace.movingClass_cubic_product, ← positiveFaceClass_eq t reg, h, map_zero]

/-- The same fixed face class on any finite refinement of the marked pivot cover. -/
theorem on_refinement {κ : Type} [Fintype κ] [LinearOrder κ]
    (W : κ → CycleQ2LiteralNativeDifferentialSections.Surface.Opens) (ρ : κ → VertexIndex)
    (h : ∀ i, W i ≤ pivotCover (ρ i)) (hW : iSup W = ⊤) :
    CycleQ2OrderedFaceDescent.sheafClass (residueComplex t).X₁ W
      (CycleQ2FiniteCechRefinement.restrictTwo pivotCover W ρ h (faces t reg))
      (CycleQ2FiniteCechRefinement.restrictTwo_closed pivotCover W ρ h (faces t reg) (faces_closed t reg)) hW =
        positiveFaceClass t reg :=
  CycleQ2OrderedFaceDescent.sheafClass_refinement _ pivotCover (faces t reg) (faces_closed t reg)
    W ρ h pivotCover_covers hW

private theorem native_edges : markedCochain = CycleQ2RelativeColumn.nativeMarkedColumn :=
  funext fun i => funext fun j => CycleQ2RelativeColumn.fixedEdgeComparison i j

/-- The raw native first residue column, realized on the marked gradient cover. -/
def nativeClass : CycleQ2LiteralThreefoldHodgeCech.Hodge21 :=
  CycleQ2FiniteCechHOne.cechOneClass CycleQ2MarkedGradientCover.patch CycleQ2MarkedGradientCover.cover
    CycleQ2RelativeColumn.nativeMarkedColumn (native_edges ▸ CycleQ2MarkedColumnSpread.marked_closed)

/-- Evaluating the original native column along the curve gives the signed
class of the explicit ordered faces on the marked surface. -/
theorem native_boundary_sign (ht : AlgebraicIndependent ℚ t) (V : parameterScheme.Opens)
    (hV : seedBasePoint ∈ V) :
    markedSurfaceBoundary t reg (timeHodge t ht V hV (qHodge V t nativeClass)) = -positiveFaceClass t reg := by
  have he : nativeClass = markedClass := by unfold nativeClass markedClass; congr 1; exact native_edges.symm
  rw [he, marked_boundary_sign t reg ht V hV]

end CycleQ2MarkedCartierFaceSign
end
#print axioms CycleQ2MarkedCartierFaceSign.marked_boundary_sign
#print axioms CycleQ2MarkedCartierFaceSign.positiveFaceClass_ne_zero
#print axioms CycleQ2MarkedCartierFaceSign.native_boundary_sign
