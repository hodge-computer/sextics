import Proposal.GeometricMarkedDoublePole
import Proposal.GeometricMarkedResidueSpread
import Proposal.GeometricMarkedMovingTest
import Proposal.IncidenceBasepointCharts

/-! The 33 integral double-pole representatives for the matrix columns on the universal sextic.
Each pair of gradient indices specifies one localization of the same hypersurface.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
namespace CycleQ2MarkedColumnSpread
open MvPolynomial HodgeComputer.CechDeRham CycleQ2MarkedResidueSpread CycleQ2MarkedRelativeResidue
open CycleQ2GenericSexticGradient (CoeffRing universalF)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2IncidenceEquations CycleQ2IncidenceNormalForm
open CycleQ2FermatJacobian (exponent)
open CycleQ2FermatHiggs (basisMonomial)

def upperNumerator (n : Fin 33) : P CoeffRing :=
  weightedHomogeneousComponent geometricWeight 6 (monomial (exponent (basisMonomial n)) 1)
def numerator : P CoeffRing := X 2 * X 3^3 * X 4
theorem upper_zero : upperNumerator 0 = numerator := CycleQ2MarkedDoublePole.first_monomial

abbrev upperVertexSection (n : Fin 33) (i j : Fin 5) := vertex ℂ universalF i j geometricWeight (upperNumerator n)
abbrev upperEdgeSection (n : Fin 33) (i j : Fin 5) := edge ℂ universalF i j geometricWeight (upperNumerator n)
abbrev vertexSection (i j : Fin 5) := vertex ℂ universalF i j geometricWeight numerator
abbrev edgeSection (i j : Fin 5) := edge ℂ universalF i j geometricWeight numerator

theorem upper_zero_vertex (i j : Fin 5) : upperVertexSection 0 i j = vertexSection i j :=
  congrArg (vertex ℂ universalF i j geometricWeight) upper_zero
theorem upper_zero_edge (i j : Fin 5) : upperEdgeSection 0 i j = edgeSection i j :=
  congrArg (edge ℂ universalF i j geometricWeight) upper_zero

def seedCoefficients : CoeffRing →ₐ[ℂ] ℂ := aeval (seedSexticCoefficients (57 : ℂ) Complex.I)
theorem seed_equation : MvPolynomial.map seedCoefficients.toRingHom universalF = smoothF (57 : ℂ) Complex.I := by
  rw [CycleQ2GenericSexticGradient.universalF,map_fullInvariantPolynomial]
  exact (congrArg (fullInvariantPolynomial 6) (funext (fun e => aeval_X _ e))).trans (seedSexticCoefficients_polynomial _ _)
theorem seed_numerator : MvPolynomial.map seedCoefficients.toRingHom numerator =
    CycleQ2GeometricLiteralDirection.ambientTest := by
  simp [numerator,CycleQ2GeometricLiteralDirection.ambientTest]

variable {L B : Type} [Field L] [CommRing B] [Algebra ℂ L] [Algebra L B] [Algebra ℂ B] [IsScalarTower ℂ L B]
  (e : CoeffRing →ₐ[ℂ] L) (x : Fin 5 → B) (hf : value ℂ e x universalF = 0)
  (i j : Fin 5) (hi : IsUnit (value ℂ e x (pderiv i universalF))) (hj : IsUnit (value ℂ e x (pderiv j universalF)))
local notation "g" => evaluate ℂ universalF i j e x hf hi hj
theorem upper_vertex_on_fiber (n : Fin 33) :
    relative ℂ L 3 (deRhamMap g 3 (upperVertexSection n i j)) =
      CycleQ2WeightedVertexOrientation.vertexForm L geometricWeight x (MvPolynomial.map e.toRingHom universalF)
        (MvPolynomial.map e.toRingHom (upperNumerator n)) i (Ring.inverse (value ℂ e x (pderiv i universalF))) :=
  vertex_fiber ℂ universalF i j geometricWeight (upperNumerator n) e x hf hi hj
theorem upper_edge_on_fiber (n : Fin 33) :
    relative ℂ L 2 (deRhamMap g 2 (upperEdgeSection n i j)) =
      CycleQ2WeightedCechEdges.edgeForm L geometricWeight x (fun l => Ring.inverse (value ℂ e x (pderiv l universalF)))
        (aeval x (MvPolynomial.map e.toRingHom (upperNumerator n))) i j :=
  edge_fiber ℂ universalF i j geometricWeight (upperNumerator n) e x hf hi hj

end CycleQ2MarkedColumnSpread
#print axioms CycleQ2MarkedColumnSpread.upper_vertex_on_fiber
#print axioms CycleQ2MarkedColumnSpread.upper_edge_on_fiber
#print axioms CycleQ2MarkedColumnSpread.seed_equation
