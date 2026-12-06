import Proposal.GeometricWeightedVertexOrientation
import Proposal.GeometricLiteralThreefoldDeformedCocycle

/-!
# The marked test on the weight-two normal

Compare the fixed marked and projective residue vertices on the four opens
where the weight-two variable is a valid normal coordinate. See solution.md.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2MarkedNormalOrientation

open MvPolynomial KaehlerDifferential HodgeComputer.CechDeRham
open CycleQ2WeightedHorizontal
open CycleQ2WeightedEdgeOrientation (signed)
open CycleQ2WeightedVertexOrientation (vertexForm vertexOdd)
open CycleQ2DoublePoleWeights (vertex)

/-- On a weight-one chart, omitting the last homogeneous coordinate from
the Euler volume leaves the three spatial coordinates with the chart sign. -/
theorem last_normal_volume (k : Type) {A : Type} [Field k] [CommRing A] [Algebra k A]
    (x : Fin 5 → A) (w : Fin 5 → ℕ) (a : Fin 4) (hw : w a.castSucc = 1)
    (hx : x a.castSucc = 1) :
    chartForm k w x 0 [1,2,3] =
      (-1 : A)^a.val • exteriorPower.ιMulti A 3
        (fun j => D k A (x (a.succAbove j).castSucc)) := by
  apply Subtype.ext
  change horizontal _ _ _ = (-1 : A)^a.val • ExteriorAlgebra.ιMulti A 3 _
  fin_cases a <;>
    simp [horizontal, wedge, ExteriorAlgebra.ιMulti_apply, Matrix.vecTail, Fin.succAbove,
      Fin.castSucc, Fin.succ, hw, hx] at *
  all_goals norm_num

/-- In the native convention the shifted weight-two coordinate comes first.
Its normal index is zero and its omitted three-form uses the displayed spatial
order. The projective positive vertex uses the other orientation. -/
theorem projective_last_normal (k : Type) {A : Type} [Field k] [CommRing A] [Algebra k A]
    (x : Fin 5 → A) (w : Fin 5 → ℕ) (a : Fin 4) (hw : w a.castSucc = 1)
    (hx : x a.castSucc = 1) (f p : MvPolynomial (Fin 5) k) (u : A) :
    vertexForm k w x f p 4 u =
      - (vertex x f p 4 u • ((-1 : A)^a.val • exteriorPower.ιMulti A 3
        (fun j => D k A (x (a.succAbove j).castSucc)))) := by
  change vertex x f p 4 u • (-chartForm k w x 0 [1,2,3]) = _
  rw [last_normal_volume k x w a hw hx, smul_neg]

open MvPolynomial KaehlerDifferential
open CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartDerivatives
open CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueFrame
open CycleQ2LiteralThreefoldVolumeVariationPatch CycleQ2LiteralThreefoldVolumeVariationEvaluation
open CycleQ2LiteralThreefoldKodairaSpencer CycleQ2LiteralAbelJacobiEquations
open CycleQ2LiteralThreefoldResidueMinors CycleQ2IncidenceEquations
open CycleQ2LiteralThreefoldCartan CycleQ2GeometricLiteralDirection

/-- Homogeneous coordinates on the actual weight-two normal patch of the marked fiber. -/
def fixedHom (i : Fin 4) : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] Patch i 0 :=
  (eval i 0).comp (dehomogenize i)

def fixedCoordinates (i : Fin 4) (j : Fin 5) : Patch i 0 := fixedHom i (X j)

theorem fixed_aeval (i : Fin 4) : aeval (fixedCoordinates i) = fixedHom i :=
  (aeval_unique _).symm

theorem fixed_anchor (i : Fin 4) : fixedCoordinates i i.castSucc = 1 := by
  simp [fixedCoordinates, fixedHom]

theorem fixed_basis (i : Fin 4) (j : Fin 3) :
    D ℂ (Patch i 0) (fixedCoordinates i (i.succAbove j).castSucc) = basis i 0 j := by
  rw [basis_apply]
  simp only [fixedCoordinates, fixedHom, AlgHom.comp_apply, dehomogenize_succAbove]
  rfl

/-- Differentiation with respect to the last homogeneous variable is
exactly differentiation with respect to the native shifted normal. -/
theorem fixed_last_coefficient (i : Fin 4) :
    let x := fixedCoordinates i
    let a := normalInverse i 0
    let f := smoothF (57 : ℂ) Complex.I
    let p := ambientTest
    a^2 * aeval x (pderiv 4 p) - aeval x p * a^3 * aeval x (pderiv 4 (pderiv 4 f)) =
      normalPoleCoefficient i 0 := by
  dsimp only
  rw [fixed_aeval]
  simp only [normalPoleCoefficient, Fin.val_zero, pow_zero, one_mul, fixedHom, AlgHom.comp_apply]
  have he : dehomogenize i (smoothF (57 : ℂ) Complex.I) = seedF i := by
    unfold seedF
    rw [CycleQ2IncidenceChartSeedFiber.literal_pointEquationF]
  change (normalInverse i 0)^2 * eval i 0 (dehomogenize i (pderiv (Fin.last 4) ambientTest)) -
      eval i 0 (dehomogenize i ambientTest) * (normalInverse i 0)^3 *
        eval i 0 (dehomogenize i (pderiv (Fin.last 4) (pderiv (Fin.last 4) (smoothF (57 : ℂ) Complex.I)))) =
    (normalInverse i 0)^2 * eval i 0 (pderiv none (test i)) -
      (normalInverse i 0)^3 * eval i 0 (test i) * eval i 0 (pderiv none (pderiv none (seedF i)))
  rw [← pderiv_dehomogenize_none, ← pderiv_dehomogenize_none, ← pderiv_dehomogenize_none, he]
  unfold test
  ring

open MvPolynomial CycleQ2GeometricIncidenceProj CycleQ2IncidenceEquations CycleQ2IncidenceDehomogenizedChart
open CycleQ2LiteralThreefoldResidueFrame CycleQ2LiteralThreefoldCartan
open CycleQ2LiteralThreefoldVolumeVariationPatch CycleQ2LiteralThreefoldVolumeVariationEvaluation
open CycleQ2LiteralThreefoldChartVolume CycleQ2LiteralThreefoldDeformedCocycle
open CycleQ2LiteralThreefoldSurfaceNormal CycleQ2GeometricLiteralDirection
open CycleQ2WeightedVertexOrientation CycleQ2ExteriorSectionNaturality

/-- The weight-two homogeneous vertex and the native normal vertex use opposite
volume orientations on each of the four weight-one charts of the fixed fiber. -/
theorem fixed_projective_vertex (i : Fin 4) :
    vertexForm ℂ geometricWeight (fixedCoordinates i) (smoothF (57 : ℂ) Complex.I)
        ambientTest 4 (normalInverse i 0) =
      -((-1 : Patch i 0)^i.val • (normalPoleCoefficient i 0 • orderedVolume (basis i 0))) := by
  have hweight : geometricWeight i.castSucc = 1 := by fin_cases i <;> rfl
  rw [projective_last_normal ℂ (fixedCoordinates i) geometricWeight i hweight
    (fixed_anchor i)]
  change -( _ • ((-1 : Patch i 0)^i.val • _)) = _
  rw [show CycleQ2DoublePoleWeights.vertex (fixedCoordinates i) (smoothF (57 : ℂ) Complex.I)
      ambientTest 4 (normalInverse i 0) = normalPoleCoefficient i 0 from fixed_last_coefficient i]
  rw [smul_comm (normalPoleCoefficient i 0) ((-1 : Patch i 0)^i.val)]
  have he : (fun j => KaehlerDifferential.D ℂ (Patch i 0)
      (fixedCoordinates i (i.succAbove j).castSucc)) = (basis i 0 : Fin 3 → _) := funext (fixed_basis i)
  rw [he]
  rfl

/-- On these four actual normal patches, the negative canonical vertex of the
original test minus the positive projective residue is a derivative, with the
same original two-form primitive as in the chart lift calculation. -/
theorem fixed_test_vertex_gauge (i : Fin 4) :
    -(exteriorDifferentialMap (patchMap i 0) 3 (chartThreeForm i)) -
      vertexForm ℂ geometricWeight (fixedCoordinates i) (smoothF (57 : ℂ) Complex.I)
        ambientTest 4 (normalInverse i 0) =
      -((-1 : Patch i 0)^i.val • exteriorD2 (basis i 0) (normalPrimitive i 0)) := by
  have h := congrArg ((-1 : Patch i 0)^i.val • ·) (canonical_normal_difference i 0)
  have hab : exteriorDifferentialMap (patchMap i 0) 3 (chartThreeForm i) =
      (-1 : Patch i 0)^i.val • (patchMap i 0 (chartCoefficient i) •
        exteriorDifferentialMap (patchMap i 0) 3 (chartVolume i)) := by
    unfold chartThreeForm orientedVolume
    simp only [map_smulₛₗ, map_pow, map_neg, map_one]
    exact smul_comm _ _ _
  rw [hab, fixed_projective_vertex, sub_neg_eq_add]
  rw [smul_sub] at h
  rw [← h]
  abel

end CycleQ2MarkedNormalOrientation

#print axioms CycleQ2MarkedNormalOrientation.fixed_projective_vertex
#print axioms CycleQ2MarkedNormalOrientation.fixed_test_vertex_gauge
