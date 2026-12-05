import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Proposal.GeometricGenericDoublePoleCover
import Proposal.GeometricWeightedChartSectionAlgebra
import Proposal.GeometricDoublePoleCechAssembly
import Proposal.GeometricDoublePoleVertexClosure

/-! # Double-pole residue on the generic order-three sextic -/

noncomputable section
namespace CycleQ2GenericDoublePoleResidue

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham MvPolynomial
open CycleQ2GeometricHodgeThreefold (threefold toBase equation equation_homogeneous coordinateOpen)
open CycleQ2GenericDoublePoleAtlas
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2WeightedChartTransition (evaluateAlg)

abbrev ambient := threefold coeff
abbrev structureMap := toBase coeff
abbrev poly := MvPolynomial (Fin 5) K

/-- The normalized five homogeneous coordinates in the selected affine frame. -/
def coordinates (a : Fin 4) (W : ambient.Opens) (ha : W ≤ coordinateOpen coeff a) :
    Fin 5 → Sec structureMap W :=
  fun j => evaluateAlg coeff a W ha (X j)

theorem evaluateCoordinates (a : Fin 4) (W : ambient.Opens) (ha : W ≤ coordinateOpen coeff a) :
    aeval (coordinates a W ha) = evaluateAlg coeff a W ha := by
  exact (aeval_unique (evaluateAlg coeff a W ha)).symm

def normalInverses (a : Fin 4) (W : ambient.Opens) (ha : W ≤ coordinateOpen coeff a) :
    Fin 5 → Sec structureMap W :=
  fun j => Ring.inverse (evaluateAlg coeff a W ha (pderiv j (equation coeff)))

theorem normalInverses_mul (i : Fin 16) (a : Fin 4) (W : ambient.Opens)
    (ha : W ≤ coordinateOpen coeff a) (hi : W ≤ gradientPatch i) :
    normalInverses a W ha (normalIndex i) *
      aeval (coordinates a W ha) (pderiv (normalIndex i) (equation coeff)) = 1 := by
  rw [evaluateCoordinates]
  apply Ring.inverse_mul_cancel
  exact CycleQ2WeightedChartTransition.normal_unit_in_frame coeff (chartIndex i) a (indices i).2 W ha hi

theorem equation_zero (a : Fin 4) (W : ambient.Opens) (ha : W ≤ coordinateOpen coeff a) :
    aeval (coordinates a W ha) (equation coeff) = 0 := by
  rw [evaluateCoordinates]
  exact CycleQ2WeightedChartTransition.evaluate_equation coeff a W ha

def frameUnit (a b : Fin 4) (W : ambient.Opens) (ha : W ≤ coordinateOpen coeff a)
    (hb : W ≤ coordinateOpen coeff b) : (Sec structureMap W)ˣ :=
  CycleQ2HodgeTwistRatios.transition coeff a b W ha hb

instance ambientSeparated : ambient.IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

/-- Restriction followed by a change of homogeneous frame, including variable frame units. -/
theorem coordinateChange (a b : Fin 4) (W U : ambient.Opens) (ha : W ≤ coordinateOpen coeff a)
    (hb : U ≤ coordinateOpen coeff b) (h : U ≤ W) :
    (secRes structureMap h) ∘ coordinates a W ha =
      fun j => (frameUnit a b U (h.trans ha) hb : Sec structureMap U)^
        geometricWeight j * coordinates b U hb j := by
  funext j
  exact (CycleQ2WeightedChartTransition.evaluate_restrict coeff a W ha U h (X j)).trans
    (CycleQ2WeightedChartTransition.coordinates_change coeff a b U (h.trans ha) hb j)

open CycleQ2WeightedVertexOrientation (vertexForm)
open CycleQ2WeightedCechEdges (edgeForm)
open CycleQ2DoublePoleCech (ResidueSections)

variable (p : poly)

def chartVertex (a : Fin 4) (W : ambient.Opens) (ha : W ≤ coordinateOpen coeff a)
    (i : Fin 16) : deRhamSec structureMap W 3 :=
  vertexForm K geometricWeight (coordinates a W ha) (equation coeff) p (normalIndex i)
    (normalInverses a W ha (normalIndex i))

def chartEdge (a : Fin 4) (W : ambient.Opens) (ha : W ≤ coordinateOpen coeff a)
    (i j : Fin 16) : deRhamSec structureMap W 2 :=
  edgeForm K geometricWeight (coordinates a W ha) (normalInverses a W ha)
    (aeval (coordinates a W ha) p) (normalIndex i) (normalIndex j)

private theorem weightSum : ∑ n, geometricWeight n = 6 := by decide
private theorem weightBound : ∀ i, 2 * geometricWeight i ≤ 6 := by decide

variable (hp : p.IsWeightedHomogeneous geometricWeight 6)
include hp

theorem chartVertex_res (a b : Fin 4) (W U : ambient.Opens) (ha : W ≤ coordinateOpen coeff a)
    (hb : U ≤ coordinateOpen coeff b) (h : U ≤ W) (i : Fin 16) (hi : W ≤ gradientPatch i) :
    deRhamSecRes structureMap h 3 (chartVertex p a W ha i) = chartVertex p b U hb i := by
  let z := frameUnit a b U (h.trans ha) hb
  let x := coordinates a W ha
  let y := coordinates b U hb
  let g := secRes structureMap h
  let u := normalInverses a W ha (normalIndex i)
  let v := normalInverses b U hb (normalIndex i)
  have hxy : g ∘ x = CycleQ2DoublePoleWeights.scale geometricWeight (z : Sec structureMap U) y :=
    coordinateChange a b W U ha hb h
  have huv : g u = CycleQ2DoublePoleWeights.scaleInverse z (6 - geometricWeight (normalIndex i)) v :=
    CycleQ2WeightedCechEdges.gradientInverse_changeFrame K g z x y hxy _ (equation_homogeneous coeff)
      (normalIndex i) u v (normalInverses_mul i a W ha hi) (normalInverses_mul i b U hb (h.trans hi))
  change deRhamMap g 3 (vertexForm K geometricWeight x _ p _ u) = _
  rw [CycleQ2WeightedVertexOrientation.vertexForm_map, hxy, huv]
  exact CycleQ2WeightedVertexOrientation.vertexForm_rescale K geometricWeight z y _ p
    (equation_homogeneous coeff) hp (normalIndex i) (weightBound _) weightSum v

theorem chartEdge_res (a b : Fin 4) (W U : ambient.Opens) (ha : W ≤ coordinateOpen coeff a)
    (hb : U ≤ coordinateOpen coeff b) (h : U ≤ W) (i j : Fin 16)
    (hi : W ≤ gradientPatch i) (hj : W ≤ gradientPatch j) :
    deRhamSecRes structureMap h 2 (chartEdge p a W ha i j) = chartEdge p b U hb i j :=
  CycleQ2WeightedCechEdges.edgeForm_changeFrame K _ _ _ _ _ _ (coordinateChange a b W U ha hb h)
    _ p (equation_homogeneous coeff) hp (normalIndex i) (normalIndex j)
    (normalInverses_mul i a W ha hi) (normalInverses_mul j a W ha hj)
    (normalInverses_mul i b U hb (h.trans hi)) (normalInverses_mul j b U hb (h.trans hj))

theorem chartVertex_change (a b : Fin 4) (W : ambient.Opens) (ha : W ≤ coordinateOpen coeff a)
    (hb : W ≤ coordinateOpen coeff b) (i : Fin 16) (hi : W ≤ gradientPatch i) :
    chartVertex p a W ha i = chartVertex p b W hb i := by
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using chartVertex_res p hp a b W W ha hb le_rfl i hi

theorem chartEdge_change (a b : Fin 4) (W : ambient.Opens) (ha : W ≤ coordinateOpen coeff a)
    (hb : W ≤ coordinateOpen coeff b) (i j : Fin 16) (hi : W ≤ gradientPatch i) (hj : W ≤ gradientPatch j) :
    chartEdge p a W ha i j = chartEdge p b W hb i j := by
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using chartEdge_res p hp a b W W ha hb le_rfl i j hi hj

private abbrev frameLe {i : Fin 16} {W : ambient.Opens} (h : W ≤ gradientPatch i) :
    W ≤ coordinateOpen coeff (chartIndex i) := h.trans (gradientPatch_le_chart i)

def residueSections : ResidueSections structureMap gradientCover where
  vertex i W hi := chartVertex p (chartIndex i) W (frameLe hi) i
  edge i j W hi _ := chartEdge p (chartIndex i) W (frameLe hi) i j
  vertex_res i W U hi h := chartVertex_res p hp _ _ _ _ _ _ h i hi
  edge_res i j W U hi hj h := chartEdge_res p hp _ _ _ _ _ _ h i j hi hj
  vertex_closed i W hi := by
    let a := chartIndex i
    let ha := frameLe hi
    let φ := evaluateAlg coeff a W ha
    have hne : a.castSucc ≠ normalIndex i := (Fin.succAbove_ne _ _).symm
    exact CycleQ2DoublePoleVertexClosure.oriented_vertex_closed geometricWeight φ p (equation coeff)
      (normalIndex i) a.castSucc hne (CycleQ2WeightedChartTransition.evaluate_frame coeff a W ha)
      (CycleQ2WeightedChartTransition.evaluate_equation coeff a W ha)
      (normalInverses a W ha (normalIndex i)) (by
        simpa only [evaluateCoordinates] using normalInverses_mul i a W ha hi)
  edge_diff i j W hi hj := by
    let a := chartIndex i
    let ha := frameLe hi
    change deRhamDiff _ _ _ (chartEdge p a W ha i j) =
      chartVertex p (chartIndex j) W (frameLe hj) j - chartVertex p a W ha i
    rw [chartVertex_change p hp (chartIndex j) a W (frameLe hj) ha j hj]
    exact CycleQ2WeightedVertexOrientation.pair K geometricWeight (coordinates a W ha)
      (normalInverses a W ha) _ p (equation_homogeneous coeff) hp weightSum
      (equation_zero a W ha) (normalIndex i) (normalIndex j)
      (normalInverses_mul i a W ha hi) (normalInverses_mul j a W ha hj)
  triangle i j k W hi hj hk := by
    let a := chartIndex i
    let ha := frameLe hi
    change chartEdge p (chartIndex j) W (frameLe hj) j k - chartEdge p a W ha i k +
      chartEdge p a W ha i j = 0
    rw [chartEdge_change p hp (chartIndex j) a W (frameLe hj) ha j k hj hk]
    let φ : poly →ₐ[K] Sec structureMap W := aeval (coordinates a W ha)
    simpa only [chartEdge, φ, aeval_X] using
      CycleQ2WeightedCechEdges.coboundary K geometricWeight φ _ p (equation_homogeneous coeff)
        (equation_zero a W ha) (normalInverses a W ha) (normalIndex i) (normalIndex j) (normalIndex k)
        (normalInverses_mul i a W ha hi) (normalInverses_mul j a W ha hj) (normalInverses_mul k a W ha hk)

/-- The residue of a weight-six numerator, on the generic sextic hypersurface. -/
def residueClass : H_dR structureMap ⟨gradientCover⟩ 3 :=
  (residueSections p hp).cohomologyClass _

/-- On a source which factors through a normal chart, the residue is represented
by the pullback of its ordinary three-form. -/
theorem pullback_residueClass {X : Scheme} [X.IsSeparated] {sx : X ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ ambient} (hf : f ≫ structureMap = sx) (U : FinAffineCover X)
    (hX : Nonempty (FinAffineCover X)) (i : Fin 16) (hi : (⊤ : X.Opens) ≤ f ⁻¹ᵁ gradientPatch i) :
    H_dR_pullback hf hX ⟨gradientCover⟩ 3 (residueClass p hp) =
      H_dR_equiv sx hX U 3 ((cechDeRhamAug sx U).mapH 3
        ((deRhamComplex K (Sec sx ⊤)).mkH 3
          (deRhamMap (secPullback hf hi) 3 (chartVertex p (chartIndex i) (gradientPatch i)
            (gradientPatch_le_chart i) i))
          ((residueSections p hp).pullbackVertex_closed hf i hi))) :=
  (residueSections p hp).pullback_cohomologyClass hf i hi U hX _

end CycleQ2GenericDoublePoleResidue

#print axioms CycleQ2GenericDoublePoleResidue.residueClass

#print axioms CycleQ2GenericDoublePoleResidue.pullback_residueClass
