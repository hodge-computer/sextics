import Proposal.GeometricMarkedNormalRegularity
import Proposal.GeometricLiteralThreefoldTestGauge
import Proposal.GeometricLiteralThreefoldVolumeVariationEvaluation
import Proposal.GeometricWeightedVertexOrientation
import Proposal.GeometricLiteralAmbientCharts

/-! Comparison of the original marked two-forms with the ordered homogeneous residue edges.
The reference weight-two pivot computes the signs. Its coordinate is regular all along the
marked hypersurface, so the comparisons descend from that open to the two-pivot overlap.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace CycleQ2MarkedNormalGauge

open MvPolynomial CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldTangentCoordinates CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldChartEvaluation CycleQ2LiteralThreefoldTestEdges
  CycleQ2ThreefoldContractionAlongMap CycleQ2ExteriorSectionNaturality
  CycleQ2LiteralThreefoldChartVolume CycleQ2LiteralThreefoldResidueMinors
  CycleQ2TangentPointDifferential CycleQ2GeometricAffineOverlap
  CycleQ2LiteralThreefoldResidueFrame CycleQ2GeometricExteriorSheaf

variable {S : Type} [CommRing S] [Algebra ℂ S]

/-- The contraction on an actual marked chart where the normal is invertible,
in the retained coordinates of that normal. -/
theorem value_normal_coordinates (i j : Fin 4) (x y : Lift i S)
    (h : ∀ a, (x.x a).fst = (y.x a).fst) (f : T i →ₐ[ℂ] S)
    (hx : LiesOver x f) (u : S) (hu : u * f (gradient i j) = 1) :
    value x y h = (-1 : S)^i.val • (u • contractedOmitted
      (coordinateForm i f) (fun a => (x.x (coordIndex a)).snd - (y.x (coordIndex a)).snd) j) := by
  let v := tangentPoint x y h
  have hv (r : T i) : (v r).fst = f r := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    change (tangentPoint x y h (q i p)).fst = _
    rw [tangentPoint_mk]
    exact eval_fst x f hx p
  let η := along 2 f (covector f v hv)
  let e := coordinateForm i (AlgHom.id ℂ (T i))
  have he : exteriorDifferentialMap (AlgHom.id ℂ (T i)) 3 (chartVolume i) = chartVolume i :=
    exteriorMap_identity (AlgHom.id ℂ (T i)).toRingHom (differentialSemilinearMap (AlgHom.id ℂ (T i)))
      (fun _ => rfl) (fun ω => differentialMap_id ω) 3 (chartVolume i)
  have hs := gradient_smul_chartVolume i (AlgHom.id ℂ (T i)) j
  rw [he] at hs
  change gradient i j • chartVolume i = signedOmitted (T i) e j at hs
  have hz : η (chartVolume i) = u • η (signedOmitted (T i) e j) := by
    rw [← hs, η.map_smulₛₗ, smul_smul]
    change _ = (u * f (gradient i j)) • _
    rw [hu, one_smul]
  have vel (b : Fin 4) :
      (v (coord i b)).snd = (x.x (coordIndex b)).snd - (y.x (coordIndex b)).snd := by
    change (tangentPoint x y h (q i (X (coordIndex b)))).snd = _
    simp only [tangentPoint_mk, aeval_X, difference, TrivSqZeroExt.snd_mk]
  have hη : η (signedOmitted (T i) e j) = contractedOmitted (coordinateForm i f)
      (fun a => (x.x (coordIndex a)).snd - (y.x (coordIndex a)).snd) j := by
    simp only [signedOmitted, contractedOmitted, η, e, coordinateForm, AlgHom.id_apply,
      map_smulₛₗ, map_pow, map_neg, map_one, along_wedge, Function.comp_apply,
      Fin.removeNth_apply, covector_D, differentialMap_D, vel]
  have hvv : jetValue i v = evaluate i f v hv := by
    have eqv : (TrivSqZeroExt.fstHom ℂ S S).comp v = f := AlgHom.ext hv
    subst f
    rfl
  change jetValue i v = _
  rw [hvv, evaluate, map_smulₛₗ, map_pow, map_neg, map_one]
  exact congrArg ((-1 : S)^i.val • ·) (hz.trans (congrArg (u • ·) hη))

end CycleQ2MarkedNormalGauge


open CycleQ2MarkedPivotAlgebra (chartEval pivotDerivative derivative_dehomogenize seed_eq)
open CycleQ2LiteralThreefoldChartLift renaming homogeneousPivot → lift
open CycleQ2LiteralThreefoldChartLift renaming homogeneousPivot_velocity → velocity
open CycleQ2MarkedNormalRegularity (wPolynomial w_regular map_regular_localization restrict_forms_injective)

namespace CycleQ2MarkedHomogeneousLifts
open MvPolynomial CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference
open CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralAbelJacobiContraction
open CycleQ2LiteralThreefoldKodairaSpencer CycleQ2GeometricIncidenceProj CycleQ2IncidenceDehomogenizedChart
open CycleQ2LiteralThreefoldLiftTransition
variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem liesOver (i : Fin 4) (a : Option (Fin 3)) (point : T i →ₐ[ℂ] S) (u : S)
    (hu : u * chartEval i point (pivotDerivative i a (seedF i)) = 1) :
    LiesOver (lift i a point u hu) point := fun _ => rfl
open CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldTriangleLifts CycleQ2LiteralThreefoldTestEdges
  CycleQ2LiteralThreefoldTestGauge CycleQ2LiteralThreefoldTestClass

attribute [local instance] fixedAmbientAlgebra fixedAmbientTower sourceFixedAlgebra sourceFixedTower

section Change
variable (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
variable (x : Lift i S) (hx : LiesOver x (g.comp (sourceMap i k)))

def reanchorInverse : Jet S :=
  inverseJet (x.x (some k)) (coefficients i k g (overlapInverse k))

include hx in
theorem reanchorInverse_mul : reanchorInverse i k g x * linearValues i x.x (i.succAbove k) = 1 := by
  rw [linearValues, Fin.insertNth_apply_succAbove]
  apply inverseJet_mul
  rw [hx, ← show ((sourceLift i k g).x (some k)).fst =
    (g.comp (sourceMap i k)) (q i (X (some k))) from rfl, sourceLift_fst,
    ← map_mul, overlapInverse_mul, map_one]

include hx in
def reanchor : Lift (i.succAbove k) S :=
  change x (i.succAbove k) (reanchorInverse i k g x) (reanchorInverse_mul i k g x hx)

theorem reanchor_normalizes : Normalizes x (reanchor i k g x hx) :=
  ⟨_, _, rfl⟩

theorem reanchor_liesOver : LiesOver (reanchor i k g x hx) (g.comp (fixedTargetMap i k)) := by
  intro a
  let π := (TrivSqZeroExt.fstHom ℂ S S).toRingHom
  change π (changedCoordinate i (i.succAbove k) x.x (reanchorInverse i k g x) a) = _
  rw [map_changedCoordinate]
  change changedCoordinate i (i.succAbove k) (fun b => (x.x b).fst)
    (coefficients i k g (overlapInverse k)) a = _
  have he b : (x.x b).fst = coefficients i k g (overlapCoordinates k b) :=
    (hx b).trans (sourceLift_fst i k g b)
  simp_rw [he]
  rw [← map_changedCoordinate]
  exact congrArg g (chartMap_coordinate _ _ _ (targetEquation_zero i k _ (equation_zero i k)) a).symm

/-- The coordinate transition is weighted rescaling over the full dual-number ring. -/
theorem reanchor_coordinate (j : Fin 5) :
    aeval (reanchor i k g x hx).x (dehomogenize (S := ℂ) (i.succAbove k) (X j)) =
      reanchorInverse i k g x ^ geometricWeight j * aeval x.x (dehomogenize (S := ℂ) i (X j)) :=
  homogeneous_change i (i.succAbove k) x.x _ (reanchorInverse_mul i k g x hx) _
    (isWeightedHomogeneous_X ℂ geometricWeight j)

end Change

end CycleQ2MarkedHomogeneousLifts

namespace CycleQ2MarkedHomogeneousLifts
open MvPolynomial HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2WeightedCechEdges CycleQ2WeightedHorizontal CycleQ2WeightedEdgeOrientation
open CycleQ2GeometricIncidenceProj CycleQ2GeometricLiteralDirection
open CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartDerivatives CycleQ2IncidenceEquations
open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldResidueMinors
  CycleQ2LiteralThreefoldResidueFrame CycleQ2MarkedNormalGauge
set_option maxHeartbeats 1500000

/-- The projective Euler two-form has the native chart orientation for all twelve spatial pivots. -/
theorem oriented_spatial_w (k : Type) {A : Type} [Field k] [CommRing A] [Algebra k A]
    (i : Fin 4) (l : Fin 3) (x : Fin 5 → A) (hx : x i.castSucc = 1) :
    edge (bracket k geometricWeight x) (i.succAbove l).castSucc (Fin.last 4) =
    (-1 : A)^i.val • ((-1 : ℤ)^l.val •
      exteriorPower.ιMulti A 2 (fun h => D k A (x (i.succAbove (l.succAbove h)).castSucc))) := by
  fin_cases i <;> fin_cases l
  · change x 0 = 1 at hx
    change chartForm k geometricWeight x 0 [2,3] =
      (-1 : A)^0 • ((-1 : ℤ)^0 • exteriorPower.ιMulti A 2 ![D k A (x 2), D k A (x 3)])
    apply Subtype.ext
    simp [chartForm, horizontal, wedge, hx, geometricWeight, ExteriorAlgebra.ιMulti_apply,
      Matrix.vecTail, pow_succ]
  · change x 0 = 1 at hx
    change -chartForm k geometricWeight x 0 [1,3] =
      (-1 : A)^0 • ((-1 : ℤ)^1 • exteriorPower.ιMulti A 2 ![D k A (x 1), D k A (x 3)])
    apply Subtype.ext
    simp [chartForm, horizontal, wedge, hx, geometricWeight, ExteriorAlgebra.ιMulti_apply,
      Matrix.vecTail, pow_succ]
  · change x 0 = 1 at hx
    change chartForm k geometricWeight x 0 [1,2] =
      (-1 : A)^0 • ((-1 : ℤ)^2 • exteriorPower.ιMulti A 2 ![D k A (x 1), D k A (x 2)])
    apply Subtype.ext
    simp [chartForm, horizontal, wedge, hx, geometricWeight, ExteriorAlgebra.ιMulti_apply,
      Matrix.vecTail, pow_succ]
  · change x 1 = 1 at hx
    change -chartForm k geometricWeight x 1 [2,3] =
      (-1 : A)^1 • ((-1 : ℤ)^0 • exteriorPower.ιMulti A 2 ![D k A (x 2), D k A (x 3)])
    apply Subtype.ext
    simp [chartForm, horizontal, wedge, hx, geometricWeight, ExteriorAlgebra.ιMulti_apply,
      Matrix.vecTail, pow_succ]
  · change x 1 = 1 at hx
    change -chartForm k geometricWeight x 0 [1,3] =
      (-1 : A)^1 • ((-1 : ℤ)^1 • exteriorPower.ιMulti A 2 ![D k A (x 0), D k A (x 3)])
    apply Subtype.ext
    simp [chartForm, horizontal, wedge, hx, geometricWeight, ExteriorAlgebra.ιMulti_apply,
      Matrix.vecTail, pow_succ]
  · change x 1 = 1 at hx
    change chartForm k geometricWeight x 0 [1,2] =
      (-1 : A)^1 • ((-1 : ℤ)^2 • exteriorPower.ιMulti A 2 ![D k A (x 0), D k A (x 2)])
    apply Subtype.ext
    simp [chartForm, horizontal, wedge, hx, geometricWeight, ExteriorAlgebra.ιMulti_apply,
      Matrix.vecTail, pow_succ]
  · change x 2 = 1 at hx
    change -chartForm k geometricWeight x 1 [2,3] =
      (-1 : A)^2 • ((-1 : ℤ)^0 • exteriorPower.ιMulti A 2 ![D k A (x 1), D k A (x 3)])
    apply Subtype.ext
    simp [chartForm, horizontal, wedge, hx, geometricWeight, ExteriorAlgebra.ιMulti_apply,
      Matrix.vecTail, pow_succ]
  · change x 2 = 1 at hx
    change chartForm k geometricWeight x 0 [2,3] =
      (-1 : A)^2 • ((-1 : ℤ)^1 • exteriorPower.ιMulti A 2 ![D k A (x 0), D k A (x 3)])
    apply Subtype.ext
    simp [chartForm, horizontal, wedge, hx, geometricWeight, ExteriorAlgebra.ιMulti_apply,
      Matrix.vecTail, pow_succ]
  · change x 2 = 1 at hx
    change chartForm k geometricWeight x 0 [1,2] =
      (-1 : A)^2 • ((-1 : ℤ)^2 • exteriorPower.ιMulti A 2 ![D k A (x 0), D k A (x 1)])
    apply Subtype.ext
    simp [chartForm, horizontal, wedge, hx, geometricWeight, ExteriorAlgebra.ιMulti_apply,
      Matrix.vecTail, pow_succ]
  · change x 3 = 1 at hx
    change -chartForm k geometricWeight x 1 [2,3] =
      (-1 : A)^3 • ((-1 : ℤ)^0 • exteriorPower.ιMulti A 2 ![D k A (x 1), D k A (x 2)])
    apply Subtype.ext
    simp [chartForm, horizontal, wedge, hx, geometricWeight, ExteriorAlgebra.ιMulti_apply,
      Matrix.vecTail, pow_succ]
  · change x 3 = 1 at hx
    change chartForm k geometricWeight x 0 [2,3] =
      (-1 : A)^3 • ((-1 : ℤ)^1 • exteriorPower.ιMulti A 2 ![D k A (x 0), D k A (x 2)])
    apply Subtype.ext
    simp [chartForm, horizontal, wedge, hx, geometricWeight, ExteriorAlgebra.ιMulti_apply,
      Matrix.vecTail, pow_succ]
  · change x 3 = 1 at hx
    change -chartForm k geometricWeight x 0 [1,3] =
      (-1 : A)^3 • ((-1 : ℤ)^2 • exteriorPower.ιMulti A 2 ![D k A (x 0), D k A (x 1)])
    apply Subtype.ext
    simp [chartForm, horizontal, wedge, hx, geometricWeight, ExteriorAlgebra.ιMulti_apply,
      Matrix.vecTail, pow_succ]
variable {S : Type} [CommRing S] [Algebra ℂ S]
open CycleQ2LiteralAbelJacobiEquations

abbrev physical (i : Fin 4) (f : T i →ₐ[ℂ] S) : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] S :=
  (chartEval i f).comp (dehomogenize i)

abbrev gradientUnit (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S) (u : S) :=
  u * chartEval i f (pivotDerivative i a (seedF i)) = 1

theorem physical_gradientUnit (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S) (u : S) :
    gradientUnit i a f u ↔ u * physical i f (pderiv (chartIndex i a) (smoothF (57 : ℂ) Complex.I)) = 1 := by
  unfold gradientUnit
  rw [← seed_eq, derivative_dehomogenize]
  rfl

theorem linear_velocity (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S) (u : S)
    (hu : gradientUnit i a f u) (b : Fin 3) :
    ((lift i a f u hu).x (some b)).snd = if some b = a then u * chartEval i f (test i) else 0 := by
  change u * chartEval i f (test i) * chartEval i f (pivotDerivative i a (X (some b))) = _
  have hn : some b ≠ (none : Option (Fin 3)) := by simp
  by_cases h : some b = a
  · subst a
    simp [pivotDerivative, pderiv_X_of_ne hn]
  · simp [pivotDerivative, pderiv_X_of_ne hn, pderiv_X_of_ne h, h]

theorem physical_linear (i : Fin 4) (f : T i →ₐ[ℂ] S) (a : Fin 3) :
    physical i f (X (i.succAbove a).castSucc) = f (q i (X (some a))) := by
  change chartEval i f (dehomogenize i (X (i.succAbove a).castSucc)) = _
  rw [dehomogenize_succAbove]
  rfl

/-- Evaluate the original native edge between a homogeneous spatial lift and the weight-two
lift, including the three spatial pivots for which the triangular shift varies. -/
theorem pair_to_w (i : Fin 4) (l : Fin 3) (f : T i →ₐ[ℂ] S) (u : Fin 5 → S)
    (ha : gradientUnit i (some l) f (u (i.succAbove l).castSucc))
    (hw : gradientUnit i none f (u (Fin.last 4))) :
    value (lift i (some l) f _ ha) (lift i none f _ hw) (fun _ => rfl) =
      edgeForm ℂ geometricWeight (fun j => physical i f (X j)) u (physical i f ambientTest)
        (i.succAbove l).castSucc (Fin.last 4) := by
  let B := chartEval i f (test i)
  have hv : u (Fin.last 4) * f (gradient i 0) = 1 := by
    change u (Fin.last 4) * chartEval i f (pderiv none (seedF i)) = 1
    simpa only [gradientUnit, pivotDerivative, shiftDerivative, zero_smul, add_zero] using hw
  refine (value_normal_coordinates i 0 (lift i (some l) f _ ha) (lift i none f _ hw) _ f
    (liesOver i (some l) f _ ha) _ hv).trans ?_
  have hanchor : physical i f (X i.castSucc) = 1 := by
    change chartEval i f (dehomogenize i (X i.castSucc)) = 1
    simp
  rw [edgeForm, oriented_spatial_w ℂ i l _ hanchor]
  have he (h : Fin 3) : coordinateForm i f (Fin.succ h) =
      D ℂ S (physical i f (X (i.succAbove h).castSucc)) := by
    rw [physical_linear]
    rfl
  change (-1 : S)^i.val • (u (Fin.last 4) • contractedOmitted (coordinateForm i f) _ 0) = _
  unfold contractedOmitted
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero]
  change (-1 : S)^i.val • (u (Fin.last 4) • ∑ b : Fin 3, (-1 : ℤ)^b.val •
    ((((lift i (some l) f _ ha).x (some b)).snd - ((lift i none f _ hw).x (some b)).snd) •
      exteriorPower.ιMulti S 2 (fun h => coordinateForm i f (Fin.succ (b.succAbove h))))) = _
  rw [Finset.sum_eq_single l]
  · simp only [linear_velocity, ite_true, Option.some_ne_none, ite_false, sub_zero, he]
    change (-1 : S)^i.val • (u _ • ((-1 : ℤ)^l.val • ((u _ * B) • _))) =
      (B * u _ * u _) • ((-1 : S)^i.val • ((-1 : ℤ)^l.val • _))
    simp only [← Int.cast_smul_eq_zsmul S, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_smul]
    congr 1
    ring
  · intro b _ h
    simp [linear_velocity, h]
  · simp

end CycleQ2MarkedHomogeneousLifts

namespace CycleQ2MarkedHomogeneousLifts
open MvPolynomial HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2GeometricIncidenceProj CycleQ2GeometricLiteralDirection
open CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartDerivatives
open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldResidueMinors
  CycleQ2LiteralThreefoldResidueFrame CycleQ2MarkedNormalGauge
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldTestGauge
  CycleQ2LiteralThreefoldTestClass CycleQ2WeightedCechEdges
open CycleQ2IncidenceEquations CycleQ2LiteralAbelJacobiEquations
variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem w_unchanged (i : Fin 4) (f : T i →ₐ[ℂ] S) (u : S) (hu : gradientUnit i none f u)
    (l : Fin 4) : (aeval (lift i none f u hu).x (dehomogenize (S := ℂ) i (X l.castSucc))).snd = 0 := by
  rw [velocity]
  exact if_neg (Fin.castSucc_ne_last l)

theorem w_reanchor_linear (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (u : S) (hu : gradientUnit i none (g.comp (sourceMap i k)) u) (b : Fin 3) :
    let f := g.comp (sourceMap i k)
    let x := lift i none f u hu
    ((reanchor i k g x (liesOver i none f u hu)).x (some b)).snd = 0 := by
  dsimp only
  let f := g.comp (sourceMap i k)
  let x := lift i none f u hu
  let j := i.succAbove k
  have h := congrArg TrivSqZeroExt.snd (reanchor_coordinate i k g x (liesOver i none f u hu) (j.succAbove b).castSucc)
  rw [dehomogenize_succAbove, aeval_X, weight_castSucc, pow_one, DualNumber.snd_mul,
    w_unchanged i f u hu (j.succAbove b), mul_zero, zero_add] at h
  have ht : (reanchorInverse i k g x).snd = 0 := by
    change -(_^2 * (x.x (some k)).snd) = 0
    rw [linear_velocity i none f u hu]
    simp
  simpa only [ht, smul_zero, zero_smul, mul_zero, zero_mul] using h

theorem w_native_gradient (i : Fin 4) (f : T i →ₐ[ℂ] S) (u : S) (hu : gradientUnit i none f u) :
    u * f (gradient i 0) = 1 := by
  change u * chartEval i f (pderiv none (seedF i)) = 1
  simpa only [gradientUnit, pivotDerivative, shiftDerivative, zero_smul, add_zero] using hu

/-- The two weight-two lifts have zero native edge across every pair of distinct anchors. -/
theorem w_cross_zero (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (u v : S) (hu : gradientUnit i none (g.comp (sourceMap i k)) u)
    (hv : gradientUnit (i.succAbove k) none (g.comp (fixedTargetMap i k)) v) :
    let j := i.succAbove k
    let f := g.comp (sourceMap i k)
    let f' := g.comp (fixedTargetMap i k)
    let x := lift i none f u hu
    let y := lift j none f' v hv
    let z := reanchor i k g x (liesOver i none f u hu)
    let hz := reanchor_liesOver i k g x (liesOver i none f u hu)
    value z y (fun a => (hz a).trans (liesOver j none f' v hv a).symm) = 0 := by
  dsimp only
  let j := i.succAbove k
  let f := g.comp (sourceMap i k)
  let f' := g.comp (fixedTargetMap i k)
  let x := lift i none f u hu
  let z := reanchor i k g x (liesOver i none f u hu)
  let y := lift j none f' v hv
  have hz := reanchor_liesOver i k g x (liesOver i none f u hu)
  refine (value_normal_coordinates j 0 z y _ f' hz v (w_native_gradient j f' v hv)).trans ?_
  unfold contractedOmitted
  simp only [Fin.val_zero, pow_zero, one_smul]
  have he (b : Fin 3) : (z.x (coordIndex ((0 : Fin 4).succAbove b))).snd -
      (y.x (coordIndex ((0 : Fin 4).succAbove b))).snd = 0 := by
    change (z.x (some b)).snd - (y.x (some b)).snd = 0
    rw [w_reanchor_linear i k g u hu b, linear_velocity j none f' v hv b]
    simp
  simp_rw [he]
  simp

abbrev gauge (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S) (u : S) (hu : gradientUnit i a f u) :=
  value (canonical i f) (lift i a f u hu) (fun b => (liesOver i a f u hu b).symm)

theorem w_gauge (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (u v : S) (hu : gradientUnit i none (g.comp (sourceMap i k)) u)
    (hv : gradientUnit (i.succAbove k) none (g.comp (fixedTargetMap i k)) v) :
    edgeAt i k g + gauge (i.succAbove k) none (g.comp (fixedTargetMap i k)) v hv =
      gauge i none (g.comp (sourceMap i k)) u hu := by
  let f := g.comp (sourceMap i k)
  let x := lift i none f u hu
  let hx := liesOver i none f u hu
  have h := nativeEdge_change_of_lifts i k g x (reanchor i k g x hx)
    (lift (i.succAbove k) none (g.comp (fixedTargetMap i k)) v hv) (reanchor_normalizes i k g x hx)
    hx (reanchor_liesOver i k g x hx) (liesOver _ _ _ _ _)
  exact h.trans ((congrArg (fun t => gauge i none f u hu + t) (w_cross_zero i k g u v hu hv)).trans (add_zero _))


abbrev residueEdge (i : Fin 4) (f : T i →ₐ[ℂ] S) (u : Fin 5 → S) (a b : Fin 5) :=
  edgeForm ℂ geometricWeight (fun j => physical i f (X j)) u (physical i f ambientTest) a b

theorem gauge_to_w (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S) (u : Fin 5 → S)
    (ha : gradientUnit i a f (u (chartIndex i a))) (hw : gradientUnit i none f (u (Fin.last 4))) :
    gauge i a f _ ha + residueEdge i f u (chartIndex i a) (Fin.last 4) =
      gauge i none f _ hw := by
  cases a with
  | none => simp [residueEdge, chartIndex]
  | some l =>
    have hc := value_cocycle (canonical i f) (lift i (some l) f _ ha) (lift i none f _ hw)
      (fun b => (liesOver i (some l) f _ ha b).symm)
      (fun b => (liesOver i (some l) f _ ha b).trans (liesOver i none f _ hw b).symm)
    exact (congrArg (fun h => gauge i (some l) f _ ha + h) (pair_to_w i l f u ha hw).symm).trans hc.symm

/-- The original gauge correction on a common marked overlap, with each residue
edge still expressed in its own anchor. -/
theorem cross_gauges (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (a b : Option (Fin 3)) (u v : Fin 5 → S)
    (ha : gradientUnit i a (g.comp (sourceMap i k)) (u (chartIndex i a)))
    (hb : gradientUnit (i.succAbove k) b (g.comp (fixedTargetMap i k)) (v (chartIndex (i.succAbove k) b)))
    (hw : gradientUnit i none (g.comp (sourceMap i k)) (u (Fin.last 4)))
    (hw' : gradientUnit (i.succAbove k) none (g.comp (fixedTargetMap i k)) (v (Fin.last 4))) :
    let j := i.succAbove k
    let f := g.comp (sourceMap i k)
    let f' := g.comp (fixedTargetMap i k)
    edgeAt i k g + gauge j b f' _ hb =
      gauge i a f _ ha + (residueEdge i f u (chartIndex i a) (Fin.last 4) -
        residueEdge j f' v (chartIndex j b) (Fin.last 4)) := by
  dsimp only
  have h := w_gauge i k g _ _ hw hw'
  rw [← gauge_to_w i a _ u ha hw, ← gauge_to_w _ b _ v hb hw'] at h
  exact (eq_sub_of_add_eq ((add_assoc ..).trans h)).trans (by abel)

theorem physical_aeval (i : Fin 4) (f : T i →ₐ[ℂ] S) :
    aeval (fun j => physical i f (X j)) = physical i f := (aeval_unique _).symm

theorem physical_seed (i : Fin 4) (f : T i →ₐ[ℂ] S) : physical i f (smoothF (57 : ℂ) Complex.I) = 0 := by
  change chartEval i f (dehomogenize i _) = 0
  rw [seed_eq]
  change f (q i (seedF i)) = 0
  rw [show q i (seedF i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]

theorem residue_triangle (i : Fin 4) (f : T i →ₐ[ℂ] S) (u : Fin 5 → S) (a b : Fin 5)
    (ha : u a * physical i f (pderiv a (smoothF (57 : ℂ) Complex.I)) = 1)
    (hb : u b * physical i f (pderiv b (smoothF (57 : ℂ) Complex.I)) = 1)
    (hw : u (Fin.last 4) * physical i f (pderiv (Fin.last 4) (smoothF (57 : ℂ) Complex.I)) = 1) :
    residueEdge i f u a (Fin.last 4) - residueEdge i f u b (Fin.last 4) = residueEdge i f u a b := by
  have h := CycleQ2WeightedCechEdges.coboundary ℂ geometricWeight (physical i f) (smoothF (57 : ℂ) Complex.I)
    ambientTest (homogeneous_of_character (smoothF_homogeneous (57 : ℂ) Complex.I)) (physical_seed i f)
    u a b (Fin.last 4) ha hb hw
  change residueEdge i f u b (Fin.last 4) - residueEdge i f u a (Fin.last 4) + residueEdge i f u a b = 0 at h
  rw [← neg_sub (residueEdge i f u b (Fin.last 4)) (residueEdge i f u a (Fin.last 4))]
  exact (eq_neg_of_add_eq_zero_right h).symm

open CycleQ2DoublePoleWeights

def sourceScale (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S) : Sˣ :=
  (Units.map (TrivSqZeroExt.fstHom ℂ S S).toMonoidHom) ((sourceUnit i k g)⁻¹)

theorem physical_rescale (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S) (n : Fin 5) :
    let j := i.succAbove k
    let f := g.comp (sourceMap i k)
    let f' := g.comp (fixedTargetMap i k)
    physical j f' (X n) = (sourceScale i k g : S)^geometricWeight n * physical i f (X n) := by
  dsimp only
  let f := g.comp (sourceMap i k)
  let f' := g.comp (fixedTargetMap i k)
  let x := sourceLift i k g
  have hx : LiesOver x f := canonical_liesOver i f
  have hz := reanchor_liesOver i k g x hx
  have h := congrArg TrivSqZeroExt.fst (reanchor_coordinate i k g x hx n)
  rw [eval_fst _ _ hz, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, eval_fst x f hx] at h
  exact h

abbrev physicalUnit (i : Fin 4) (f : T i →ₐ[ℂ] S) (a : Fin 5) (u : S) :=
  u * physical i f (pderiv a (smoothF (57 : ℂ) Complex.I)) = 1

theorem residue_change (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (a b : Fin 5) (u v : Fin 5 → S)
    (ha : physicalUnit i (g.comp (sourceMap i k)) a (u a))
    (hb : physicalUnit i (g.comp (sourceMap i k)) b (u b))
    (ha' : physicalUnit (i.succAbove k) (g.comp (fixedTargetMap i k)) a (v a))
    (hb' : physicalUnit (i.succAbove k) (g.comp (fixedTargetMap i k)) b (v b)) :
    residueEdge (i.succAbove k) (g.comp (fixedTargetMap i k)) v a b =
      residueEdge i (g.comp (sourceMap i k)) u a b := by
  let j := i.succAbove k
  let f := g.comp (sourceMap i k)
  let f' := g.comp (fixedTargetMap i k)
  let x n := physical i f (X n)
  let y n := physical j f' (X n)
  have hs : (AlgHom.id ℂ S) ∘ y = scale sexticWeight (sourceScale i k g : S) x :=
    funext (physical_rescale i k g)
  have he := edgeForm_changeFrame ℂ (AlgHom.id ℂ S) (sourceScale i k g) y v x u hs
    (smoothF (57 : ℂ) Complex.I) ambientTest
    (homogeneous_of_character (smoothF_homogeneous (57 : ℂ) Complex.I)) test_homogeneous a b
  rw [show aeval y = physical j f' from physical_aeval j f',
    show aeval x = physical i f from physical_aeval i f] at he
  have he' := he ha' hb' ha hb
  rw [deRhamMap_id, LinearMap.id_apply] at he'
  exact he'

/-- One actual projective residue edge, across distinct native anchors and arbitrary homogeneous
pivots, after restriction to the open where the weight-two derivative is invertible. -/
theorem native_projective_cross (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (a b : Option (Fin 3)) (u v : Fin 5 → S)
    (ha : gradientUnit i a (g.comp (sourceMap i k)) (u (chartIndex i a)))
    (hb : gradientUnit (i.succAbove k) b (g.comp (fixedTargetMap i k)) (v (chartIndex (i.succAbove k) b)))
    (hw : gradientUnit i none (g.comp (sourceMap i k)) (u (Fin.last 4)))
    (hw' : gradientUnit (i.succAbove k) none (g.comp (fixedTargetMap i k)) (v (Fin.last 4)))
    (ha' : physicalUnit (i.succAbove k) (g.comp (fixedTargetMap i k)) (chartIndex i a) (v (chartIndex i a))) :
    let j := i.succAbove k
    let f := g.comp (sourceMap i k)
    let f' := g.comp (fixedTargetMap i k)
    edgeAt i k g + gauge j b f' _ hb =
      gauge i a f _ ha + residueEdge j f' v (chartIndex i a) (chartIndex j b) := by
  let j := i.succAbove k
  let f := g.comp (sourceMap i k)
  let f' := g.comp (fixedTargetMap i k)
  have hga : physicalUnit i f (chartIndex i a) (u (chartIndex i a)) :=
    (physical_gradientUnit i a f _).mp ha
  have hgb : physicalUnit j f' (chartIndex j b) (v (chartIndex j b)) :=
    (physical_gradientUnit j b f' _).mp hb
  have hgw : physicalUnit i f (Fin.last 4) (u (Fin.last 4)) :=
    (physical_gradientUnit i none f _).mp hw
  have hgw' : physicalUnit j f' (Fin.last 4) (v (Fin.last 4)) :=
    (physical_gradientUnit j none f' _).mp hw'
  have hr := residue_change i k g (chartIndex i a) (Fin.last 4) u v hga hgw ha' hgw'
  have ht := residue_triangle j f' v (chartIndex i a) (chartIndex j b) ha' hgb hgw'
  exact (cross_gauges i k g a b u v ha hb hw hw').trans
    (congrArg (fun t => gauge i a (g.comp (sourceMap i k)) _ ha + t)
      ((congrArg (fun t => t - _) hr.symm).trans ht))

end CycleQ2MarkedHomogeneousLifts

namespace CycleQ2MarkedHomogeneousLifts
open MvPolynomial HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2GeometricIncidenceProj CycleQ2GeometricLiteralDirection
open CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartDerivatives CycleQ2IncidenceEquations
open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldResidueMinors
  CycleQ2LiteralThreefoldResidueFrame CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldTestGauge CycleQ2LiteralThreefoldTestClass
  CycleQ2WeightedCechEdges CycleQ2WeightedEdgeOrientation
  CycleQ2ExteriorSectionNaturality CycleQ2GeometricAffineOverlap
variable {S U : Type} [CommRing S] [Algebra ℂ S] [CommRing U] [Algebra ℂ U]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem gradientUnit_map (h : S →ₐ[ℂ] U) (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S)
    (u : S) (hu : gradientUnit i a f u) : gradientUnit i a (h.comp f) (h u) := by
  exact (map_mul h u (chartEval i f (pivotDerivative i a (seedF i)))).symm.trans ((congrArg h hu).trans (map_one h))

theorem map_lift (h : S →ₐ[ℂ] U) (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S)
    (u : S) (hu : gradientUnit i a f u) :
    mapLift h (lift i a f u hu) = lift i a (h.comp f) (h u) (gradientUnit_map h i a f u hu) := by
  apply lift_ext
  funext b
  apply TrivSqZeroExt.ext
  · rfl
  · change h (u * chartEval i f (test i) * chartEval i f (pivotDerivative i a (X b))) = h u * h _ * h _
    rw [map_mul, map_mul]
    rfl

theorem map_two (h : S →ₐ[ℂ] U) (ω : deRhamModule ℂ S 2) :
    deRhamMap h 2 ω = exteriorDifferentialMap h 2 ω := by
  let E := exteriorDifferentialMap h 2
  let A := exteriorPower.ιMulti S 2 '' {v : Fin 2 → Ω[S⁄ℂ] | Set.range v ⊆ Set.range (D ℂ S)}
  have hA : Submodule.span S A = ⊤ := exteriorPower.ιMulti_span_of_span S 2 Ω[S⁄ℂ] (span_range_derivation ℂ S)
  have hω : ω ∈ Submodule.span S A := hA.symm ▸ Submodule.mem_top
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    choose a ha using (fun b : Fin 2 => hv (Set.mem_range_self b))
    have he : v = D ℂ S ∘ a := funext (fun b => (ha b).symm)
    rw [he, exteriorDifferentialMap_wedge]
    apply Subtype.ext
    change deRhamAlgMap h (ExteriorAlgebra.ιMulti S 2 (D ℂ S ∘ a)) = ExteriorAlgebra.ιMulti U 2 _
    simp [ExteriorAlgebra.ιMulti_apply, Function.comp_def, Matrix.vecTail, kaehlerMap_D, differentialMap_D]
  | zero => exact (deRhamMap h 2).map_zero.trans E.map_zero.symm
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => rw [deRhamMap_smul, map_smulₛₗ, hx]; rfl

private theorem value_congr {i : Fin 4} {x y z w : Lift i S} (hx : x = z) (hy : y = w)
    (h : ∀ a, (x.x a).fst = (y.x a).fst) (hh : ∀ a, (z.x a).fst = (w.x a).fst) : value x y h = value z w hh := by
  subst z; subst w; rfl

theorem gauge_map (h : S →ₐ[ℂ] U) (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S)
    (u : S) (hu : gradientUnit i a f u) :
    deRhamMap h 2 (gauge i a f u hu) = gauge i a (h.comp f) (h u) (gradientUnit_map h i a f u hu) := by
  exact (map_two h _).trans ((value_map (canonical i f) (lift i a f u hu) _ h).trans
    (value_congr (mapLift_canonical h i f) (map_lift h i a f u hu) _ _))

theorem residueEdge_map (h : S →ₐ[ℂ] U) (i : Fin 4) (f : T i →ₐ[ℂ] S) (u : Fin 5 → S) (a b : Fin 5) :
    deRhamMap h 2 (residueEdge i f u a b) = residueEdge i (h.comp f) (h ∘ u) a b := by
  unfold residueEdge
  exact edgeForm_map ℂ h geometricWeight _ u _ a b

theorem poleVertex_diff (i : Fin 4) (f : T i →ₐ[ℂ] S) (u : Fin 5 → S) (a b : Fin 5)
    (ha : physicalUnit i f a (u a)) (hb : physicalUnit i f b (u b)) :
    let V j := CycleQ2WeightedVertexOrientation.vertexForm ℂ geometricWeight (fun j => physical i f (X j))
      (smoothF (57 : ℂ) Complex.I) ambientTest j (u j)
    deRhamDiff ℂ S 2 (residueEdge i f u a b) = V b - V a := by
  let x j := physical i f (X j)
  have he := CycleQ2WeightedVertexOrientation.pair_of_inverses ℂ geometricWeight x (smoothF (57 : ℂ) Complex.I)
    ambientTest (homogeneous_of_character (smoothF_homogeneous (57 : ℂ) Complex.I)) test_homogeneous
    (by decide) (by rw [show aeval x = physical i f from physical_aeval i f]; exact physical_seed i f)
    a b (u a) (u b) (by rwa [show aeval x = physical i f from physical_aeval i f])
      (by rwa [show aeval x = physical i f from physical_aeval i f])
  rw [show aeval x = physical i f from physical_aeval i f] at he
  exact he

/-- On a pivot overlap the vertex discrepancy is the derivative of the same gauge
that corrects its edge; the fixed weight-two vertex identity propagates to that pivot. -/
theorem vertex_discrepancy (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S) (u : Fin 5 → S)
    (ha : gradientUnit i a f (u (chartIndex i a))) (hw : gradientUnit i none f (u (Fin.last 4))) :
    let V j := CycleQ2WeightedVertexOrientation.vertexForm ℂ geometricWeight (fun j => physical i f (X j))
      (smoothF (57 : ℂ) Complex.I) ambientTest j (u j)
    V (chartIndex i a) - deRhamDiff ℂ S 2 (gauge i a f _ ha) =
      V (Fin.last 4) - deRhamDiff ℂ S 2 (gauge i none f _ hw) := by
  dsimp only
  have h := congrArg (deRhamDiff ℂ S 2) (gauge_to_w i a f u ha hw)
  rw [map_add, poleVertex_diff i f u (chartIndex i a) (Fin.last 4)
    ((physical_gradientUnit i a f _).mp ha) ((physical_gradientUnit i none f _).mp hw)] at h
  rw [← h]
  abel

end CycleQ2MarkedHomogeneousLifts

namespace CycleQ2MarkedHomogeneousLifts
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GeometricIncidenceProj CycleQ2GeometricLiteralDirection
open CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartDerivatives CycleQ2IncidenceEquations
open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldTestGauge CycleQ2LiteralThreefoldTestClass
  CycleQ2WeightedCechEdges CycleQ2LiteralAbelJacobiEquations
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S U : Type} [CommRing S] [Algebra ℂ S] [CommRing U] [Algebra ℂ U]

abbrev physicalPartial (i : Fin 4) (f : T i →ₐ[ℂ] S) (j : Fin 5) : S :=
  physical i f (pderiv j (smoothF (57 : ℂ) Complex.I))

private theorem inv_unique {a b d : S} (ha : a * d = 1) (hb : b * d = 1) : a = b := by
  calc
    a = a * (b*d) := by rw [hb,mul_one]
    _ = b * (a*d) := by ring
    _ = b := by rw [ha,mul_one]

private theorem inverse_eq {d x : S} (hx : x * d = 1) : Ring.inverse d = x :=
  inv_unique (Ring.inverse_mul_cancel _ (isUnit_iff_exists_inv'.mpr ⟨x,hx⟩)) hx

private theorem punit_map (h : S →ₐ[ℂ] U) (i : Fin 4) (f : T i →ₐ[ℂ] S)
    (a : Fin 5) (u : S) (hu : physicalUnit i f a u) : physicalUnit i (h.comp f) a (h u) :=
  (map_mul h u (physicalPartial i f a)).symm.trans ((congrArg h hu).trans (map_one h))

theorem native_cross_of_restriction (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (a b : Option (Fin 3)) (u v : Fin 5 → S)
    (ha : gradientUnit i a (g.comp (sourceMap i k)) (u (chartIndex i a)))
    (hb : gradientUnit (i.succAbove k) b (g.comp (fixedTargetMap i k)) (v (chartIndex (i.succAbove k) b)))
    (ha' : physicalUnit (i.succAbove k) (g.comp (fixedTargetMap i k)) (chartIndex i a) (v (chartIndex i a)))
    (h : S →ₐ[ℂ] U) (hinj : Function.Injective (deRhamMap h 2))
    (h₁ : IsUnit (h (physicalPartial i (g.comp (sourceMap i k)) (Fin.last 4))))
    (h₂ : IsUnit (h (physicalPartial (i.succAbove k) (g.comp (fixedTargetMap i k)) (Fin.last 4)))) :
    let j := i.succAbove k
    let f := g.comp (sourceMap i k)
    let f' := g.comp (fixedTargetMap i k)
    edgeAt i k g + gauge j b f' _ hb =
      gauge i a f _ ha + residueEdge j f' v (chartIndex i a) (chartIndex j b) := by
  dsimp only
  let j := i.succAbove k
  let f := g.comp (sourceMap i k)
  let f' := g.comp (fixedTargetMap i k)
  let A := chartIndex i a
  let B := chartIndex j b
  let s (n : Fin 5) := Ring.inverse (h (physicalPartial i f n))
  let t (n : Fin 5) := Ring.inverse (h (physicalPartial j f' n))
  have sa : s A = h (u A) := inverse_eq (punit_map h i f A _ ((physical_gradientUnit i a f _).mp ha))
  have ta : t A = h (v A) := inverse_eq (punit_map h j f' A _ ha')
  have tb : t B = h (v B) := inverse_eq (punit_map h j f' B _ ((physical_gradientUnit j b f' _).mp hb))
  have haU : gradientUnit i a (h.comp f) (s A) := sa.symm ▸ gradientUnit_map h i a f _ ha
  have hbU : gradientUnit j b (h.comp f') (t B) := tb.symm ▸ gradientUnit_map h j b f' _ hb
  have haU' : physicalUnit j (h.comp f') A (t A) := ta.symm ▸ punit_map h j f' A _ ha'
  have hw := (physical_gradientUnit i none (h.comp f) (s (Fin.last 4))).mpr (Ring.inverse_mul_cancel _ h₁)
  have hw' := (physical_gradientUnit j none (h.comp f') (t (Fin.last 4))).mpr (Ring.inverse_mul_cancel _ h₂)
  have hh := native_projective_cross i k (h.comp g) a b s t haU hbU hw hw' haU'
  apply hinj
  simp only [map_add, gauge_map, residueEdge_map]
  rw [map_two h (edgeAt i k g), edgeAt_map]
  change edgeAt i k (h.comp g) + gauge j b (h.comp f') (h (v B)) _ =
    gauge i a (h.comp f) (h (u A)) _ + residueEdge j (h.comp f') (h ∘ v) A B
  have e : residueEdge j (h.comp f') t A B = residueEdge j (h.comp f') (h ∘ v) A B := by
    unfold residueEdge edgeForm
    rw [ta, tb]; rfl
  change edgeAt i k (h.comp g) + gauge j b (h.comp f') (t B) hbU =
    gauge i a (h.comp f) (s A) haU + residueEdge j (h.comp f') t A B at hh
  rw [e] at hh
  simpa only [tb,sa] using hh

theorem native_cross_regular [Algebra.FormallySmooth ℂ S]
    (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (a b : Option (Fin 3)) (u v : Fin 5 → S)
    (ha : gradientUnit i a (g.comp (sourceMap i k)) (u (chartIndex i a)))
    (hb : gradientUnit (i.succAbove k) b (g.comp (fixedTargetMap i k)) (v (chartIndex (i.succAbove k) b)))
    (ha' : physicalUnit (i.succAbove k) (g.comp (fixedTargetMap i k)) (chartIndex i a) (v (chartIndex i a)))
    (hr : IsRegular (physicalPartial i (g.comp (sourceMap i k)) (Fin.last 4) *
      physicalPartial (i.succAbove k) (g.comp (fixedTargetMap i k)) (Fin.last 4))) :
    let j := i.succAbove k
    let f := g.comp (sourceMap i k)
    let f' := g.comp (fixedTargetMap i k)
    edgeAt i k g + gauge j b f' _ hb = gauge i a f _ ha + residueEdge j f' v (chartIndex i a) (chartIndex j b) := by
  let f := g.comp (sourceMap i k)
  let f' := g.comp (fixedTargetMap i k)
  let d := physicalPartial i f (Fin.last 4) * physicalPartial (i.succAbove k) f' (Fin.last 4)
  let R := Localization.Away d
  let h := IsScalarTower.toAlgHom ℂ S R
  have e : IsUnit (h (physicalPartial i f (Fin.last 4)) * h (physicalPartial (i.succAbove k) f' (Fin.last 4))) := by
    rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit d
  exact native_cross_of_restriction i k g a b u v ha hb ha' h
    (restrict_forms_injective ℂ S R d hr 2) (isUnit_of_mul_isUnit_left e) (isUnit_of_mul_isUnit_right e)


theorem marked_normal_partial : pderiv (Fin.last 4) (smoothF (57 : ℂ) Complex.I) =
    3 * X (Fin.last 4)^2 := by
  rw [smoothF, seedG, CycleQ2SegreSeed.seedG_expanded]
  simp [smoothB, smoothA, smoothH, smoothK, Derivation.leibniz, pderiv_pow]
  all_goals ring

theorem physicalPartial_w (i : Fin 4) (f : T i →ₐ[ℂ] S) :
    physicalPartial i f (Fin.last 4) = 3 * f (q i (wPolynomial i)) ^ 2 := by
  unfold physicalPartial
  rw [marked_normal_partial, map_mul, map_ofNat, map_pow]
  rfl

theorem regular_three : IsRegular (3 : S) := by
  have hu : IsUnit (3 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have h := hu.map (algebraMap ℂ S)
  simpa only [map_ofNat] using h.isRegular

theorem regular_cross_denominator (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (h : IsRegular ((g.comp (sourceMap i k)) (q i (wPolynomial i)))) :
    IsRegular (physicalPartial i (g.comp (sourceMap i k)) (Fin.last 4) *
      physicalPartial (i.succAbove k) (g.comp (fixedTargetMap i k)) (Fin.last 4)) := by
  let j := i.succAbove k
  let f := g.comp (sourceMap i k)
  let f' := g.comp (fixedTargetMap i k)
  have eq : f' (q j (wPolynomial j)) = (sourceScale i k g : S)^2 * f (q i (wPolynomial i)) :=
    physical_rescale i k g (Fin.last 4)
  rw [physicalPartial_w, physicalPartial_w]
  exact (regular_three.mul (h.pow 2)).mul (regular_three.mul ((eq ▸
    ((sourceScale i k g).isUnit.pow 2).isRegular.mul h).pow 2))
end CycleQ2MarkedHomogeneousLifts

namespace CycleQ2MarkedHomogeneousLifts
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GeometricIncidenceProj CycleQ2GeometricLiteralDirection
open CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartDerivatives CycleQ2IncidenceEquations
open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldTestGauge CycleQ2LiteralThreefoldTestClass
  CycleQ2WeightedCechEdges CycleQ2LiteralAbelJacobiEquations
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] fixedAmbientAlgebra fixedAmbientTower sourceFixedAlgebra sourceFixedTower
variable {S U : Type} [CommRing S] [Algebra ℂ S] [CommRing U] [Algebra ℂ U]

abbrev agrees (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (a b : Option (Fin 3)) (u v : Fin 5 → S)
    (ha : gradientUnit i a (g.comp (sourceMap i k)) (u (chartIndex i a)))
    (hb : gradientUnit (i.succAbove k) b (g.comp (fixedTargetMap i k)) (v (chartIndex (i.succAbove k) b))) :=
  let j := i.succAbove k
  let f := g.comp (sourceMap i k)
  let f' := g.comp (fixedTargetMap i k)
  edgeAt i k g + gauge j b f' _ hb = gauge i a f _ ha + residueEdge j f' v (chartIndex i a) (chartIndex j b)

private theorem equality_of_inverses {d u v : S} (h : u*d=1) (h' : v*d=1) : u=v :=
  calc
    _ = u * (v*d) := by rw [h',mul_one]
    _ = v * (u*d) := by ring
    _ = _ := by rw [h,mul_one]

theorem map_agrees (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (a b : Option (Fin 3)) (u v : Fin 5 → S)
    (ha : gradientUnit i a (g.comp (sourceMap i k)) (u (chartIndex i a)))
    (hb : gradientUnit (i.succAbove k) b (g.comp (fixedTargetMap i k)) (v (chartIndex (i.succAbove k) b)))
    (ha' : physicalUnit (i.succAbove k) (g.comp (fixedTargetMap i k)) (chartIndex i a) (v (chartIndex i a)))
    (hh : agrees i k g a b u v ha hb) (h : S →ₐ[ℂ] U) (u' v' : Fin 5 → U)
    (haU : gradientUnit i a ((h.comp g).comp (sourceMap i k)) (u' (chartIndex i a)))
    (hbU : gradientUnit (i.succAbove k) b ((h.comp g).comp (fixedTargetMap i k)) (v' (chartIndex (i.succAbove k) b)))
    (haa : physicalUnit (i.succAbove k) ((h.comp g).comp (fixedTargetMap i k)) (chartIndex i a) (v' (chartIndex i a))) :
    agrees i k (h.comp g) a b u' v' haU hbU := by
  let j := i.succAbove k
  let f := g.comp (sourceMap i k)
  let f' := g.comp (fixedTargetMap i k)
  let A := chartIndex i a
  let B := chartIndex j b
  have hA : h (u A) = u' A := equality_of_inverses (gradientUnit_map h i a f _ ha) haU
  have hB : h (v B) = v' B := equality_of_inverses (gradientUnit_map h j b f' _ hb) hbU
  have hA' : h (v A) = v' A := equality_of_inverses
    ((map_mul h _ _).symm.trans ((congrArg h ha').trans (map_one h))) haa
  have he := congrArg (deRhamMap h 2) hh
  simp only [map_add, gauge_map, residueEdge_map] at he
  rw [map_two h (edgeAt i k g), edgeAt_map] at he
  have hr : residueEdge j (h.comp f') (h ∘ v) A B = residueEdge j (h.comp f') v' A B := by
    unfold residueEdge edgeForm
    simp only [Function.comp_apply, hA', hB]
  change edgeAt i k (h.comp g) + gauge j b (h.comp f') (h (v B)) _ =
    gauge i a (h.comp f) (h (u A)) _ + residueEdge j (h.comp f') (h ∘ v) A B at he
  rw [hr] at he
  change edgeAt i k (h.comp g) + gauge j b (h.comp f') (v' B) _ =
    gauge i a (h.comp f) (u' A) _ + residueEdge j (h.comp f') v' A B
  simpa only [hA,hB] using he

private theorem chart_formallySmooth (i : Fin 4) : Algebra.FormallySmooth ℂ (T i) := by
  have h : AlgebraicGeometry.Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ (T i)))) :=
    letI := CycleQ2LiteralAmbientCharts.affine_smooth i
    SmoothOfRelativeDimension.smooth 3 _
  have hh := RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).mp h)
  exact hh.formallySmooth

/-- A universal two-pivot overlap. The third factor expresses the first pivot in the second frame. -/
def overlapDenominator (i : Fin 4) (k : Fin 3) (a b : Option (Fin 3)) : FixedOverlap i k :=
  physicalPartial i (sourceMap i k) (chartIndex i a) *
    physicalPartial (i.succAbove k) (fixedTargetMap i k) (chartIndex (i.succAbove k) b) *
    physicalPartial (i.succAbove k) (fixedTargetMap i k) (chartIndex i a)

private abbrev UPair (i : Fin 4) (k : Fin 3) (a b : Option (Fin 3)) := Localization.Away (overlapDenominator i k a b)

private instance source_fixed_local (i : Fin 4) (k : Fin 3) :
    IsLocalization.Away (q i (X (some k))) (FixedOverlap i k) :=
  inferInstanceAs (IsLocalization.Away (Ideal.Quotient.mk (Ideal.span {literalEquation i}) (X (some k)))
    (Localization.Away (Ideal.Quotient.mk (Ideal.span {literalEquation i}) (X (some k)))))

theorem all_native_edges (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (a b : Option (Fin 3)) (u v : Fin 5 → S)
    (ha : gradientUnit i a (g.comp (sourceMap i k)) (u (chartIndex i a)))
    (hb : gradientUnit (i.succAbove k) b (g.comp (fixedTargetMap i k)) (v (chartIndex (i.succAbove k) b)))
    (ha' : physicalUnit (i.succAbove k) (g.comp (fixedTargetMap i k)) (chartIndex i a) (v (chartIndex i a))) :
    agrees i k g a b u v ha hb := by
  let j := i.succAbove k
  let A := chartIndex i a
  let B := chartIndex j b
  let R := FixedOverlap i k
  let Z := UPair i k a b
  let m := IsScalarTower.toAlgHom ℂ R Z
  let f := m.comp (sourceMap i k)
  let f' := m.comp (fixedTargetMap i k)
  let x := physicalPartial i (sourceMap i k) A
  let y := physicalPartial j (fixedTargetMap i k) B
  let z := physicalPartial j (fixedTargetMap i k) A
  have h0 : IsUnit (m x * m y * m z) := by
    rw [← map_mul, ← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (overlapDenominator i k a b)
  have hxy := isUnit_of_mul_isUnit_left h0
  let v₁ n := Ring.inverse (physicalPartial i f n)
  let v₂ n := Ring.inverse (physicalPartial j f' n)
  have hx : gradientUnit i a f (v₁ A) := (physical_gradientUnit i a f _).mpr (Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_left hxy))
  have hy : gradientUnit j b f' (v₂ B) := (physical_gradientUnit j b f' _).mpr (Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_right hxy))
  have hz : physicalUnit j f' A (v₂ A) := Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_right h0)
  letI := chart_formallySmooth i
  letI : Algebra.FormallySmooth (T i) R := Algebra.FormallySmooth.of_isLocalization (Submonoid.powers (q i (X (some k))))
  letI : Algebra.FormallySmooth ℂ R := Algebra.FormallySmooth.comp ℂ (T i) R
  letI : Algebra.FormallySmooth R Z := Algebra.FormallySmooth.of_isLocalization (Submonoid.powers (overlapDenominator i k a b))
  letI : Algebra.FormallySmooth ℂ Z := Algebra.FormallySmooth.comp ℂ R Z
  have hreg : IsRegular (f (q i (wPolynomial i))) :=
    map_regular_localization R Z (Submonoid.powers (overlapDenominator i k a b)) _
      (map_regular_localization (T i) R (Submonoid.powers (q i (X (some k)))) _ (w_regular i))
  have he := native_cross_regular i k m a b v₁ v₂ hx hy hz (regular_cross_denominator i k m hreg)
  have hg : IsUnit (g (overlapDenominator i k a b)) := by
    change IsUnit (g (x*y*z))
    rw [map_mul,map_mul]
    exact ((isUnit_iff_exists_inv'.mpr ⟨_,(physical_gradientUnit i a _ _).mp ha⟩).mul
      (isUnit_iff_exists_inv'.mpr ⟨_,(physical_gradientUnit j b _ _).mp hb⟩)).mul
        (isUnit_iff_exists_inv'.mpr ⟨_,ha'⟩)
  let L : Z →ₐ[ℂ] S := IsLocalization.Away.liftAlgHom (overlapDenominator i k a b) (f := g) hg
  have hL : L.comp m = g := by
    apply AlgHom.ext
    intro r
    exact IsLocalization.Away.lift_eq (S := Z) (g := g.toRingHom) _ hg r
  have hu' : gradientUnit i a ((L.comp m).comp (sourceMap i k)) (u A) := hL.symm ▸ ha
  have hv' : gradientUnit j b ((L.comp m).comp (fixedTargetMap i k)) (v B) := hL.symm ▸ hb
  have hva : physicalUnit j ((L.comp m).comp (fixedTargetMap i k)) A (v A) := hL.symm ▸ ha'
  simpa only [hL] using map_agrees i k m a b v₁ v₂ hx hy hz he L u v hu' hv' hva

end CycleQ2MarkedHomogeneousLifts

#print axioms CycleQ2MarkedHomogeneousLifts.all_native_edges
#print axioms CycleQ2MarkedHomogeneousLifts.vertex_discrepancy

namespace CycleQ2MarkedHomogeneousLifts
open MvPolynomial CycleQ2DoublePoleWeights CycleQ2GeometricIncidenceProj CycleQ2GeometricLiteralDirection
open CycleQ2IncidenceDehomogenizedChart CycleQ2LiteralThreefoldChartLift
open CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldTestEdges
open CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralThreefoldLiftDifference
open CycleQ2LiteralAbelJacobiContraction CycleQ2IncidenceEquations
open CycleQ2IncidenceChartDerivatives CycleQ2LiteralThreefoldKodairaSpencer
open CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps
open CycleQ2LiteralThreefoldTestGauge CycleQ2LiteralThreefoldTestClass CycleQ2WeightedCechEdges
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Type} [CommRing S] [Algebra ℂ S]

/-- Transport the inverse of a homogeneous gradient from the source chart to the target chart. -/
theorem transport_inverse (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (a : Fin 5) (u : S) (ha : physicalUnit i (g.comp (sourceMap i k)) a u) :
    physicalUnit (i.succAbove k) (g.comp (fixedTargetMap i k)) a
      (scaleInverse (sourceScale i k g) (6-geometricWeight a) u) := by
  let j := i.succAbove k
  let f := g.comp (sourceMap i k)
  let f' := g.comp (fixedTargetMap i k)
  let x n := physical i f (X n)
  let y n := physical j f' (X n)
  have hs : y = scale geometricWeight (sourceScale i k g : S) x := funext (physical_rescale i k g)
  have hx : u * aeval x (pderiv a (smoothF (57 : ℂ) Complex.I)) = 1 := by
    rwa [show aeval x = physical i f from physical_aeval i f]
  have hwt : geometricWeight a ≤ 6 := by fin_cases a <;> decide
  have he := scaleInverse_spec geometricWeight (sourceScale i k g) x (smoothF (57 : ℂ) Complex.I)
    (homogeneous_of_character (smoothF_homogeneous (57 : ℂ) Complex.I)) a hwt u hx
  rwa [←hs, show aeval y = physical j f' from physical_aeval j f'] at he

/-- Every pair of valid homogeneous pivots has the edge comparison over the given algebra.
The target frame uses its canonical inverses, including the transported source pivot. -/
theorem edge_of_two_units (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S)
    (a b : Option (Fin 3)) (u v : S)
    (ha : gradientUnit i a (g.comp (sourceMap i k)) u)
    (hb : gradientUnit (i.succAbove k) b (g.comp (fixedTargetMap i k)) v) :
    let j := i.succAbove k
    let f := g.comp (sourceMap i k)
    let f' := g.comp (fixedTargetMap i k)
    edgeAt i k g + gauge j b f' v hb = gauge i a f u ha +
      residueEdge j f' (fun n => Ring.inverse (physicalPartial j f' n)) (chartIndex i a) (chartIndex j b) := by
  dsimp only
  let j := i.succAbove k
  let f' := g.comp (fixedTargetMap i k)
  let q n := Ring.inverse (physicalPartial j f' n)
  have ht := transport_inverse i k g (chartIndex i a) u ((physical_gradientUnit i a _ u).mp ha)
  have hk := (physical_gradientUnit j b f' v).mp hb
  have e : q (chartIndex j b) = v := by
    have e' : q (chartIndex j b) * physicalPartial j f' (chartIndex j b) = 1 :=
      Ring.inverse_mul_cancel _ (isUnit_iff_exists_inv'.mpr ⟨v,hk⟩)
    calc
      _ = q (chartIndex j b) * (v * physicalPartial j f' (chartIndex j b)) := by rw [hk,mul_one]
      _ = v * (q (chartIndex j b) * physicalPartial j f' (chartIndex j b)) := by ring
      _ = v := by rw [e',mul_one]
  have hA : physicalUnit j f' (chartIndex i a) (q (chartIndex i a)) :=
    Ring.inverse_mul_cancel _ (isUnit_iff_exists_inv'.mpr ⟨_,ht⟩)
  subst v
  exact all_native_edges i k g a b (fun _ => u) q ha hb hA
end CycleQ2MarkedHomogeneousLifts
#print axioms CycleQ2MarkedHomogeneousLifts.edge_of_two_units

namespace CycleQ2MarkedHomogeneousLifts
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GeometricIncidenceProj CycleQ2GeometricLiteralDirection
open CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartDerivatives CycleQ2IncidenceEquations
open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
open CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference
open CycleQ2LiteralThreefoldTestGauge CycleQ2LiteralThreefoldTestClass
open CycleQ2WeightedCechEdges CycleQ2LiteralAbelJacobiEquations
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem same_anchor_on_w (i : Fin 4) (a b : Option (Fin 3)) (f : T i →ₐ[ℂ] S) (u : Fin 5 → S)
    (ha : gradientUnit i a f (u (chartIndex i a))) (hb : gradientUnit i b f (u (chartIndex i b)))
    (hw : gradientUnit i none f (u (Fin.last 4))) :
    gauge i b f _ hb = gauge i a f _ ha + residueEdge i f u (chartIndex i a) (chartIndex i b) := by
  have h := (gauge_to_w i a f u ha hw).trans (gauge_to_w i b f u hb hw).symm
  rw [←residue_triangle i f u _ _ ((physical_gradientUnit i a f _).mp ha)
    ((physical_gradientUnit i b f _).mp hb) ((physical_gradientUnit i none f _).mp hw)]
  exact (eq_sub_of_add_eq h.symm).trans (by abel)

/-- On smooth marked chart algebras with regular weight-two coordinate, the canonical edge
within one native anchor vanishes and the projective two-form is the difference of gauges. -/
theorem same_anchor [Algebra.FormallySmooth ℂ S] (i : Fin 4) (a b : Option (Fin 3)) (f : T i →ₐ[ℂ] S) (u : Fin 5 → S)
    (ha : gradientUnit i a f (u (chartIndex i a))) (hb : gradientUnit i b f (u (chartIndex i b)))
    (hr : IsRegular (f (q i (wPolynomial i)))) :
    gauge i b f _ hb = gauge i a f _ ha + residueEdge i f u (chartIndex i a) (chartIndex i b) := by
  let d := physicalPartial i f (Fin.last 4)
  let B := Localization.Away d
  let h := IsScalarTower.toAlgHom ℂ S B
  have hr' : IsRegular d := by
    change IsRegular (physicalPartial i f (Fin.last 4))
    rw [physicalPartial_w]
    exact regular_three.mul (hr.pow 2)
  apply restrict_forms_injective ℂ S B d hr' 2
  let v n := Ring.inverse (h (physicalPartial i f n))
  have inv (j : Fin 5) (hj : physicalUnit i f j (u j)) : v j = h (u j) := by
    have h₁ : h (u j) * h (physicalPartial i f j) = 1 := (map_mul h _ _).symm.trans ((congrArg h hj).trans (map_one h))
    have h₂ : v j * h (physicalPartial i f j) = 1 := Ring.inverse_mul_cancel _ (isUnit_iff_exists_inv'.mpr ⟨_,h₁⟩)
    calc
      _ = v j * (h (u j) * h (physicalPartial i f j)) := by rw [h₁,mul_one]
      _ = h (u j) * (v j * h (physicalPartial i f j)) := by ring
      _ = _ := by rw [h₂,mul_one]
  have ea := inv _ ((physical_gradientUnit i a f _).mp ha)
  have eb := inv _ ((physical_gradientUnit i b f _).mp hb)
  have ha' : gradientUnit i a (h.comp f) (v (chartIndex i a)) := ea.symm ▸ gradientUnit_map h i a f _ ha
  have hb' : gradientUnit i b (h.comp f) (v (chartIndex i b)) := eb.symm ▸ gradientUnit_map h i b f _ hb
  have hw := (physical_gradientUnit i none (h.comp f) (v (Fin.last 4))).mpr
    (Ring.inverse_mul_cancel _ (IsLocalization.Away.algebraMap_isUnit (S := B) d))
  have e := same_anchor_on_w i a b (h.comp f) v ha' hb' hw
  have er : residueEdge i (h.comp f) v (chartIndex i a) (chartIndex i b) =
      residueEdge i (h.comp f) (h ∘ u) (chartIndex i a) (chartIndex i b) := by
    unfold residueEdge edgeForm; simp only [Function.comp_apply, ea, eb]
  rw [er] at e
  simp only [map_add, gauge_map, residueEdge_map]
  simpa only [ea,eb] using e

end CycleQ2MarkedHomogeneousLifts
#print axioms CycleQ2MarkedHomogeneousLifts.same_anchor
