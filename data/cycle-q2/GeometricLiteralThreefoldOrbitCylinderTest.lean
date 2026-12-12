import Proposal.GeometricLiteralThreefoldOrbitActionCharts
import Proposal.GeometricLiteralThreefoldLiftTransition
import Proposal.GeometricLiteralThreefoldOverlapAtlas
import Proposal.GeometricChartSectionPullback
import Proposal.GeometricLiteralThreefoldOrbitLiftJet
import Proposal.GeometricLiteralThreefoldLiftNormalization
import Proposal.GeometricLiteralThreefoldOrbitHodgePullback
import Proposal.GeometricLiteralThreefoldOrbitActionInclusion
import Proposal.GeometricLiteralThreefoldOrbitCech
import Proposal.GeometricLiteralThreefoldTestClass
import Proposal.GeometricLiteralThreefoldOrbitVolumeAction
import Proposal.GeometricLiteralThreefoldOrbitGauge
import Proposal.GeometricLiteralThreefoldOrbitCylinderPull
import Proposal.GeometricLiteralAbelJacobiQTest
import Proposal.GeometricSheafCohomologyScalar

/-!
# Cyclic invariance of the threefold test class and its cylinder pairing

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The induced automorphism on a threefold overlap

The automorphism of the source chart sends its overlap coordinate to a unit
times the same coordinate. It therefore acts on the actual localization, and
the local polynomial and scheme descriptions agree on every subopen.
-/

noncomputable section

namespace CycleQ2LiteralThreefoldOrbitHodgePullback
open CategoryTheory AlgebraicGeometry MvPolynomial
  CycleQ2GeometricIncidenceProj CycleQ2LiteralThreefoldOrbitAction
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiEquations
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldOverlapAtlas CycleQ2LiteralAmbientCharts

attribute [local instance] sourceFixedAlgebra sourceFixedTower sourceFixedLocalization

variable (z : ℂ) (hz : z^3 = 1)

private theorem source_unit (i : Fin 4) (k : Fin 3) :
    IsUnit (((sourceMap i k).comp (chartAction z hz i)) (q i (X (some k)))) := by
  have hs : IsUnit (linearScale z i (i.succAbove k)) :=
    isUnit_iff_ne_zero.mpr (mul_ne_zero (char_ne_zero z hz _) (inv_ne_zero (char_ne_zero z hz _)))
  have hu : IsUnit ((sourceMap i k) (q i (X (some k)))) :=
    IsLocalization.Away.algebraMap_isUnit (S := FixedOverlap i k) (q i (X (some k)))
  have hX : chartPolynomialAction z i (X (some k)) =
      C (linearScale z i (i.succAbove k)) * X (some k) := aeval_X _ _
  change IsUnit (sourceMap i k (chartAction z hz i (Ideal.Quotient.mk _ (X (some k)))))
  rw [chartAction_mk, hX, map_mul, map_mul]
  exact (hs.map (((sourceMap i k).toRingHom.comp (Ideal.Quotient.mk _)).comp C)).mul hu

/-- The literal algebraic pullback of a regular function on the overlap. -/
def overlapAction (i : Fin 4) (k : Fin 3) : FixedOverlap i k →ₐ[ℂ] FixedOverlap i k :=
  overlapLift i k ((sourceMap i k).comp (chartAction z hz i)) (source_unit z hz i k)

theorem overlapAction_source (i : Fin 4) (k : Fin 3) (a : T i) :
    overlapAction z hz i k (sourceMap i k a) = sourceMap i k (chartAction z hz i a) :=
  overlapLift_source i k _ _ a

/-- The affine scheme square for the full localization follows from the source
chart square by composing with its standard principal-open inclusion. -/
theorem overlapIso_equivariant_of_chart (i : Fin 4) (k : Fin 3)
    (hc : chartInclusion i ≫ (threefoldAction z hz).hom =
      Spec.map (CommRingCat.ofHom (chartAction z hz i).toRingHom) ≫ chartInclusion i) :
    (overlapIso i k).hom ≫ (fixedOpen i ⊓ fixedOpen (i.succAbove k)).ι ≫ (threefoldAction z hz).hom =
      Spec.map (CommRingCat.ofHom (overlapAction z hz i k).toRingHom) ≫
        (overlapIso i k).hom ≫ (fixedOpen i ⊓ fixedOpen (i.succAbove k)).ι := by
  rw [← Category.assoc, overlapIso_hom_ι, Category.assoc, hc, ← Category.assoc, ← Spec.map_comp,
    ← Category.assoc, ← Spec.map_comp]
  apply congrArg (fun f => Spec.map f ≫ chartInclusion i)
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun a => (overlapAction_source z hz i k a).symm)

private theorem target_action_of_spec_square {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (u : A →ₐ[ℂ] A) (v : B →ₐ[ℂ] B)
    {X : Scheme.{0}} (j : Spec (CommRingCat.of A) ⟶ X) [Mono j] (g : X ⟶ X)
    (hj : j ≫ g = Spec.map (CommRingCat.ofHom u.toRingHom) ≫ j)
    (he : (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j) ≫ g =
      Spec.map (CommRingCat.ofHom v.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j)
    (a : A) : v (f a) = f (u a) := by
  let F := CommRingCat.ofHom f.toRingHom
  let U := CommRingCat.ofHom u.toRingHom
  let V := CommRingCat.ofHom v.toRingHom
  have hs : Spec.map V ≫ Spec.map F = Spec.map F ≫ Spec.map U :=
    (cancel_mono j).mp (by simpa only [Category.assoc, hj] using he.symm)
  have h : F ≫ V = U ≫ F := Spec.map_inj.mp (by simpa only [Spec.map_comp] using hs)
  exact ConcreteCategory.congr_hom h a

/-- The same overlap pullback also commutes with the restriction from the
target chart, as both affine squares are restrictions of the same scheme map. -/
theorem overlapAction_target_of_chart (i : Fin 4) (k : Fin 3)
    (hc : ∀ l, chartInclusion l ≫ (threefoldAction z hz).hom =
      Spec.map (CommRingCat.ofHom (chartAction z hz l).toRingHom) ≫ chartInclusion l)
    (a : T (i.succAbove k)) :
    overlapAction z hz i k (fixedTargetMap i k a) =
      fixedTargetMap i k (chartAction z hz (i.succAbove k) a) := by
  have he := overlapIso_equivariant_of_chart z hz i k (hc i)
  rw [← Category.assoc, overlapIso_hom_ι_target] at he
  exact target_action_of_spec_square (fixedTargetMap i k) (chartAction z hz (i.succAbove k))
    (overlapAction z hz i k) (chartInclusion _) (threefoldAction z hz).hom (hc _) he a

end CycleQ2LiteralThreefoldOrbitHodgePullback
end

/-!
## Cyclic translates of the native threefold deformation lifts

The affine action uses the full polynomial substitution in the shifted
weight-two coordinate. Pulling a chart lift back and then applying the
inverse substitution produces a lift over the original point.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldOrbitLift

open MvPolynomial CycleQ2IncidenceDehomogenizedChart CycleQ2LiteralAbelJacobiEquations
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldTangentCoordinates
  CycleQ2LiteralThreefoldOrbitAction CycleQ2GeometricLiteralDirection

theorem square_cube (z : ℂ) (hz : z ^ 3 = 1) : (z ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]

theorem action_test (z : ℂ) (hz : z^3 = 1) (i : Fin 4) :
    chartPolynomialAction z i (test i) = C z * test i := by
  rw [test, chartPolynomialAction_homogeneous z hz i test_homogeneous,
    baseScale_six z hz, map_one, one_mul]
  have he : CycleQ2SeedCyclicAction.polynomialAction z ambientTest = C z * ambientTest :=
    CycleQ2LiteralCyclicDeformation.polynomialAction_perturbation z
  rw [he, map_mul, show (dehomogenize i) (C z) = C z from aeval_C _ _]

private theorem char_square (z : ℂ) (j : Fin 5) : char (z^2) j = char z j ^ 2 := by
  fin_cases j <;> simp [char]

private theorem base_square (z : ℂ) (i : Fin 4) : baseScale (z^2) i = baseScale z i ^ 2 := by
  simp [baseScale, char_square]

private theorem linear_square (z : ℂ) (i k : Fin 4) :
    linearScale (z^2) i k = linearScale z i k ^ 2 := by
  simp [linearScale, base_square, char_square, mul_pow]

private theorem linear_cube (z : ℂ) (hz : z^3 = 1) (i k : Fin 4) :
    linearScale z i k ^ 3 = 1 := by
  rw [linearScale, mul_pow, char_cube z hz, baseScale_cube z hz, one_mul]

private theorem compose_eigen (A B : P →ₐ[ℂ] P) (p : P) (c d : ℂ)
    (hA : A p = C c * p) (hB : B p = C d * p) (h : d*c = 1) :
    A (B p) = p := by
  rw [hB, map_mul, show A (C d) = C d from A.commutes d, hA, ← mul_assoc, ← map_mul, h,
    map_one, one_mul]

private theorem raw_eigen (z : ℂ) (hz : z^3 = 1) (i : Fin 4) :
    chartPolynomialAction z i (X none - linearCoordinate i 2 ^ 2) =
      C (baseScale z i ^ 2) * (X none - linearCoordinate i 2 ^ 2) := by
  simp only [map_sub, map_pow, chartPolynomialAction_normal, chartPolynomialAction_linear z hz]
  ring

theorem chart_inverse (z : ℂ) (hz : z ^ 3 = 1) (i : Fin 4) :
    (chartAction z hz i).comp (chartAction (z^2) (square_cube z hz) i) = AlgHom.id ℂ _ := by
  let A := chartPolynomialAction z i
  let B := chartPolynomialAction (z^2) i
  have hL (j : Fin 4) : A (B (linearCoordinate i j)) = linearCoordinate i j := by
    apply compose_eigen A B _ _ _ (chartPolynomialAction_linear z hz i j)
      (chartPolynomialAction_linear (z^2) (square_cube z hz) i j)
    rw [linear_square, ← pow_succ, linear_cube z hz]
  have hN := compose_eigen A B _ _ _ (raw_eigen z hz i) (raw_eigen (z^2) (square_cube z hz) i)
    (show (baseScale (z^2) i)^2 * baseScale z i ^ 2 = 1 by
      rw [base_square, ← pow_mul, ← pow_add]
      exact baseScale_six z hz i)
  have hab : A.comp B = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    cases j with
    | some k =>
      simpa only [linearCoordinate_succAbove, AlgHom.comp_apply, AlgHom.id_apply] using hL (i.succAbove k)
    | none =>
      simp only [map_sub, map_pow, hL] at hN
      change A (B (X none)) = X none
      linear_combination hN
  apply AlgHom.ext
  intro t
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective t
  exact congrArg (q i) (AlgHom.congr_fun hab p)

variable {S U : Type*} [CommRing S] [Algebra ℂ S] [CommRing U] [Algebra ℂ U]

def transform (z : ℂ) (hz : z^3 = 1) {i : Fin 4} (x : Lift i S) : Lift i S :=
  transformBy (chartPolynomialAction z i) z (chartPolynomialAction_seedF z hz i) (action_test z hz i) x

theorem transform_eval (z : ℂ) (hz : z^3 = 1) {i : Fin 4} (x : Lift i S) (p : P) :
    aeval (transform z hz x).x p = scaleJet z (aeval x.x (chartPolynomialAction z i p)) :=
  transformBy_eval _ _ _ _ _ _

theorem transform_liesOver (z : ℂ) (hz : z^3 = 1) {i : Fin 4} {x : Lift i S} {f : T i →ₐ[ℂ] S}
    (hx : LiesOver x f) : LiesOver (transform z hz x) (f.comp (chartAction z hz i)) :=
  transformBy_liesOver _ _ _ _ _ (chartAction_mk z hz i) hx

theorem transform_fst (z : ℂ) (hz : z^3 = 1) {i : Fin 4} (x y : Lift i S)
    (h : ∀ k, (x.x k).fst = (y.x k).fst) (k : Index) :
    ((transform z hz x).x k).fst = ((transform z hz y).x k).fst :=
  transformBy_fst_eq _ _ _ _ _ _ h k

theorem tangentPoint_transform (z : ℂ) (hz : z^3 = 1) {i : Fin 4} (x y : Lift i S)
    (h : ∀ k, (x.x k).fst = (y.x k).fst) :
    tangentPoint (transform z hz x) (transform z hz y) (transform_fst z hz x y h) =
      (scaleJet z).comp ((tangentPoint x y h).comp (chartAction z hz i)) :=
  tangentPoint_transformBy _ _ _ _ _ (chartAction_mk z hz i) _ _ h

theorem mapLift_transform (z : ℂ) (hz : z^3 = 1) (b : S →ₐ[ℂ] U) {i : Fin 4} (x : Lift i S) :
    mapLift b (transform z hz x) = transform z hz (mapLift b x) :=
  mapLift_transformBy _ _ _ _ b x

def actedCanonical (z : ℂ) (hz : z^3 = 1) (i : Fin 4) : Lift i (T i) :=
  transform (z^2) (square_cube z hz) (canonical i (chartAction z hz i))

theorem actedCanonical_liesOver (z : ℂ) (hz : z^3 = 1) (i : Fin 4) :
    LiesOver (actedCanonical z hz i) (AlgHom.id ℂ _) :=
  chart_inverse z hz i ▸ transform_liesOver (z^2) (square_cube z hz) (canonical_liesOver i _)

theorem mapLift_actedCanonical (z : ℂ) (hz : z^3 = 1) (i : Fin 4) (f : T i →ₐ[ℂ] S) :
    mapLift f (actedCanonical z hz i) =
      transform (z^2) (square_cube z hz) (canonical i (f.comp (chartAction z hz i))) := by
  unfold actedCanonical
  rw [mapLift_transform, mapLift_canonical]

end CycleQ2LiteralThreefoldOrbitLift
end

/-!
## Equivariance of chart normalization for the translated lifts

Normalizing the acted coordinates multiplies the old inverse coordinate
by the ratio of the chart characters. The identity on all dehomogenized
homogeneous polynomials includes the shifted weight-two coordinate.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldOrbitLift

open MvPolynomial CycleQ2IncidenceDehomogenizedChart CycleQ2GeometricIncidenceProj
  CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralThreefoldKodairaSpencer CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldTriangleLifts
  CycleQ2LiteralThreefoldOrbitAction CycleQ2GeometricLiteralDirection CycleQ2SeedCyclicAction

variable {S : Type*} [CommRing S] [Algebra ℂ S]

private theorem ratio_base (z : ℂ) (hz : z ^ 3 = 1) (i j : Fin 4) :
    linearScale z j i * baseScale z i = baseScale z j := by
  unfold linearScale baseScale
  field_simp [char_ne_zero z hz]

private theorem ratio_inverse (z : ℂ) (hz : z ^ 3 = 1) (i j : Fin 4) :
    linearScale z j i * linearScale z i j = 1 := by
  unfold linearScale baseScale
  field_simp [char_ne_zero z hz]

private theorem transform_linear (z : ℂ) (hz : z^3 = 1) {i : Fin 4} (x : Lift i S) (k : Fin 4) :
    linearValues i (transform z hz x).x k =
      algebraMap ℂ (Jet S) (linearScale z i k) * scaleJet z (linearValues i x.x k) := by
  rw [show linearValues i (transform z hz x).x k = aeval (transform z hz x).x (linearCoordinate (S := ℂ) i k) from
    (eval_linearCoordinate i (transform z hz x).x k).symm, transform_eval, chartPolynomialAction_linear z hz, map_mul, aeval_C, map_mul,
    AlgHom.commutes, eval_linearCoordinate]
  rfl

private theorem transform_homogeneous (z : ℂ) (hz : z^3 = 1) {i : Fin 4} (x : Lift i S)
    (p : MvPolynomial (Fin 5) ℂ) {n : ℕ} (hp : p.IsWeightedHomogeneous geometricWeight n) :
    aeval (transform z hz x).x (dehomogenize i p) =
      algebraMap ℂ (Jet S) (baseScale z i) ^ n *
        scaleJet z (aeval x.x (dehomogenize i (polynomialAction z p))) := by
  rw [transform_eval, chartPolynomialAction_homogeneous z hz i hp, map_mul, aeval_C,
    map_mul, AlgHom.commutes, map_pow]

private theorem chart_normalization_ext {j : Fin 4} {x y : Lift j S}
    (h : ∀ (k : Fin 5), aeval x.x (dehomogenize (S := ℂ) j (X (R := ℂ) k)) = aeval y.x (dehomogenize (S := ℂ) j (X (R := ℂ) k))) :
    x = y := by
  apply CycleQ2LiteralThreefoldLiftTransition.lift_ext
  funext a
  cases a with
  | some k =>
    simpa only [dehomogenize_castSucc, linearCoordinate_succAbove, aeval_X] using h (j.succAbove k).castSucc
  | none =>
    have h2 := h (2 : Fin 4).castSucc
    simp only [dehomogenize_castSucc] at h2
    have hn := h (Fin.last 4)
    simp only [dehomogenize_last, map_sub, map_pow, aeval_X] at hn
    rw [h2] at hn
    linear_combination hn

private theorem evaluatedChange (i j : Fin 4) (x : Lift i S) (t : Jet S)
    (ht : t * linearValues i x.x j = 1) (p : MvPolynomial (Fin 5) ℂ) {n : ℕ}
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    aeval (change x j t ht).x (dehomogenize j p) = t ^ n * aeval x.x (dehomogenize i p) :=
  homogeneous_change i j x.x t ht _ hp

theorem transform_normalizes (z : ℂ) (hz : z^3 = 1) {i j : Fin 4} {x : Lift i S} {y : Lift j S}
    (hxy : Normalizes x y) : Normalizes (transform z hz x) (transform z hz y) := by
  obtain ⟨u, hu, rfl⟩ := hxy
  let d := algebraMap ℂ (Jet S) (linearScale z j i)
  let v := d * scaleJet z u
  have hv : v * linearValues i (transform z hz x).x j = 1 := by
    rw [transform_linear]
    have hd : d * algebraMap ℂ (Jet S) (linearScale z i j) = 1 := by
      dsimp [d]
      rw [← map_mul, ratio_inverse z hz, map_one]
    calc
      _ = (d * algebraMap ℂ (Jet S) (linearScale z i j)) * scaleJet z (u * linearValues i x.x j) := by
        dsimp [v]
        rw [map_mul]
        ring
      _ = 1 := by rw [hu, hd, map_one, mul_one]
  refine ⟨v, hv, chart_normalization_ext (fun k => ?_)⟩
  let p := X (R := ℂ) k
  let n := geometricWeight k
  have hp : p.IsWeightedHomogeneous geometricWeight n := isWeightedHomogeneous_X ℂ geometricWeight k
  have hscale : d * algebraMap ℂ (Jet S) (baseScale z i) = algebraMap ℂ (Jet S) (baseScale z j) := by
    dsimp [d]
    rw [← map_mul, ratio_base z hz]
  rw [evaluatedChange i j (transform z hz x) v hv p hp, transform_homogeneous z hz x p hp,
    transform_homogeneous z hz (change x j u hu) p hp,
    evaluatedChange i j x u hu _ (CycleQ2LiteralOrbitAction.polynomialAction_weighted z hp),
    map_mul, map_pow, ← hscale]
  dsimp only [v]
  rw [mul_pow, mul_pow]
  ring

end CycleQ2LiteralThreefoldOrbitLift
end

/-!
## The literal cyclic action on the six threefold overlap forms

On each of the original four charts the automorphism fixes the open and scales
the coordinates by the cyclic action. Its actual derived pullback on H¹ acts
on each oriented edge by the induced differential on the native overlap ring.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldOrbitHodgePullback
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialSheaf
  CycleQ2GeometricSectionDifferentials CycleQ2ExteriorSectionNaturality CycleQ2ChartExteriorBinding
  CycleQ2LiteralThreefoldOrbitAction CycleQ2FiniteCechOrbitPullback CycleQ2GeometricSheafLocalIso
  CycleQ2GeometricProjectiveHOne CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldOverlapAtlas CycleQ2FiniteInjectiveCech CycleQ2LiteralThreefoldOrbitCech
  CycleQ2ChartSectionPullback

attribute [local instance] sourceFixedAlgebra sourceFixedTower CycleQ2LiteralThreefoldHodgeCech.complexOn

variable (z : ℂ) (hz : z^3 = 1)
private abbrev e := threefoldAction z hz
private abbrev hc := threefoldAction_overComplex z hz

theorem fixedStable (i : Fin 4) : fixedOpen i ≤ (e z hz).hom ⁻¹ᵁ fixedOpen i :=
  (fixedOpen_preimage z hz i).ge

theorem overlapAction_target (i : Fin 4) (k : Fin 3) (a : CycleQ2LiteralAbelJacobiContraction.T (i.succAbove k)) :
    overlapAction z hz i k (fixedTargetMap i k a) = fixedTargetMap i k (chartAction z hz (i.succAbove k) a) :=
  overlapAction_target_of_chart z hz i k (chartInclusion_equivariant z hz) a

theorem overlapAlgebraMap_action (i : Fin 4) (k : Fin 3) (O W : Threefold.Opens)
    (hO : O ≤ fixedOpen i ⊓ fixedOpen (i.succAbove k)) (hW : W ≤ fixedOpen i ⊓ fixedOpen (i.succAbove k))
    (hWO : W ≤ (e z hz).hom ⁻¹ᵁ O) (a : FixedOverlap i k) :
    (e z hz).hom.appLE O W hWO (overlapAlgebraMap i k O hO a) =
      overlapAlgebraMap i k W hW (overlapAction z hz i k a) :=
  chartSection_pullback (e z hz).hom (overlapIso i k).symm (overlapIso i k).symm
    (overlapAction z hz i k).toRingHom
    (inf_le_inf (fixedStable z hz i) (fixedStable z hz (i.succAbove k)))
    (overlapIso_equivariant_of_chart z hz i k (chartInclusion_equivariant z hz i)) O hO W hW hWO a

def transformedEdges (ω : NativeEdges) : NativeEdges := fun i k =>
  exteriorDifferentialMap (overlapAction z hz i k) 2 (ω i k)

theorem pull_overlapSection (i : Fin 4) (k : Fin 3) (O W : Threefold.Opens)
    (hO : O ≤ fixedOpen i ⊓ fixedOpen (i.succAbove k)) (hW : W ≤ fixedOpen i ⊓ fixedOpen (i.succAbove k))
    (hWO : W ≤ (e z hz).hom ⁻¹ᵁ O) (ω : NativeForms i k) :
    pullTo (F := HodgeSheaf) (G := HodgeSheaf) (e z hz).hom.base (hodgeAdd (e z hz) (hc z hz)) hWO
      (overlapSection i k O hO ω) = overlapSection i k W hW (exteriorDifferentialMap (overlapAction z hz i k) 2 ω) :=
  formsMap_sectionLift_restrict (e z hz).hom coefficients coefficients (compatible _ (hc z hz)) 2
    O (overlapAlgebraMap i k O hO).toRingHom (overlapAlgebraMap i k O hO).commutes W hWO
    (overlapAlgebraMap i k W hW).toRingHom (overlapAlgebraMap i k W hW).commutes (overlapAction z hz i k)
    (overlapAlgebraMap_action z hz i k O W hO hW hWO) ω

abbrev fixedPull := hodgePull (e z hz) (hc z hz)
abbrev fixedCocycle := actedCocycle (e z hz) (hc z hz) (fixedStable z hz)

/-- Pullback of the original ambient Hodge class on the fixed cover. -/
theorem hodgePull_testClass :
    fixedPull z hz CycleQ2LiteralThreefoldTestClass.ambientTestClass =
      CycleQ2FiniteCechHOne.cechOneClass fixedOpen fixedOpen_cover
        (fixedCocycle z hz CycleQ2LiteralThreefoldTestEdges.nativeEdge CycleQ2LiteralThreefoldTestClass.face)
        (actedCocycle_closed _ _ _ _ _) :=
  hodgePull_class (e z hz) (hc z hz) (fixedStable z hz)
    CycleQ2LiteralThreefoldTestEdges.nativeEdge CycleQ2LiteralThreefoldTestClass.face

theorem actedCocycle_edge_lt (ω : NativeEdges) (hω) (i j : Fin 4) (hij : i < j)
    (W : Threefold.Opens) (hi : W ≤ fixedOpen i) (hj : W ≤ fixedOpen j) :
    edgeValue HodgeSheaf fixedOpen (fixedCocycle z hz ω hω) i j W hi hj =
      edge (transformedEdges z hz ω) i j hij W (le_inf hi hj) := by
  rw [actedCocycle_edgeValue, hodgeCocycle_edge_lt ω hω i j hij]
  exact pull_overlapSection z hz i (slot i j hij) _ _ _ _ _ _

theorem actedCocycle_ordered_pair (ω : NativeEdges) (hω) (i j : Fin 4) (hij : i < j) :
    fixedCocycle z hz ω hω i j = edge (transformedEdges z hz ω) i j hij _ le_rfl := by
  have h := actedCocycle_edge_lt z hz ω hω i j hij _ inf_le_left inf_le_right
  exact (res_self HodgeSheaf _ _).symm.trans h

end CycleQ2LiteralThreefoldOrbitHodgePullback
end

/-!
## The acted chart lifts on the actual pair intersections

The normalized source lift and the target lift on an acted overlap have
the original base point after applying the inverse coordinate action.
The residue of their tangent difference is the pullback of the original
edge two-form.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldOrbitLift

open MvPolynomial CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralThreefoldKodairaSpencer CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldTangentCoordinates CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldTriangleLifts
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldOrbitAction
  CycleQ2LiteralThreefoldOrbitVolume CycleQ2ExteriorSectionNaturality

theorem value_transform {S : Type} [CommRing S] [Algebra ℂ S] {i : Fin 4}
    (z : ℂ) (hz : z^3 = 1) (x y : Lift i S) (h : ∀ a, (x.x a).fst = (y.x a).fst) :
    value (transform z hz x) (transform z hz y) (transform_fst z hz x y h) = value x y h :=
  (congrArg (jetValue i) (tangentPoint_transform z hz x y h)).trans (jetValue_scaled_action z hz i _)

private theorem value_second {S : Type} [CommRing S] [Algebra ℂ S] {i : Fin 4}
    {x y w : Lift i S} (hy : y = w) (h : ∀ a, (x.x a).fst = (y.x a).fst)
    (hw : ∀ a, (x.x a).fst = (w.x a).fst) : value x y h = value x w hw := by
  subst w
  rfl

variable (z : ℂ) (hz : z ^ 3 = 1) (i : Fin 4) (k : Fin 3)
    (A : FixedOverlap i k →ₐ[ℂ] FixedOverlap i k)
    (hs : ∀ t, A (sourceMap i k t) = sourceMap i k (chartAction z hz i t))
    (ht : ∀ t, A (fixedTargetMap i k t) = fixedTargetMap i k (chartAction z hz (i.succAbove k) t))

def actedNormalized : Lift (i.succAbove k) (FixedOverlap i k) :=
  transform (z^2) (square_cube z hz) (normalizedLift i k A)

include hs in
theorem actedNormalized_normalizes :
    Normalizes (mapLift (sourceMap i k) (actedCanonical z hz i)) (actedNormalized z hz i k A) := by
  rw [mapLift_actedCanonical, ← show A.comp (sourceMap i k) = (sourceMap i k).comp (chartAction z hz i)
    from AlgHom.ext hs]
  exact transform_normalizes (z^2) (square_cube z hz) (normalizedLift_normalizes i k A)

include ht in
theorem actedNormalized_liesOver : LiesOver (actedNormalized z hz i k A) (fixedTargetMap i k) := by
  have H := transform_liesOver (z^2) (square_cube z hz) (x := normalizedLift i k A)
    (f := A.comp (fixedTargetMap i k)) (normalizedLift_fst i k A)
  have he : (A.comp (fixedTargetMap i k)).comp (chartAction (z ^ 2) (square_cube z hz) (i.succAbove k)) =
      fixedTargetMap i k := by
    apply AlgHom.ext
    intro t
    change A (fixedTargetMap i k _) = _
    rw [ht]
    exact congrArg (fixedTargetMap i k) (AlgHom.congr_fun (chart_inverse z hz (i.succAbove k)) t)
  rw [he] at H
  exact H

include ht in
theorem actedNormalized_value
    (he : ∀ a, ((actedNormalized z hz i k A).x a).fst =
      ((mapLift (fixedTargetMap i k) (actedCanonical z hz (i.succAbove k))).x a).fst) :
    value (actedNormalized z hz i k A) (mapLift (fixedTargetMap i k) (actedCanonical z hz (i.succAbove k))) he =
      exteriorDifferentialMap A 2 (nativeEdge i k) := by
  let h := normalizedLift_fst i k A
  have htarget : mapLift (fixedTargetMap i k) (actedCanonical z hz (i.succAbove k)) =
      transform (z^2) (square_cube z hz) (canonical (i.succAbove k) (A.comp (fixedTargetMap i k))) := by
    rw [mapLift_actedCanonical]
    exact congrArg (fun f => transform (z^2) (square_cube z hz) (canonical (i.succAbove k) f))
      (AlgHom.ext (fun t => (ht t).symm))
  exact (value_second htarget he (transform_fst (z^2) (square_cube z hz) _ _ h)).trans
    ((value_transform (z^2) (square_cube z hz) (normalizedLift i k A)
      (canonical (i.succAbove k) (A.comp (fixedTargetMap i k))) h).trans
        (nativeEdge_restrict i k A).symm)

end CycleQ2LiteralThreefoldOrbitLift
end

/-!
## The fixed threefold Hodge class under the cyclic action

The original affine splittings and the inverse-transformed splittings give two
representatives. Their differences on the four opens are explicit two-forms.
The resulting equality in derived cohomology applies to every complex cube
root of unity.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldOrbitInvariance

open CategoryTheory CycleQ2LiteralThreefoldOrbitLift CycleQ2LiteralThreefoldOrbitGauge
  CycleQ2LiteralThreefoldOrbitHodgePullback CycleQ2LiteralThreefoldTestEdges
  CycleQ2LiteralThreefoldTestClass CycleQ2LiteralThreefoldHodgeCech
  CycleQ2LiteralAmbientCharts CycleQ2FiniteInjectiveCech CycleQ2GeometricSheafLocalIso

variable (z : ℂ) (hz : z ^ 3 = 1)

/-- The chart corrections are taken at the actual inverse-transformed splittings. -/
def chartCorrection : VertexForms :=
  vertexOfLift (actedCanonical z hz) (actedCanonical_liesOver z hz)

/-- On each overlap the pulled-back test two-form differs from the original
one by the restricted chart corrections. -/
theorem edge_comparison (i : Fin 4) (k : Fin 3) :
    NativeComparison (chartCorrection z hz) (transformedEdges z hz nativeEdge) i k :=
  nativeComparison_of_lifts (actedCanonical z hz) (actedCanonical_liesOver z hz)
    (transformedEdges z hz nativeEdge) i k (actedNormalized z hz i k (overlapAction z hz i k))
    (actedNormalized_normalizes z hz i k _ (overlapAction_source z hz i k))
    (actedNormalized_liesOver z hz i k _ (overlapAction_target z hz i k))
    (actedNormalized_value z hz i k _ (overlapAction_target z hz i k) _)

/-- The induced pullback on the actual algebraic H¹ of the exterior-square
cotangent sheaf fixes the class of the test deformation. -/
theorem ambientTestClass_fixed : fixedPull z hz ambientTestClass = ambientTestClass := by
  rw [hodgePull_testClass]
  exact class_eq_ambientTestClass _ _ (edge_comparison z hz) _ _
    (actedCocycle_ordered_pair z hz nativeEdge face)

/-- Changing the local lift on each chart gives another representative of
the same fixed class. -/
theorem hodgeClass_fixed_of_vertex_corrections (ω : NativeEdges) (hω)
    (v : VertexForms) (hv : ∀ i k, NativeComparison v ω i k) :
    fixedPull z hz (hodgeClass ω hω) = hodgeClass ω hω := by
  have he : hodgeClass ω hω = ambientTestClass := by
    apply class_eq_ambientTestClass v ω hv (hodgeCocycle ω hω).val
      (fun i j k W hi hj hk => ((hodgeCocycle ω hω).condition i j k W hi hj hk).symm)
    intro i j hij
    exact (res_self HodgeSheaf _ _).symm.trans
      (CycleQ2LiteralThreefoldOrbitCech.hodgeCocycle_edge_lt ω hω i j hij _ inf_le_left inf_le_right)
  rw [he, ambientTestClass_fixed]

end CycleQ2LiteralThreefoldOrbitInvariance
end

/-!
## The cyclic sum of the moving correspondence on the ambient test

The three translated second projections have the same pullback of the test.
An additive evaluation on their sum therefore gives three times its value on
the original family.
-/

noncomputable section

namespace CycleQ2LiteralThreefoldOrbitCylinderTest

open CategoryTheory AlgebraicGeometry CycleQ2LiteralThreefoldOrbitAction CycleQ2LiteralThreefoldOrbitCylinderPull
  CycleQ2LiteralThreefoldOrbitInvariance CycleQ2LiteralThreefoldTestClass
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralAbelJacobiQPullback
  CycleQ2LiteralAbelJacobiQTest
  CycleQ2IncidenceEtaleParameter CycleQ2LiteralOrbitAction CycleQ2LiteralAbelJacobiTimeFamily
  CycleQ2LiteralThreefoldHodgeCech CycleQ2GeometricSheafCohomologyScalar
open CycleQ2LiteralAbelJacobiQPullbackDerived (qHodge)

local instance (S : Scheme.{0}) : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf (show TopCat from S)) :=
  HasExt.standard _

variable (z : ℂ) (hz : z^3 = 1)

/-- Every translated moving-family correspondence pulls the fixed ambient
test back to the same derived two-form class on the original time family. -/
theorem translatedCylinderPull_ambientTestClass (V : parameterScheme.Opens) (t : Fin 3 → ℂ) :
    translatedCylinderPull (threefoldAction z hz) (threefoldAction_overComplex z hz) V t
      ambientTestClass = pulledTestClass V t := by
  have h := translatedCylinderPull_class (threefoldAction z hz) (threefoldAction_overComplex z hz)
    V t nativeEdge face
  exact h.trans ((congrArg (qHodge V t) (ambientTestClass_fixed z hz)).trans
    (qHodge_ambientTestClass V t))

include hz in
private theorem square_root : (z^2)^3 = 1 := by
  simpa only [pow_two] using cubeRoot_mul hz hz

theorem translatedTwice :
    (threefoldAction z hz).hom ≫ (threefoldAction z hz).hom =
      (threefoldAction (z^2) (square_root z hz)).hom := by
  simpa only [pow_two] using threefoldAction_hom_comp z z hz hz

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ)

/-- Sum of the actual pullbacks for the original and its two translates. -/
def orbitCylinderPull :=
  qHodge V t +
  translatedCylinderPull (threefoldAction z hz) (threefoldAction_overComplex z hz) V t +
  translatedCylinderPull (threefoldAction (z^2) (square_root z hz))
    (threefoldAction_overComplex _ _) V t

theorem orbitCylinderPull_test :
    orbitCylinderPull z hz V t ambientTestClass = 3 • pulledTestClass V t := by
  simp only [orbitCylinderPull, AddMonoidHom.add_apply, qHodge_ambientTestClass,
    translatedCylinderPull_ambientTestClass, three_nsmul, add_assoc]

/-- The normalized three-term average on the complex cohomology of the moving family. -/
def averagedCylinderPull : Hodge21 →+ (familyHodgeSheaf V t).H' 1 ⊤ :=
  (cohomologyScalar (family V t).sheaf (familyCoefficient V t) (familyTwoForms V t) 1 ⊤
    (3 : ℂ)⁻¹).comp (orbitCylinderPull z hz V t)

theorem averagedCylinderPull_test :
    averagedCylinderPull z hz V t ambientTestClass = pulledTestClass V t := by
  letI : Module ℂ ((familyHodgeSheaf V t).H' 1 ⊤) :=
    cohomologyModule (family V t).sheaf (familyCoefficient V t) (familyTwoForms V t) 1 ⊤
  change (3 : ℂ)⁻¹ • orbitCylinderPull z hz V t ambientTestClass = _
  rw [orbitCylinderPull_test, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- A nonzero complex evaluation on the original family detects its cyclic sum. -/
theorem orbitCylinderPull_test_detected
    (ev : (familyHodgeSheaf V t).H' 1 ⊤ →+ ℂ) (hne : ev (pulledTestClass V t) ≠ 0) :
    ev (orbitCylinderPull z hz V t ambientTestClass) ≠ 0 := by
  rw [orbitCylinderPull_test, map_nsmul, nsmul_eq_mul]
  exact mul_ne_zero (by norm_num) hne

/-- The full cubic-root average for the same primitive root used in the
three translates of the original curve. -/
theorem primitiveAverage_test :
    averagedCylinderPull CycleQ2LinkageComponentAlgebra.complexRoot
      CycleQ2LinkageComponentAlgebra.complexRoot_cube V t ambientTestClass = pulledTestClass V t :=
  averagedCylinderPull_test _ _ V t

end CycleQ2LiteralThreefoldOrbitCylinderTest
end
