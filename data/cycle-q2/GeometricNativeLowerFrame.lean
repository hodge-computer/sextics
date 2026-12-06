import Proposal.GeometricTriplePoleCech
import Proposal.GeometricNativeUpperFrame

/-! # The 33 triple-pole columns on the generic weighted sextic -/
set_option maxRecDepth 8000

noncomputable section
namespace CycleQ2NativeTriplePoleVertex
open MvPolynomial KaehlerDifferential HodgeComputer.CechDeRham
open CycleQ2TriplePoleVertex (vertexCoefficient)
open CycleQ2MonicWeightedAffineEquation (chart)
open CycleQ2GenericWeightedSpatialDenominator (universalAffine)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2WeightedPoleThree (PolynomialRing)
open CycleQ2NativeDoublePoleVertex (coords sextic generic poly native_eval inverseNormal)
open CycleQ2NormalWeightedCotangent (A)
open CycleQ2NativeNormalResidue (Patch)
open CycleQ2NativeFrameResidue (patchPolynomial spatialNormal coefficient freeVolume)
open CycleQ2WeightedPoleJets (normalNumerator normalNumerator_succ normalNumerator_zero)
open CycleQ2WeightedHorizontal (chartForm)
open CycleQ2DoublePoleWeights (sexticWeight)

private theorem vertex_normal_numerator {R : Type} [CommRing R] (b b₁ b₂ f₁ f₂ f₃ a : R)
    (ha : a * f₁ = 1) :
    a ^ 3 * b₂ - 3 * a ^ 4 * b₁ * f₂ + b * (3 * a ^ 5 * f₂ ^ 2 - a ^ 4 * f₃) =
      (f₁ ^ 2 * b₂ - f₁ * b * f₃ - 3 * f₁ * b₁ * f₂ + 3 * b * f₂ ^ 2) * a ^ 5 := by
  linear_combination (-a ^ 3 * b₂ * (1 + a * f₁) + 3 * a ^ 4 * b₁ * f₂ + b * a ^ 4 * f₃) * ha

/-- The original recurrence for the native pole symbols, evaluated at the
second step before mapping into a chart or the function field. -/
theorem normalNumerator_two (p : PolynomialRing) :
    let F₁ := pderiv 0 universalAffine
    let F₂ := pderiv 0 F₁
    normalNumerator 2 p = F₁ ^ 2 * pderiv 0 (pderiv 0 p) - F₁ * p * pderiv 0 F₂ -
      3 * F₁ * pderiv 0 p * F₂ + 3 * p * F₂ ^ 2 := by
  intro F₁ F₂
  rw [normalNumerator_succ 1,normalNumerator_succ 0,normalNumerator_zero]
  simp only [HoldoutConstruction.integerPartial_apply, Nat.mul_zero, Nat.zero_add, Nat.cast_one,
    Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, one_mul]
  show F₁ * pderiv 0 (F₁ * pderiv 0 p - p * F₂) - 3 * (F₁ * pderiv 0 p - p * F₂) * F₂ = _
  simp only [map_sub, Derivation.leibniz, smul_eq_mul]
  ring

variable (g : A)
local notation "S" => Patch (g * spatialNormal)

/-- On the first spatial normal chart, the prescribed homogeneous triple-pole
vertex has precisely the coefficient of the native order-two frame symbol. -/
theorem native_scalar (p : poly) (u : Fin 5 → S)
    (hu : u 1 * patchPolynomial g (pderiv 0 universalAffine) = 1) :
    let φ := aeval (coords g)
    vertexCoefficient (φ (generic p)) (fun a => φ (pderiv a (generic p))) u
      (fun a b => φ (pderiv a (pderiv b (generic p))))
      (fun a b => φ (pderiv a (pderiv b (generic sextic))))
      (fun a b c => φ (pderiv a (pderiv b (pderiv c (generic sextic))))) 1 =
        coefficient g 2 (chart p) := by
  intro φ
  have hi : inverseNormal g * patchPolynomial g (pderiv 0 universalAffine) = 1 := by
    exact IsUnit.val_inv_mul _
  have hu' : u 1 = inverseNormal g := left_inv_eq_right_inv hu ((mul_comm _ _).trans hi)
  have commute (q : poly) : pderiv 1 (generic q) = generic (pderiv 1 q) := pderiv_map
  have chartDiff (q : poly) : chart (pderiv 1 q) = pderiv 0 (chart q) :=
    (CycleQ2WeightedAffineChartJets.pderiv_chart 0 q).symm
  simp only [vertexCoefficient,φ,commute,native_eval,chartDiff,hu']
  change _ = patchPolynomial g (normalNumerator 2 (chart p)) * (inverseNormal g) ^ 5
  rw [normalNumerator_two]
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  exact vertex_normal_numerator _ _ _ _ _ _ _ hi

/-- The representative on the spatial chart of the original 33 lower columns. -/
theorem native_form (p : poly) (u : Fin 5 → S)
    (hu : u 1 * patchPolynomial g (pderiv 0 universalAffine) = 1) :
    let φ := aeval (coords g)
    vertexCoefficient (φ (generic p)) (fun a => φ (pderiv a (generic p))) u
      (fun a b => φ (pderiv a (pderiv b (generic p))))
      (fun a b => φ (pderiv a (pderiv b (generic sextic))))
      (fun a b c => φ (pderiv a (pderiv b (pderiv c (generic sextic))))) 1 •
        chartForm K sexticWeight (coords g) 0 [2,3,4] =
      coefficient g 2 (chart p) • freeVolume g := by
  dsimp only
  rw [native_scalar g p u hu, CycleQ2FirstSpatialVertex.free_volume (coords g) rfl]
  rfl

end CycleQ2NativeTriplePoleVertex

namespace CycleQ2NativeLowerFrame

open AlgebraicGeometry CategoryTheory MvPolynomial HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (equation equation_homogeneous coordinateOpen)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GenericDoublePoleResidue (ambient structureMap coordinates normalInverses)
open CycleQ2GenericDoublePoleAtlas (gradientCover chartIndex normalIndex gradientPatch gradientPatch_le_chart)
open CycleQ2TriplePoleAtlas (Atlas)
open CycleQ2TriplePoleVertex (poleThreeVertex)
open CycleQ2NativeDoublePoleVertex (generic sextic poly coords)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_over genericHodgeIso_inv_over)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField ambient_separated)
open CycleQ2NativeGenericDoublePoleResidue (hasCover)
open CycleQ2NormalWeightedCotangent (A)
open CycleQ2NativeNormalResidue (Patch liftedBasis)
open CycleQ2NativeFrameResidue (spatialNormal coefficient freeVolume frameForm patchPolynomial)
open CycleQ2NativeResidueOffGraph (patchInclusion)
open CycleQ2NativeDoublePoleChartEvaluation (spatialPoint spatialPoint_coordinates spatialPoint_normal_unit spatialPoint_normal patch_over)
open CycleQ2AffineResidueEvaluation (sectionAlg affineClass)
open CycleQ2DoublePoleChartEvaluation (pointPoly normal factors_gradient)
open CycleQ2WeightedChartTransition (affinePoint affinePoint_overBase affinePoint_secPullback)
open CycleQ2WeightedPoleJets (labelExponent labelPolynomial labelOrder)

local instance : genericAmbient.IsSeparated := ambient_separated

/-- The sixteen coordinate-and-gradient opens of the original generic family. -/
def atlas : Atlas structureMap gradientCover (equation coeff) where
  chart := chartIndex
  normal := normalIndex
  chartOpen := coordinateOpen coeff
  le_chart := gradientPatch_le_chart
  distinct := fun _ => (Fin.succAbove_ne _ _).symm
  x := coordinates
  u := normalInverses
  one := CycleQ2WeightedChartTransition.evaluate_frame coeff
  equation_zero := CycleQ2GenericDoublePoleResidue.equation_zero
  inverse := CycleQ2GenericDoublePoleResidue.normalInverses_mul
  transition := CycleQ2GenericDoublePoleResidue.frameUnit
  changeFrame := CycleQ2GenericDoublePoleResidue.coordinateChange

def lowerPolynomial (i : Fin 33) : poly :=
  weightedHomogeneousComponent geometricWeight 12 (monomial (labelExponent (.inr i)) 1)

theorem lowerPolynomial_homogeneous (i : Fin 33) :
    (generic (lowerPolynomial i)).IsWeightedHomogeneous geometricWeight 12 := by
  have hp : (lowerPolynomial i).IsWeightedHomogeneous geometricWeight 12 :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  intro e he
  apply hp
  intro hz
  apply he
  simp only [generic, coeff_map, hz, map_zero]

/-- Global residue with the numerator of the i-th prescribed lower coordinate. -/
def lowerClass (i : Fin 33) : H_dR ambientToField hasCover 3 :=
  H_dR_pullback genericHodgeIso_inv_over hasCover ⟨gradientCover⟩ 3
    (atlas.residueClass (equation_homogeneous coeff) _ (lowerPolynomial_homogeneous i))

private theorem pullback_iso {k : Type} [Field k] {X Y Z : Scheme}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {sZ : Z ⟶ Spec (CommRingCat.of k)} (e : Y ≅ Z)
    (he : e.hom ≫ sZ = sY) (he' : e.inv ≫ sY = sZ)
    {f : X ⟶ Y} {j : X ⟶ Z} (hf : f ≫ sY = sX) (hj : j ≫ sZ = sX)
    (hfj : f ≫ e.hom = j) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hZ : Nonempty (FinAffineCover Z))
    (v : H_dR sY hY 3) :
    H_dR_pullback hj hX hZ 3 (H_dR_pullback he' hZ hY 3 v) = H_dR_pullback hf hX hY 3 v := by
  subst j
  rw [H_dR_pullback_comp hf he hX hY hZ 3, LinearMap.comp_apply]
  congr 1
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
  simp only [Iso.hom_inv_id, H_dR_pullback_id, LinearMap.id_apply]

variable (g : A)
local notation "S" => Patch (g * spatialNormal)
local notation "j" => patchInclusion (g * spatialNormal)
local notation "z" => spatialPoint g
local notation "σ" => affinePoint_overBase coeff 0 z
local notation "hi" => factors_gradient 0 z (spatialPoint_normal_unit g)
local notation "uNorm" => Ring.inverse (normal 0 z)

private theorem spatial_vertex (p : poly) :
    atlas.pulledVertex (generic p) σ (0 : Fin 16) hi =
      deRhamMap (sectionAlg K S) 3
        (coefficient g 2 (CycleQ2MonicWeightedAffineEquation.chart p) • freeVolume g) := by
  let a := chartIndex 0
  let X := coordinates a (gradientPatch 0) (gradientPatch_le_chart 0)
  let u := normalInverses a (gradientPatch 0) (gradientPatch_le_chart 0)
  let pull := secPullback σ hi
  let u' : Fin 5 → S := fun _ => uNorm
  have hx : pull ∘ X = sectionAlg K S ∘ coords g := by
    rw [← spatialPoint_coordinates]
    funext n
    exact affinePoint_secPullback coeff a z _ _ hi _
  have hu : pull (u (normalIndex 0)) = sectionAlg K S uNorm :=
    CycleQ2DoublePoleChartEvaluation.pullback_normal_inverse 0 z (spatialPoint_normal_unit g)
  have hR : uNorm * patchPolynomial g (pderiv 0 CycleQ2GenericWeightedSpatialDenominator.universalAffine) = 1 := by
    have h := Ring.inverse_mul_cancel (normal 0 z) (spatialPoint_normal_unit g)
    rw [spatialPoint_normal] at h ⊢
    exact h
  have form : poleThreeVertex geometricWeight (aeval (coords g)) (equation coeff) (generic p) u' (normalIndex 0) =
      coefficient g 2 (CycleQ2MonicWeightedAffineEquation.chart p) • freeVolume g := by
    rw [CycleQ2NativeChartPolynomialValue.generic_equation]
    have hn : normalIndex (0 : Fin 16) = 1 := rfl
    rw [hn]
    unfold poleThreeVertex
    simp only [aeval_X]
    exact CycleQ2NativeTriplePoleVertex.native_form g p u' hR
  rw [← form]
  change deRhamMap pull 3 (poleThreeVertex geometricWeight (aeval X) _ _ u _) = _
  exact CycleQ2TriplePoleVertex.vertex_map_eq pull (sectionAlg K S) geometricWeight X (coords g) _ _ u u' _ hx hu

private theorem spatial_closed (p : poly) :
    deRhamDiff K S 3 (coefficient g 2 (CycleQ2MonicWeightedAffineEquation.chart p) • freeVolume g) = 0 := by
  let B := liftedBasis S
  let : Subsingleton (deRhamModule K S 4) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt B B.span_eq 4 (by simp)
  exact Subsingleton.elim _ _

theorem pullback_lowerClass (i : Fin 33) (U : FinAffineCover (Spec (CommRingCat.of S))) :
    H_dR_pullback (patch_over g) ⟨U⟩ hasCover 3 (lowerClass i) =
      affineClass K S U ⟨U⟩ 3 ((deRhamComplex K S).mkH 3
        (coefficient g (labelOrder (.inr i)) (labelPolynomial (.inr i)) • freeVolume g)
        (spatial_closed g (lowerPolynomial i))) := by
  let p := lowerPolynomial i
  have hcomp := pullback_iso genericHodgeIso genericHodgeIso_over genericHodgeIso_inv_over σ (patch_over g)
    (CycleQ2GenericProjectiveChart.affinePoint_toLocalPatch _) ⟨U⟩ ⟨gradientCover⟩ hasCover
    (atlas.residueClass (equation_homogeneous coeff) _ (lowerPolynomial_homogeneous i))
  exact hcomp.trans (atlas.pullback_affineClass (equation_homogeneous coeff) _
    (lowerPolynomial_homogeneous i) σ (0 : Fin 16) hi U _ (spatial_closed g p) (spatial_vertex g p))

/-- The affine comparison in the certificate proof sends the restriction
of this global column to the prescribed frame vector, modulo exact forms. -/
theorem compare_lowerClass (i : Fin 33) (hU : Nonempty (FinAffineCover (j).opensRange.toScheme)) :
    CycleQ2AffinePatchComparison.compareOpen ambientToField j (patch_over g) hU (liftedBasis S)
        (H_dR_pullback (f := (j).opensRange.ι) (sY := ambientToField) rfl hU hasCover 3 (lowerClass i)) =
      (LinearMap.range (deRhamDiff K S 2)).mkQ (frameForm g (Pi.single (.inr i) 1)) := by
  rw [CycleQ2NativeUpperFrame.frameForm_single]
  let U := FinAffineCover.ofAffine (Spec (CommRingCat.of S))
  exact CycleQ2NativeUpperFrame.compare_affine_residue (k := K) (R := S) (T := genericAmbient) ambientToField j
    (patch_over g) hasCover hU (liftedBasis S) (lowerClass i)
    (coefficient g (labelOrder (.inr i)) (labelPolynomial (.inr i)) • freeVolume g)
    (spatial_closed g (lowerPolynomial i)) (pullback_lowerClass g i U)

end CycleQ2NativeLowerFrame
end
#print axioms CycleQ2NativeLowerFrame.compare_lowerClass
