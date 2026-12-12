import Proposal.NativeAllChartPolynomialAction

/-! # Covariance of the actual residue on every original coordinate chart
Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeAllChartVolumeAction
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeEulerChartDerivations (Poly Hyp mk)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeNormalCoordinateChange (normalDehom)
open CycleQ2HodgeCanonicalChartVolumes (sectionMap sectionMap_normalized)
open CycleQ2HodgeHypersurfaceVolume (volume)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2NativeRelativeCarrier (canonicalRingEquiv exteriorPullback_eq)
open CycleQ2NativeHypersurfaceVolumeCharacter (volume_covariance)
open CycleQ2GenericOrbitAction (modelIso model_over normalized_coordinate_pullback)
open CycleQ2WeightedChartTransition (evaluateAlg evaluate_eq_normalized)
open CycleQ2NativeAllChartPolynomialAction
  (homogeneousIndex character normalDehom_coordinate character_formula
    normal_polynomial_fixed character_product)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K) (a : Fin 4)

local instance actualSectionsAlgebra (W : (threefold φ).Opens) :
    Algebra K Γ(threefold φ,W) := (sectionCoefficients (toBase φ) W).toAlgebra

/-- The published chart map, transported by the original coefficient-ring
equivalence to the public ordinary relative-form carrier. -/
def sectionMapSec (W : (threefold φ).Opens) (hW : W ≤ coordinateOpen φ a) :
    Hyp (polynomial φ a) →ₐ[K] Sec (toBase φ) W :=
  (canonicalRingEquiv (toBase φ) W).symm.toAlgHom.comp (sectionMap φ a W hW)

theorem sectionMapSec_coordinate (W : (threefold φ).Opens)
    (hW : W ≤ coordinateOpen φ a) (j : Fin 4) :
    sectionMapSec φ a W hW (mk (polynomial φ a) (X j)) =
      evaluateAlg φ a W hW (X (homogeneousIndex a j)) := by
  change sectionMap φ a W hW (mk (polynomial φ a) (X j)) =
    CycleQ2WeightedChartTransition.evaluate φ a W hW (X (homogeneousIndex a j))
  have he := sectionMap_normalized φ a W hW (geometricWeight (homogeneousIndex a j))
    (X (homogeneousIndex a j))
    (isWeightedHomogeneous_X K geometricWeight (homogeneousIndex a j))
  rw [normalDehom_coordinate (K := K) a j] at he
  exact he.trans (evaluate_eq_normalized φ a W hW (X (homogeneousIndex a j))
    (isWeightedHomogeneous_X K geometricWeight (homogeneousIndex a j))).symm

variable (z : K) (hz : z ^ 3 = 1)

/-- Coordinate covariance of the original scheme pullback on every invariant
subopen of the chosen original chart. The covariance is not an input assumption. -/
theorem sectionMapSec_pullback (W : (threefold φ).Opens)
    (hW : W ≤ coordinateOpen φ a) (hτW : W ≤ (modelIso φ z hz).hom ⁻¹ᵁ W)
    (j : Fin 4) :
    secPullback (model_over φ z hz) hτW
        (sectionMapSec φ a W hW (mk (polynomial φ a) (X j))) =
      algebraMap K (Sec (toBase φ) W) (character z a j) *
        sectionMapSec φ a W hW (mk (polynomial φ a) (X j)) := by
  simp only [sectionMapSec_coordinate]
  have he := normalized_coordinate_pullback φ z hz a (homogeneousIndex a j)
    W W hW hW hτW
  rw [character_formula z hz a j] at he
  exact he

variable (hg : Ideal.span (Set.range (gradientEntry (polynomial φ a))) = ⊤)

/-- The exact original normal-first residue, in the shared ordinary carrier. -/
def sharedVolume (W : (threefold φ).Opens) (hW : W ≤ coordinateOpen φ a) :
    deRhamSec (toBase φ) W 3 :=
  deRhamMap (sectionMapSec φ a W hW) 3 (volume (polynomial φ a) hg)

/-- The shared representative is exactly the published normal-first chart
residue after the existing carrier equivalence. -/
theorem sharedVolume_native (W : (threefold φ).Opens)
    (hW : W ≤ coordinateOpen φ a) :
    CycleQ2NativeRelativeCarrier.lift (toBase φ) 3 W (sharedVolume φ a hg W hW) =
      exteriorPullback (sectionMap φ a W hW) 3 (volume (polynomial φ a) hg) := by
  have he : (canonicalRingEquiv (toBase φ) W).toAlgHom.comp (sectionMapSec φ a W hW) =
      sectionMap φ a W hW := by
    ext a
    exact (canonicalRingEquiv (toBase φ) W).apply_symm_apply _
  change deRhamMap (canonicalRingEquiv (toBase φ) W).toAlgHom 3
      (deRhamMap (sectionMapSec φ a W hW) 3 (volume (polynomial φ a) hg)) = _
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, he]
  exact (exteriorPullback_eq (sectionMap φ a W hW) 3 _).symm

/-- The actual model automorphism multiplies the actual chosen-chart residue
volume by z². The polynomial and coordinate characters are proved above. -/
theorem sharedVolume_pullback (W : (threefold φ).Opens)
    (hW : W ≤ coordinateOpen φ a) (hτW : W ≤ (modelIso φ z hz).hom ⁻¹ᵁ W) :
    deRhamMap (secPullback (model_over φ z hz) hτW) 3
        (sharedVolume φ a hg W hW) = z ^ 2 • sharedVolume φ a hg W hW := by
  have he := volume_covariance (polynomial φ a) hg (sectionMapSec φ a W hW)
    (secPullback (model_over φ z hz) hτW) (character z a)
    (normal_polynomial_fixed z hz φ a) (sectionMapSec_pullback φ a z hz W hW hτW)
  rw [character_product z hz a] at he
  simp only [exteriorPullback_eq] at he
  change deRhamMap (secPullback (model_over φ z hz) hτW) 3
      (sharedVolume φ a hg W hW) =
    algebraMap K (Sec (toBase φ) W) (z ^ 2) • sharedVolume φ a hg W hW at he
  exact he.trans (IsScalarTower.algebraMap_smul (Sec (toBase φ) W) (z ^ 2) _)

end CycleQ2NativeAllChartVolumeAction
end
#print axioms CycleQ2NativeAllChartVolumeAction.sharedVolume_native
#print axioms CycleQ2NativeAllChartVolumeAction.sharedVolume_pullback
