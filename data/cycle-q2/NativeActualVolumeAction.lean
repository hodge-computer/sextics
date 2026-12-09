import Proposal.NativeHypersurfaceVolumeCharacter
import Proposal.NativeRelativeCarrier
import Proposal.GenericNormalChartSectionMap
import Proposal.GenericMonicGradientCertificate
import Proposal.GeometricProjectiveCoordinatePullback

/-!
# The actual chart-zero residue volume under the original cyclic action

SOURCE-ONLY: native elaboration and independent kernel replay are pending.

The normal-first chart variables are the actual fractions
`(w/x₀²,x₁/x₀,x₂/x₀,x₃/x₀)`. Their characters under the original modelIso
are `(z²,1,z²,z)`. The defining polynomial is invariant: the chart action
is the original homogeneous action followed by weighted rescaling by z,
and its weighted degree is six. The original regular residue therefore
has character z², on the actual ordinary relative-form carrier.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeActualVolumeAction

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen equation equation_homogeneous)
open CycleQ2HodgeEulerChartDerivations (Poly Hyp mk)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeNormalCoordinateChange
  (normalDehom normalDehom_equation normalDehom_last normalDehom_linear)
open CycleQ2HodgeCanonicalChartVolumes (sectionMap sectionMap_normalized)
open CycleQ2HodgeHypersurfaceVolume (volume)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2NativeRelativeCarrier (canonicalRingEquiv exteriorPullback_eq)
open CycleQ2NativeHypersurfaceVolumeCharacter (diagonal diagonal_C diagonal_X volume_covariance)
open CycleQ2GenericOrbitAction
  (modelIso model_over coordinateScale action_X equation_fixed normalized_coordinate_pullback)
open CycleQ2SeedCyclicAction (polynomialAction)
open CycleQ2WeightedChartTransition (evaluateAlg evaluate_eq_normalized)

/-- Which original homogeneous variable gives each normal-first chart variable. -/
def homogeneousIndex : Fin 4 → Fin 5 :=
  Fin.cases (Fin.last 4) (fun j => ((0 : Fin 4).succAbove j).castSucc)

/-- Characters of the four actual normal-first chart-zero coordinates. -/
def character {K : Type} [CommRing K] (z : K) : Fin 4 → K := ![z ^ 2,1,z ^ 2,z]

section Polynomial

variable {K : Type} [CommRing K] (z : K) (hz : z ^ 3 = 1)

theorem normalDehom_coordinate (j : Fin 4) :
    normalDehom (K := K) 0 (X (homogeneousIndex j)) = X j := by
  induction j using Fin.cases with
  | zero => exact normalDehom_last 0
  | succ j =>
    change normalDehom (K := K) 0 (X (((0 : Fin 4).succAbove j).castSucc)) = X j.succ
    rw [normalDehom_linear, Fin.insertNth_apply_succAbove]

private theorem normalDehom_zero_X (j : Fin 5) :
    normalDehom (K := K) 0 (X j) = ![1,X 1,X 2,X 3,X 0] j := by
  fin_cases j
  · change normalDehom (K := K) 0 (X (0 : Fin 4).castSucc) = 1
    rw [normalDehom_linear, Fin.insertNth_apply_same]
  · exact normalDehom_coordinate (K := K) 1
  · exact normalDehom_coordinate (K := K) 2
  · exact normalDehom_coordinate (K := K) 3
  · exact normalDehom_coordinate (K := K) 0

include hz in
/-- The actual chart diagonal is the original global action followed by
weighted rescaling by z. This identity is proved before quotienting. -/
theorem chart_substitution :
    (diagonal (character z)).comp (normalDehom (K := K) 0) =
      aeval (fun j : Fin 5 =>
        (C z : Poly K) ^ geometricWeight j *
          normalDehom 0 (polynomialAction z (X j))) := by
  have h3 : (C z : Poly K) ^ 3 = 1 := by rw [← map_pow, hz, map_one]
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply, aeval_X, action_X, map_mul]
  rw [show normalDehom (K := K) 0 (C (coordinateScale z j)) = C (coordinateScale z j)
    from (normalDehom (K := K) 0).commutes (coordinateScale z j)]
  simp only [normalDehom_zero_X]
  fin_cases j <;>
    norm_num [character, coordinateScale, geometricWeight, diagonal_X, map_pow] <;>
    ring_nf <;> simp [h3]

include hz in
/-- Invariance of the actual normal-first sextic, with no extra character premise. -/
theorem normal_polynomial_fixed (φ : CoeffRing →+* K) :
    diagonal (character z) (polynomial φ 0) = polynomial φ 0 := by
  let G : MvPolynomial (Fin 5) K →ₐ[K] Poly K :=
    (normalDehom (K := K) 0).comp (polynomialAction z)
  let y : Fin 5 → Poly K := fun j => G (X j)
  have hy : aeval y = G := by
    apply MvPolynomial.algHom_ext
    intro j
    exact aeval_X y j
  have hscale := CycleQ2IncidenceDehomogenizedChart.weighted_homogeneous_eval_scale
    (algebraMap K (Poly K)) y (C z) (equation φ) 6 (equation_homogeneous φ)
  change aeval (fun j => (C z : Poly K) ^ geometricWeight j * y j) (equation φ) =
    (C z : Poly K) ^ 6 * aeval y (equation φ) at hscale
  have h6 : (C z : Poly K) ^ 6 = 1 := by
    rw [← map_pow, show z ^ 6 = 1 from by
      rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hz, one_pow], map_one]
  calc
    diagonal (character z) (polynomial φ 0) =
        ((diagonal (character z)).comp (normalDehom 0)) (equation φ) := rfl
    _ = aeval (fun j => (C z : Poly K) ^ geometricWeight j * y j) (equation φ) := by
      rw [chart_substitution z hz]
      rfl
    _ = (C z : Poly K) ^ 6 * aeval y (equation φ) := hscale
    _ = polynomial φ 0 := by
      rw [h6, one_mul, hy]
      change normalDehom 0 (polynomialAction z (equation φ)) = polynomial φ 0
      rw [equation_fixed φ z hz, normalDehom_equation]

include hz in
theorem character_formula (j : Fin 4) :
    coordinateScale z (homogeneousIndex j) *
        (coordinateScale z (0 : Fin 4).castSucc ^ 2) ^
          geometricWeight (homogeneousIndex j) = character z j := by
  have h4 : z ^ 4 = z := by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hz, one_mul]
  have h5 : z ^ 5 = z ^ 2 := by rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, hz, one_mul]
  have h6 : z ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hz, one_pow]
  have h8 : z ^ 8 = z ^ 2 := by rw [show (8 : ℕ) = 6 + 2 from rfl, pow_add, h6, one_mul]
  fin_cases j
  · change 1 * ((z ^ 2) ^ 2) ^ 2 = z ^ 2
    calc
      _ = z ^ 8 := by ring
      _ = z ^ 2 := h8
  · change z ^ 2 * ((z ^ 2) ^ 2) ^ 1 = 1
    calc
      _ = z ^ 6 := by ring
      _ = 1 := h6
  · change z * ((z ^ 2) ^ 2) ^ 1 = z ^ 2
    calc
      _ = z ^ 5 := by ring
      _ = z ^ 2 := h5
  · change 1 * ((z ^ 2) ^ 2) ^ 1 = z
    calc
      _ = z ^ 4 := by ring
      _ = z := h4

include hz in
theorem character_product : ∏ j : Fin 4, character z j = z ^ 2 := by
  simp only [Fin.prod_univ_four, character, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, mul_one]
  calc
    z ^ 2 * z ^ 2 * z = z ^ 5 := by ring
    _ = z ^ 2 := by rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, hz, one_mul]

end Polynomial

section Scheme

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

local instance actualSectionsAlgebra (W : (threefold φ).Opens) :
    Algebra K Γ(threefold φ,W) := (sectionCoefficients (toBase φ) W).toAlgebra

/-- The published chart map, transported by the original coefficient-ring
equivalence to the public ordinary relative-form carrier. -/
def sectionMapSec (W : (threefold φ).Opens) (hW : W ≤ coordinateOpen φ 0) :
    Hyp (polynomial φ 0) →ₐ[K] Sec (toBase φ) W :=
  (canonicalRingEquiv (toBase φ) W).symm.toAlgHom.comp (sectionMap φ 0 W hW)

theorem sectionMapSec_coordinate (W : (threefold φ).Opens)
    (hW : W ≤ coordinateOpen φ 0) (j : Fin 4) :
    sectionMapSec φ W hW (mk (polynomial φ 0) (X j)) =
      evaluateAlg φ 0 W hW (X (homogeneousIndex j)) := by
  change sectionMap φ 0 W hW (mk (polynomial φ 0) (X j)) =
    CycleQ2WeightedChartTransition.evaluate φ 0 W hW (X (homogeneousIndex j))
  have he := sectionMap_normalized φ 0 W hW (geometricWeight (homogeneousIndex j))
    (X (homogeneousIndex j))
    (isWeightedHomogeneous_X K geometricWeight (homogeneousIndex j))
  rw [normalDehom_coordinate (K := K) j] at he
  exact he.trans (evaluate_eq_normalized φ 0 W hW (X (homogeneousIndex j))
    (isWeightedHomogeneous_X K geometricWeight (homogeneousIndex j))).symm

variable (z : K) (hz : z ^ 3 = 1)

/-- Coordinate covariance of the original scheme pullback on every invariant
subopen of chart zero. The covariance is not an input assumption. -/
theorem sectionMapSec_pullback (W : (threefold φ).Opens)
    (hW : W ≤ coordinateOpen φ 0) (hτW : W ≤ (modelIso φ z hz).hom ⁻¹ᵁ W)
    (j : Fin 4) :
    secPullback (model_over φ z hz) hτW
        (sectionMapSec φ W hW (mk (polynomial φ 0) (X j))) =
      algebraMap K (Sec (toBase φ) W) (character z j) *
        sectionMapSec φ W hW (mk (polynomial φ 0) (X j)) := by
  simp only [sectionMapSec_coordinate]
  have he := normalized_coordinate_pullback φ z hz 0 (homogeneousIndex j)
    W W hW hW hτW
  rw [character_formula z hz j] at he
  exact he

variable (hg : Ideal.span (Set.range (gradientEntry (polynomial φ 0))) = ⊤)

/-- The exact original normal-first residue, in the shared ordinary carrier. -/
def sharedVolume (W : (threefold φ).Opens) (hW : W ≤ coordinateOpen φ 0) :
    deRhamSec (toBase φ) W 3 :=
  deRhamMap (sectionMapSec φ W hW) 3 (volume (polynomial φ 0) hg)

/-- The shared representative is exactly the published normal-first chart
residue after the existing carrier equivalence. -/
theorem sharedVolume_native (W : (threefold φ).Opens)
    (hW : W ≤ coordinateOpen φ 0) :
    CycleQ2NativeRelativeCarrier.lift (toBase φ) 3 W (sharedVolume φ hg W hW) =
      exteriorPullback (sectionMap φ 0 W hW) 3 (volume (polynomial φ 0) hg) := by
  have he : (canonicalRingEquiv (toBase φ) W).toAlgHom.comp (sectionMapSec φ W hW) =
      sectionMap φ 0 W hW := by
    ext a
    exact (canonicalRingEquiv (toBase φ) W).apply_symm_apply _
  change deRhamMap (canonicalRingEquiv (toBase φ) W).toAlgHom 3
      (deRhamMap (sectionMapSec φ W hW) 3 (volume (polynomial φ 0) hg)) = _
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, he]
  exact (exteriorPullback_eq (sectionMap φ 0 W hW) 3 _).symm

/-- The actual model automorphism multiplies the actual chart-zero residue
volume by z². The polynomial and coordinate characters are proved above. -/
theorem sharedVolume_pullback (W : (threefold φ).Opens)
    (hW : W ≤ coordinateOpen φ 0) (hτW : W ≤ (modelIso φ z hz).hom ⁻¹ᵁ W) :
    deRhamMap (secPullback (model_over φ z hz) hτW) 3
        (sharedVolume φ hg W hW) = z ^ 2 • sharedVolume φ hg W hW := by
  have he := volume_covariance (polynomial φ 0) hg (sectionMapSec φ W hW)
    (secPullback (model_over φ z hz) hτW) (character z)
    (normal_polynomial_fixed z hz φ) (sectionMapSec_pullback φ z hz W hW hτW)
  rw [character_product z hz] at he
  simp only [exteriorPullback_eq] at he
  change deRhamMap (secPullback (model_over φ z hz) hτW) 3
      (sharedVolume φ hg W hW) =
    algebraMap K (Sec (toBase φ) W) (z ^ 2) • sharedVolume φ hg W hW at he
  exact he.trans (IsScalarTower.algebraMap_smul (Sec (toBase φ) W) (z ^ 2) _)

end Scheme

end CycleQ2NativeActualVolumeAction

namespace CycleQ2GenericActualVolumeAction

open AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2GenericHodgeCanonicalTrace (normalGradient_span)
open CycleQ2GenericOrbitAction (modelIso model_over)
open CycleQ2NativeActualVolumeAction (sharedVolume)

/-- On the actual generic coefficient point the original proved gradient
certificate discharges the regularity premise of the volume action. -/
theorem sharedVolume_pullback (z : K) (hz : z ^ 3 = 1)
    (W : (threefold coeff).Opens) (hW : W ≤ coordinateOpen coeff 0)
    (hτW : W ≤ (modelIso coeff z hz).hom ⁻¹ᵁ W) :
    deRhamMap (secPullback (model_over coeff z hz) hτW) 3
        (sharedVolume coeff (normalGradient_span 0) W hW) =
      z ^ 2 • sharedVolume coeff (normalGradient_span 0) W hW :=
  CycleQ2NativeActualVolumeAction.sharedVolume_pullback coeff z hz
    (normalGradient_span 0) W hW hτW

end CycleQ2GenericActualVolumeAction

end

#print axioms CycleQ2NativeActualVolumeAction.normal_polynomial_fixed
#print axioms CycleQ2NativeActualVolumeAction.sectionMapSec_pullback
#print axioms CycleQ2NativeActualVolumeAction.sharedVolume_native
#print axioms CycleQ2NativeActualVolumeAction.sharedVolume_pullback
#print axioms CycleQ2GenericActualVolumeAction.sharedVolume_pullback
