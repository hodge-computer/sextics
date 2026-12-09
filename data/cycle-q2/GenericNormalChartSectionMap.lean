import Proposal.GenericRelativeChartSectionAlgebra
import Proposal.GenericNormalFirstChart
import Proposal.GeometricHodgeAffineChartSections
import Proposal.GeometricHodgeTwistRatios

/-!
# The actual normal-first affine chart map on projective sections

Exact dependency extraction from the pinned aa6b96f proposal.
The original public declarations and mathematical normalizations are retained.
Verification and any ordinary-option elaboration repairs are recorded separately
in recovery/actual-volume-extraction.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2HodgeMonicFaceTrace
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeNormalFirstChart (chartEquiv affineChart)
open CycleQ2GeometricAffineChartSections (chartSection)
variable {k : Type} [Field k] [CharZero k] (φ : CoeffRing →+* k) (i : Fin 4)

theorem normalSection_raw (W : (threefold φ).Opens) (hW : W ≤ coordinateOpen φ i)
    (a : CycleQ2HodgeEuler.chart φ i) :
    chartSection (CycleQ2HodgeEulerChartBinding.affineChart φ i) (Over.mk (homOfLE hW)) a =
      chartSection (affineChart φ i) (Over.mk (homOfLE hW)) (chartEquiv φ i a) := by
  have hc : (affineChart φ i).inv ≫ (coordinateOpen φ i).ι ≫ 𝟙 (threefold φ) =
      Spec.map (CommRingCat.ofHom (chartEquiv φ i).toRingHom) ≫
        (CycleQ2HodgeEulerChartBinding.affineChart φ i).inv ≫ (coordinateOpen φ i).ι := by
    change (Spec.map (CommRingCat.ofHom (chartEquiv φ i).toRingHom) ≫
      (CycleQ2HodgeEulerChartBinding.affineChart φ i).inv) ≫
        (coordinateOpen φ i).ι ≫ 𝟙 _ = _
    simp only [Category.comp_id,Category.assoc]
  have hid : Scheme.Hom.appLE (𝟙 (threefold φ)) W W (le_refl _) =
      𝟙 Γ(threefold φ,W) := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    change (threefold φ).presheaf.map (𝟙 (op W)) = 𝟙 _
    exact (threefold φ).presheaf.map_id _
  have he := CycleQ2ChartSectionPullback.chartSection_pullback (𝟙 (threefold φ))
      (CycleQ2HodgeEulerChartBinding.affineChart φ i) (affineChart φ i)
      (chartEquiv φ i).toRingHom (le_refl _) hc W hW W hW (le_refl _) a
  rw [hid, ConcreteCategory.id_apply] at he
  convert he using 1 <;> rfl


end CycleQ2HodgeMonicFaceTrace

namespace CycleQ2HodgeCanonicalChartVolumes
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold
  (threefold toBase coordinateOpen quotient quotient_mem_grade)
open CycleQ2HodgeEulerChartDerivations (Hyp mk)
open CycleQ2HodgeNormalFirstChart (polynomial affineChart affineChart_overBase)
open CycleQ2HodgeNormalCoordinateChange (normalDehom)
open CycleQ2HodgeTwistRatios (normalized)
open CycleQ2RelativeAffineChartSections (chartAlgHom)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

local instance sectionAlgebra (W : (threefold φ).Opens) : Algebra K Γ(threefold φ,W) :=
  (sectionCoefficients (toBase φ) W).toAlgebra

def sectionMap (i : Fin 4) (W : (threefold φ).Opens) (hi : W ≤ coordinateOpen φ i) :
    Hyp (polynomial φ i) →ₐ[K] Γ(threefold φ,W) :=
  chartAlgHom (affineChart φ i) (toBase φ) (affineChart_overBase φ i)
    (Over.mk (homOfLE hi))

/-- The actual normal-first affine chart map sends every homogeneous
polynomial to its original projective fraction. -/
theorem sectionMap_normalized (i : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (n : ℕ) (p : MvPolynomial (Fin 5) K)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    sectionMap φ i W hi (mk (polynomial φ i) (normalDehom i p)) =
      normalized φ i (quotient φ p) (by simpa using quotient_mem_grade φ p hp) W hi := by
  change CycleQ2GeometricAffineChartSections.chartSection (affineChart φ i)
    (Over.mk (homOfLE hi))
    (CycleQ2HodgeNormalFirstChart.chartEquiv φ i
      (CycleQ2HodgeEuler.chartMap φ i (CycleQ2HodgeEuler.dehom i p))) = _
  rw [← CycleQ2HodgeMonicFaceTrace.normalSection_raw φ i,
    ← CycleQ2HodgeEulerChartBinding.chartEquiv_fraction φ i n p hp,
    CycleQ2HodgeCubicSectionComparison.affineChartSection]
  rfl


end CycleQ2HodgeCanonicalChartVolumes
end
#print axioms CycleQ2HodgeMonicFaceTrace.normalSection_raw
#print axioms CycleQ2HodgeCanonicalChartVolumes.sectionMap_normalized
