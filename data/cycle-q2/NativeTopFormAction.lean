import Proposal.NativeAllChartVolumeAction
import Proposal.NativeCanonicalTopCech
import Proposal.NativeConstantGlobalSections

/-! # Action on the actual canonical top forms represented by constants
Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeTopFormAction

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen quotient quotient_mem_grade)
open CycleQ2HodgeThreefoldTwist (twist chartFrame homogeneousSection)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2NativeRelativeConormalExact (chartAlgebra)
open CycleQ2NativeCanonicalTopFaces (sharedEquiv lift_sharedEquiv)
open CycleQ2NativeCanonicalContractionFaces (orientedVolume)
open CycleQ2NativeRelativeCarrier (lift liftEquiv canonicalRingEquiv)
open CycleQ2NativeAllChartVolumeAction (sharedVolume sharedVolume_native sharedVolume_pullback)
open CycleQ2NativeZeroTwistRow (frameToSec)
open CycleQ2NativeConstantGlobalSections (constantSection)
open CycleQ2SeedSectionSheafLocal (moduleRes)
open CycleQ2WeightedChartTransition (evaluate_eq_normalized evaluate_C_sec)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra
attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
    (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i)
    (T : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hT : letI := chartAlgebra φ i V hi; IsLocalization T Γ(threefold φ,V))

theorem sharedEquiv_one :
    sharedEquiv φ hg i V hi T hT 1 =
      (-1 : K)^i.val • sharedVolume φ i (hg i) V hi := by
  apply (liftEquiv (toBase φ) 3 V).injective
  change lift (toBase φ) 3 V _ = lift (toBase φ) 3 V _
  rw [lift_sharedEquiv, map_one, one_smul, map_smul, sharedVolume_native]
  change (-1 : Γ(threefold φ,V))^i.val • _ = (-1 : K)^i.val • _
  have he : (-1 : Γ(threefold φ,V))^i.val =
      algebraMap K Γ(threefold φ,V) ((-1 : K)^i.val) := by
    rw [map_pow, map_neg, map_one]
  rw [he]
  exact IsScalarTower.algebraMap_smul Γ(threefold φ,V) ((-1 : K)^i.val) _

theorem sharedEquiv_constant (c : K) :
    sharedEquiv φ hg i V hi T hT (algebraMap K (Sec (toBase φ) V) c) =
      c • ((-1 : K)^i.val • sharedVolume φ i (hg i) V hi) := by
  have he : algebraMap K (Sec (toBase φ) V) c = c • (1 : Sec (toBase φ) V) := by
    rw [Algebra.smul_def, mul_one]
  rw [he, map_smul, sharedEquiv_one]

theorem frameToSec_constant_restrict (c : K) :
    frameToSec φ i V hi
      (moduleRes (twist φ 0) (show V ≤ ⊤ from le_top) (constantSection φ c)) =
    algebraMap K (Sec (toBase φ) V) c := by
  change frameToSec φ i V hi
    (moduleRes (twist φ 0) (show V ≤ ⊤ from le_top)
      (homogeneousSection φ (quotient φ (C c))
        (quotient_mem_grade φ (C c) (isWeightedHomogeneous_C geometricWeight c)) ⊤)) = _
  have hr := CycleQ2HodgeThreefoldTwist.homogeneousSection_restrict φ
    (quotient φ (C c))
    (quotient_mem_grade φ (C c) (isWeightedHomogeneous_C geometricWeight c))
    (show V ≤ ⊤ from le_top)
  refine (congrArg (frameToSec φ i V hi) hr).trans ?_
  apply (secToΓ (toBase φ) V).injective
  change secToΓ (toBase φ) V ((secToΓ (toBase φ) V).symm
    (chartFrame φ 0 i V hi (homogeneousSection φ (quotient φ (C c))
      (quotient_mem_grade φ (C c) (isWeightedHomogeneous_C geometricWeight c)) V))) = _
  rw [RingEquiv.apply_symm_apply]
  refine (CycleQ2HodgeThreefoldTwist.homogeneousSection_coordinate φ
    (quotient φ (C c))
    (quotient_mem_grade φ (C c) (isWeightedHomogeneous_C geometricWeight c)) i V hi).trans ?_
  exact (evaluate_eq_normalized φ i V hi (C c)
    (isWeightedHomogeneous_C geometricWeight c)).symm.trans (evaluate_C_sec φ i V hi c)

theorem toTopForm_constant (c : K) :
    CycleQ2NativeCanonicalTopCech.toTopForm φ hg i V hi T hT
      (moduleRes (twist φ 0) (show V ≤ ⊤ from le_top) (constantSection φ c)) =
    c • ((-1 : K)^i.val • sharedVolume φ i (hg i) V hi) := by
  change sharedEquiv φ hg i V hi T hT
    (frameToSec φ i V hi
      (moduleRes (twist φ 0) (show V ≤ ⊤ from le_top) (constantSection φ c))) = _
  rw [frameToSec_constant_restrict, sharedEquiv_constant]

variable (z : K) (hz : z ^ 3 = 1)

theorem constant_pullback
    (hτ : V ≤ (CycleQ2GenericOrbitAction.modelIso φ z hz).hom ⁻¹ᵁ V) (c : K) :
    deRhamMap (secPullback (CycleQ2GenericOrbitAction.model_over φ z hz) hτ) 3
      (CycleQ2NativeCanonicalTopCech.toTopForm φ hg i V hi T hT
        (moduleRes (twist φ 0) (show V ≤ ⊤ from le_top) (constantSection φ c))) =
    z ^ 2 • CycleQ2NativeCanonicalTopCech.toTopForm φ hg i V hi T hT
      (moduleRes (twist φ 0) (show V ≤ ⊤ from le_top) (constantSection φ c)) := by
  rw [toTopForm_constant, map_smul, map_smul,
    sharedVolume_pullback φ i z hz (hg i) V hi hτ]
  rw [smul_comm ((-1 : K)^i.val) (z ^ 2), smul_comm c (z ^ 2)]

end CycleQ2NativeTopFormAction
end
#print axioms CycleQ2NativeTopFormAction.constant_pullback
