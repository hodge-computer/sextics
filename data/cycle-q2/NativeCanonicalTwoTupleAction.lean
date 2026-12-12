import Proposal.NativePositiveCotangentAction
import Proposal.NativeAllChartVolumeAction

/-!
# Actual residue contraction intertwines the original actions with character z²

The normal-kernel action is dual to the original ordinary one-form pullback.
The original oriented residue has character z² on every coordinate chart.
Interior naturality therefore proves the exact twisted square on every
ordered two-form cochain and on its original quotient cohomology.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeCanonicalTwoAction

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeCanonicalChartVolumes (sectionMap)
open CycleQ2HodgeHypersurfaceVolume (volume)
open CycleQ2NativePositiveNormalExact (normalKernel)
open CycleQ2NativeCanonicalContractionFaces (orientedVolume toTwo toTwo_apply)
open CycleQ2NativeCanonicalTwoCech
open CycleQ2NativePositiveCotangentAction (normalTuple tupleDual tupleDual_pull)
open CycleQ2NativeCoordinateTuplePullback (tupleStable tuplePull tupleGamma)
open CycleQ2NativeRelativeCarrier (lift liftEquiv exteriorPullback_eq)
open CycleQ2NativeOneCarrierPullback (lift_pullback)
open CycleQ2ExactFrameThreeDeRham (onePullback exteriorPullback)
open CycleQ2LiteralThreefoldResidueContraction (interior interior_natural)
open CycleQ2NativePositiveEulerAction (normalKernelChain)
open CycleQ2GenericOrbitAction (model_over)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra
attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (z : K) (hz : z ^ 3 = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)

/-- The actual oriented residue on every ordered overlap has character z². -/
theorem orientedVolume_pull {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    exteriorPullback (tupleGamma φ z hz α) 3
      (orientedVolume φ hg (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0)) =
      z ^ 2 • orientedVolume φ hg (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0) := by
  let W := opensInter (coordinateOpen φ) α
  let Ω := CycleQ2NativeAllChartVolumeAction.sharedVolume φ (α 0) (hg (α 0))
    W (opensInter_le (coordinateOpen φ) α 0)
  let V := exteriorPullback (sectionMap φ (α 0) W (opensInter_le (coordinateOpen φ) α 0)) 3
    (volume (polynomial φ (α 0)) (hg (α 0)))
  have hΩ : lift (toBase φ) 3 W Ω = V :=
    CycleQ2NativeAllChartVolumeAction.sharedVolume_native φ (α 0) (hg (α 0))
      W (opensInter_le (coordinateOpen φ) α 0)
  have hV : exteriorPullback (tupleGamma φ z hz α) 3 V = z ^ 2 • V := by
    calc
      _ = deRhamMap (tupleGamma φ z hz α) 3 (lift (toBase φ) 3 W Ω) :=
        (congrArg (exteriorPullback (tupleGamma φ z hz α) 3) hΩ.symm).trans
          (exteriorPullback_eq (tupleGamma φ z hz α) 3 _)
      _ = lift (toBase φ) 3 W (deRhamMap (tuplePull φ z hz α) 3 Ω) :=
        (lift_pullback φ W (tuplePull φ z hz α) 3 Ω).symm
      _ = lift (toBase φ) 3 W (z ^ 2 • Ω) :=
        congrArg (lift (toBase φ) 3 W)
          (CycleQ2NativeAllChartVolumeAction.sharedVolume_pullback φ (α 0) z hz (hg (α 0))
            W (opensInter_le (coordinateOpen φ) α 0) (tupleStable φ z hz α))
      _ = z ^ 2 • V :=
        ((lift (toBase φ) 3 W).map_smul (z ^ 2) Ω).trans
          (congrArg (fun ω => z ^ 2 • ω) hΩ)
  change exteriorPullback (tupleGamma φ z hz α) 3 ((-1 : Γ(threefold φ,W)) ^ (α 0).val • V) =
    z ^ 2 • ((-1 : Γ(threefold φ,W)) ^ (α 0).val • V)
  rw [map_smulₛₗ, map_pow, map_neg, map_one, hV]
  exact smul_comm _ _ _

/-- Interior multiplication gives the actual twisted two-form square. -/
theorem toTwo_pull {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (v : Γ(normalKernel φ,opensInter (coordinateOpen φ) α)) :
    exteriorPullback (tupleGamma φ z hz α) 2
      (toTwo φ hg (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0) (tupleSubmonoid φ α) (tuple_localization φ α) v) =
      z ^ 2 • toTwo φ hg (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0) (tupleSubmonoid φ α) (tuple_localization φ α)
        (normalTuple φ z hz α v) := by
  let Ω := orientedVolume φ hg (α 0) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0)
  have hn := interior_natural (tupleGamma φ z hz α).toRingHom
    (onePullback (tupleGamma φ z hz α)) (tupleDual φ α v)
    (tupleDual φ α (normalTuple φ z hz α v))
    (tupleDual_pull φ z hz α v) 2 Ω
  rw [toTwo_apply, toTwo_apply]
  exact hn.symm.trans
    ((congrArg (interior 2 (tupleDual φ α (normalTuple φ z hz α v)))
      (orientedVolume_pull φ z hz hg α)).trans
        (((interior 2 (tupleDual φ α (normalTuple φ z hz α v))).restrictScalars K).map_smul
          (z ^ 2) Ω))

/-- The carrier comparison is the original secToGamma exterior equivalence. -/
theorem tupleToTwo_pull {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (v : Γ(normalKernel φ,opensInter (coordinateOpen φ) α)) :
    deRhamMap (tuplePull φ z hz α) 2 (tupleToTwo φ hg α v) =
      z ^ 2 • tupleToTwo φ hg α (normalTuple φ z hz α v) := by
  let W := opensInter (coordinateOpen φ) α
  apply (liftEquiv (toBase φ) 2 W).injective
  have hv := lift_sharedToTwo φ hg (α 0) W (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α) v
  have hu := lift_sharedToTwo φ hg (α 0) W (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α) (normalTuple φ z hz α v)
  exact (lift_pullback φ W (tuplePull φ z hz α) 2 (tupleToTwo φ hg α v)).trans
    ((congrArg (deRhamMap (tupleGamma φ z hz α) 2) hv).trans
      ((exteriorPullback_eq (tupleGamma φ z hz α) 2 _).symm.trans
        ((toTwo_pull φ z hz hg α v).trans
          ((congrArg (fun ω => z ^ 2 • ω) hu.symm).trans
            ((lift (toBase φ) 2 W).map_smul (z ^ 2) (tupleToTwo φ hg α (normalTuple φ z hz α v))).symm))))

end CycleQ2NativeCanonicalTwoAction

#print axioms CycleQ2NativeCanonicalTwoAction.orientedVolume_pull
#print axioms CycleQ2NativeCanonicalTwoAction.tupleToTwo_pull
