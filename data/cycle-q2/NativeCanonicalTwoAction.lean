import Proposal.NativeCanonicalTwoTupleAction
import Proposal.NativeCanonicalTwoHOne
import Proposal.NativeFixedDeRham
import Proposal.KComplexTwistedNaturality
import Proposal.CechColumnPullback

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

variable (h : IsUnit (φ vertexCoefficient))

local instance modelSeparated : (threefold φ).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

/-- Exactly the column action used by the public fixed de Rham bound. -/
def twoAction : KChainMap (twoFormComplex φ) (twoFormComplex φ) :=
  CycleQ2CechColumnPullback.columnAction (model_over φ z hz)
    (CycleQ2NativeFixedDeRham.coordinateCover φ h)
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 2

theorem toTwoChain_pull (n : ℤ) (v : (normalComplex φ).obj n) :
    (twoAction φ z hz h).f n ((toTwoChain φ hg).f n v) =
      z ^ 2 • (toTwoChain φ hg).f n ((normalKernelChain φ z hz).f n v) := by
  cases n with
  | ofNat q =>
    funext α
    exact tupleToTwo_pull φ z hz hg α (v α)
  | negSucc q =>
    change (0 : PUnit) = z ^ 2 • (0 : PUnit)
    exact Subsingleton.elim _ _

theorem toTwoH_pull (n : ℤ) (x : (normalComplex φ).H n) :
    (twoAction φ z hz h).mapH n ((toTwoChain φ hg).mapH n x) =
      z ^ 2 • (toTwoChain φ hg).mapH n ((normalKernelChain φ z hz).mapH n x) :=
  CycleQ2KComplexTwistedNaturality.mapH (normalKernelChain φ z hz)
    (twoAction φ z hz h) (toTwoChain φ hg) (z ^ 2) (toTwoChain_pull φ z hz hg h) n x

end CycleQ2NativeCanonicalTwoAction

#print axioms CycleQ2NativeCanonicalTwoAction.tupleToTwo_pull
#print axioms CycleQ2NativeCanonicalTwoAction.toTwoH_pull
