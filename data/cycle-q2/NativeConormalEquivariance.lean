import Proposal.NativeNegativeOneFormAction
import Proposal.NativeConormalCechConnecting
import Proposal.NativeFixedDeRham
import Proposal.KComplexConnectingNaturality
import Proposal.CechColumnPullback

/-!
# Equivariance of the original conormal connecting map

The source action is exactly the public relative Čech-de Rham column
pullback. The two section squares on original ordered overlaps give a
commuting diagram of the original conormal sequence. Naturality applies
to its existing positive connecting map.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeConormalEquivariance

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2GenericOrbitAction (model_over)
open CycleQ2HodgeCotangentEulerSheaf (ambient conormalMap)
open CycleQ2NativeConormalCech
open CycleQ2NativeTwistCechAction (twistChain tupleLinear)
open CycleQ2NativeNegativeEulerAction (ambientChain ambientTuple conormal_square)
open CycleQ2NativeCoordinateTuplePullback (tuplePull)
open CycleQ2NativeNegativeOneFormAction (ordinaryToSharedOne_nativeForm_pull)
open CycleQ2NativeFixedDeRham (coordinateCover coordinateCover_stable)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule
attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)

local instance modelSeparated : (threefold φ).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

/-- The exact action on the ordinary one-form column of the public complex. -/
def oneChain : KChainMap (oneFormComplex φ) (oneFormComplex φ) :=
  CycleQ2CechColumnPullback.columnAction (model_over φ z hz)
    (coordinateCover φ h) (coordinateCover_stable φ h z hz) 1

@[simp] theorem oneChain_ofNat (q : ℕ) (c : (oneFormComplex φ).obj (Int.ofNat q))
    (α : Fin (q + 1) → Fin 4) :
    (oneChain φ h z hz).f (Int.ofNat q) c α =
      deRhamMap (tuplePull φ z hz α) 1 (c α) := rfl

/-- The actual conormal sheaf map is a square of the original chain actions. -/
theorem conormalChain_square :
    (conormalChain φ).comp (twistChain φ z hz (-6)) =
      (ambientChain φ z hz).comp (conormalChain φ) := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat q =>
    apply LinearMap.ext
    intro s
    funext α
    change (conormalMap φ).app (opensInter (coordinateOpen φ) α)
        (tupleLinear φ z hz (-6) α (s α)) =
      ambientTuple φ z hz α ((conormalMap φ).app (opensInter (coordinateOpen φ) α) (s α))
    exact (conormal_square φ z hz α (s α)).symm
  | negSucc q => rfl

/-- The actual ordinary one-form quotient is a square of the public actions. -/
theorem toOneChain_square :
    (toOneChain φ).comp (ambientChain φ z hz) =
      (oneChain φ h z hz).comp (toOneChain φ) := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat q =>
    apply LinearMap.ext
    intro s
    funext α
    exact (ordinaryToSharedOne_nativeForm_pull φ z hz α (s α)).symm
  | negSucc q => rfl

variable
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- Equivariance of the original positive connecting map on actual H². -/
theorem delta2_equivariant (x : (oneFormComplex φ).H 2) :
    CycleQ2SmoothConormalCech.delta2 φ hg ((oneChain φ h z hz).mapH 2 x) =
      (twistChain φ z hz (-6)).mapH 3 (CycleQ2SmoothConormalCech.delta2 φ hg x) :=
  CycleQ2KComplexShortExactConnecting.connecting_natural
    (conormalChain φ) (toOneChain φ)
    (CycleQ2SmoothConormalCech.conormalChain_injective φ hg)
    (CycleQ2SmoothConormalCech.toOneChain_surjective φ hg)
    (CycleQ2SmoothConormalCech.chain_exact φ hg)
    (conormalChain φ) (toOneChain φ)
    (CycleQ2SmoothConormalCech.conormalChain_injective φ hg)
    (CycleQ2SmoothConormalCech.toOneChain_surjective φ hg)
    (CycleQ2SmoothConormalCech.chain_exact φ hg)
    (twistChain φ z hz (-6)) (ambientChain φ z hz) (oneChain φ h z hz)
    (conormalChain_square φ z hz) (toOneChain_square φ h z hz) x

end CycleQ2NativeConormalEquivariance

#print axioms CycleQ2NativeConormalEquivariance.oneChain
#print axioms CycleQ2NativeConormalEquivariance.delta2_equivariant
