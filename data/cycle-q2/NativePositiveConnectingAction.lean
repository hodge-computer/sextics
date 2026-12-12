import Proposal.NativePositiveEulerAction
import Proposal.NativePositiveNormalConnecting
import Proposal.KComplexConnectingNaturality

/-! Naturality of the actual positive normal boundary for the original
cyclic action, using the proved radial/normal action squares. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativePositiveConnectingAction

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2NativePositiveNormalConnecting
open CycleQ2NativePositiveEulerAction
open CycleQ2NativeTwistCechAction
open CycleQ2NativeTwistProductAction

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (z : K) (hz : z ^ 3 = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
    CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- The specified actual normal connecting map is equivariant. -/
theorem delta0_equivariant (x : (positiveComplex φ).H 0) :
    delta0 φ hg ((twistChain φ z hz 6).mapH 0 x) =
      (normalKernelChain φ z hz).mapH 1 (delta0 φ hg x) :=
  CycleQ2KComplexNormalConnecting.connecting_natural
    (inclusionChain φ) (normalChain φ)
    (inclusionChain_injective φ) (normalChain_surjective φ hg) (chain_exact φ)
    (inclusionChain φ) (normalChain φ)
    (inclusionChain_injective φ) (normalChain_surjective φ hg) (chain_exact φ)
    (normalKernelChain φ z hz) (positiveRawChain φ z hz) (twistChain φ z hz 6)
    (normal_inclusion_square φ z hz) (normal_chain_square φ z hz) x

end CycleQ2NativePositiveConnectingAction

#print axioms CycleQ2NativePositiveConnectingAction.delta0_equivariant
