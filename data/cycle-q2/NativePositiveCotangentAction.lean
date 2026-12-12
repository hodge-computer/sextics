import Proposal.NativePositiveEulerAction
import Proposal.NativeNegativeOneFormAction
import Proposal.NativeTwistPairingAction
import Proposal.NativeCanonicalTwoCech

/-!
# The actual positive normal-kernel action is dual to ordinary pullback

Opposite original twist coefficients pair in the original section ring.
Their coordinate characters cancel, and the actual ordinary conormal
presentation transports this identity to every relative one-form.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativePositiveCotangentAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeComputer.CechDeRham
open scoped KaehlerDifferential
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2HodgeThreefoldTwist (twist chartFrame)
open CycleQ2HodgeEulerSheaf (normalMap)
open CycleQ2HodgeCotangentEulerSheaf (ambient pieceMap eulerMap)
open CycleQ2NativePositiveNormalExact (normalKernel)
open CycleQ2NativePositiveCotangentDual (normalSection positiveCoefficient pair toCotangentDual)
open CycleQ2NativePositiveEulerAction (positiveTuple normal_square normalKernelChain)
open CycleQ2NativeNegativeEulerAction (ambientTuple)
open CycleQ2NativeTwistCechAction (tupleLinear)
open CycleQ2NativeCoordinateTuplePullback (tupleStable tuplePull tupleGamma)
open CycleQ2NativeRelativeCotangentFrames (Form nativeForm)
open CycleQ2NativeCanonicalTwoCech (tupleSubmonoid tuple_localization)
open CycleQ2ExactFrameThreeDeRham (onePullback)
open CycleQ2GenericOrbitAction (coordinateScale)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra
attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K) (z : K) (hz : z ^ 3 = 1)

/-- The tuple action occurring in the actual normal-kernel chain map. -/
def normalTuple {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Module.End K Γ(normalKernel φ,opensInter (coordinateOpen φ) α) :=
  CycleQ2NativeModuleKernelAction.kernelTuple φ (normalMap φ)
    (positiveTuple φ z hz) (tupleLinear φ z hz 6) (normal_square φ z hz) α

theorem normalTuple_inclusion {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (v : Γ(normalKernel φ,opensInter (coordinateOpen φ) α)) :
    normalSection φ (opensInter (coordinateOpen φ) α) (normalTuple φ z hz α v) =
      positiveTuple φ z hz α (normalSection φ (opensInter (coordinateOpen φ) α) v) :=
  CycleQ2NativeModuleKernelAction.kernelLinear_inclusion φ (normalMap φ) _ _ _ _ v

private theorem positive_piece {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (v : Γ(normalKernel φ,opensInter (coordinateOpen φ) α)) (j : Fin 5) :
    (Pi.π (CycleQ2HodgeEulerSheaf.pieces φ) j).app (opensInter (coordinateOpen φ) α)
      (normalSection φ (opensInter (coordinateOpen φ) α) (normalTuple φ z hz α v)) =
      coordinateScale z j ^ 2 • tupleLinear φ z hz (geometricWeight j) α
        ((Pi.π (CycleQ2HodgeEulerSheaf.pieces φ) j).app (opensInter (coordinateOpen φ) α)
          (normalSection φ (opensInter (coordinateOpen φ) α) v)) :=
  (congrArg ((Pi.π (CycleQ2HodgeEulerSheaf.pieces φ) j).app (opensInter (coordinateOpen φ) α))
    (normalTuple_inclusion φ z hz α v)).trans
      (CycleQ2NativeTwistProductAction.productTupleLinear_component φ z hz
        (fun j => (geometricWeight j : ℤ)) (fun j => coordinateScale z j ^ 2) α _ j)

private theorem negative_piece {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (a : Γ(ambient φ,opensInter (coordinateOpen φ) α)) (j : Fin 5) :
    (pieceMap φ j).app (opensInter (coordinateOpen φ) α) (ambientTuple φ z hz α a) =
      coordinateScale z j • tupleLinear φ z hz (-(geometricWeight j : ℤ)) α
        ((pieceMap φ j).app (opensInter (coordinateOpen φ) α) a) := by
  exact (congrArg
    ((Pi.π (CycleQ2HodgeCotangentEulerSheaf.pieces φ) j).app (opensInter (coordinateOpen φ) α))
    (CycleQ2NativeNegativeEulerAction.ambientTuple_inclusion φ z hz α a)).trans
      (CycleQ2NativeNegativeEulerAction.rawTuple_component φ z hz α _ j)

/-- Actual positive/negative pairing commutes with the original ring pullback. -/
theorem pair_pull {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (v : Γ(normalKernel φ,opensInter (coordinateOpen φ) α))
    (a : Γ(ambient φ,opensInter (coordinateOpen φ) α)) :
    pair φ (α 0) (opensInter (coordinateOpen φ) α) (opensInter_le (coordinateOpen φ) α 0)
      (normalTuple φ z hz α v) (ambientTuple φ z hz α a) =
      tupleGamma φ z hz α
        (pair φ (α 0) (opensInter (coordinateOpen φ) α) (opensInter_le (coordinateOpen φ) α 0) v a) := by
  unfold CycleQ2NativePositiveCotangentDual.pair
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hp := congrArg
    (chartFrame φ (geometricWeight j) (α 0) (opensInter (coordinateOpen φ) α)
      (opensInter_le (coordinateOpen φ) α 0)) (positive_piece φ z hz α v j)
  have hn := congrArg
    (chartFrame φ (-(geometricWeight j : ℤ)) (α 0) (opensInter (coordinateOpen φ) α)
      (opensInter_le (coordinateOpen φ) α 0)) (negative_piece φ z hz α a j)
  exact (congrArg₂ (fun x y : Γ(threefold φ,opensInter (coordinateOpen φ) α) => x * y) hp hn).trans
    (CycleQ2NativeTwistPairingAction.tuple_weighted_opposite_frame φ z hz (geometricWeight j) j
      α (tupleStable φ z hz α)
      ((Pi.π (CycleQ2HodgeEulerSheaf.pieces φ) j).app (opensInter (coordinateOpen φ) α)
        (normalSection φ (opensInter (coordinateOpen φ) α) v))
      ((pieceMap φ j).app (opensInter (coordinateOpen φ) α) a))

/-- The original ordinary cotangent functional on an actual ordered face. -/
def tupleDual {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (v : Γ(normalKernel φ,opensInter (coordinateOpen φ) α)) :
    Form φ (opensInter (coordinateOpen φ) α) →ₗ[Γ(threefold φ,opensInter (coordinateOpen φ) α)]
      Γ(threefold φ,opensInter (coordinateOpen φ) α) :=
  toCotangentDual φ (α 0) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0) (tupleSubmonoid φ α) (tuple_localization φ α) v

/-- The actual positive normal-kernel action is dual to the original
ordinary pullback on every relative one-form. -/
theorem tupleDual_pull {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (v : Γ(normalKernel φ,opensInter (coordinateOpen φ) α))
    (ω : Form φ (opensInter (coordinateOpen φ) α)) :
    tupleDual φ α (normalTuple φ z hz α v) (onePullback (tupleGamma φ z hz α) ω) =
      tupleGamma φ z hz α (tupleDual φ α v ω) := by
  obtain ⟨a, rfl⟩ := CycleQ2NativeRelativeConormalExact.nativeForm_surjective φ (α 0)
    (opensInter (coordinateOpen φ) α) (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α) ω
  rw [CycleQ2NativeNegativeOneFormAction.nativeForm_pull]
  exact (CycleQ2NativePositiveCotangentDual.toCotangentDual_nativeForm φ (α 0)
    (opensInter (coordinateOpen φ) α) (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α) (normalTuple φ z hz α v)
    (ambientTuple φ z hz α a)).trans
      ((pair_pull φ z hz α v a).trans
        (congrArg (tupleGamma φ z hz α)
          (CycleQ2NativePositiveCotangentDual.toCotangentDual_nativeForm φ (α 0)
            (opensInter (coordinateOpen φ) α) (opensInter_le (coordinateOpen φ) α 0)
            (tupleSubmonoid φ α) (tuple_localization φ α) v a).symm))

end CycleQ2NativePositiveCotangentAction

#print axioms CycleQ2NativePositiveCotangentAction.pair_pull
#print axioms CycleQ2NativePositiveCotangentAction.tupleDual_pull
