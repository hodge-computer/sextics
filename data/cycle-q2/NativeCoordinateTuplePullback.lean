import Proposal.NativeTwistCechAction
import Proposal.NativeOneCarrierPullback

/-!
# Original section-ring pullback on every ordered coordinate overlap

The original cyclic scheme map preserves the open represented by each
ordered tuple. Its algebra pullback and the original Gamma carrier map
are exposed here for both Euler rows.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeCoordinateTuplePullback

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GenericOrbitAction (modelIso model_over coordinateScale normalized_coordinate_pullback)
open CycleQ2NativeTwistCechAction (tupleSet tupleOpen_eq_face)
open CycleQ2NativeStructureTraceAction (preimage_face)
open CycleQ2NativeOneCarrierPullback (gammaPullback)
open CycleQ2NativeRelativeCotangentFrames (coordinate)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K) (z : K) (hz : z ^ 3 = 1)

/-- Stability of the original open, including ordered tuples with repetitions. -/
theorem tupleStable {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    opensInter (coordinateOpen φ) α ≤
      (modelIso φ z hz).hom ⁻¹ᵁ opensInter (coordinateOpen φ) α := by
  rw [tupleOpen_eq_face, preimage_face]

/-- The original scheme pullback on the shared Sec carrier. -/
def tuplePull {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Sec (toBase φ) (opensInter (coordinateOpen φ) α) →ₐ[K]
      Sec (toBase φ) (opensInter (coordinateOpen φ) α) :=
  secPullback (model_over φ z hz) (tupleStable φ z hz α)

/-- The same original pullback expressed through secToGamma. -/
def tupleGamma {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Γ(threefold φ,opensInter (coordinateOpen φ) α) →ₐ[K]
      Γ(threefold φ,opensInter (coordinateOpen φ) α) :=
  gammaPullback φ (opensInter (coordinateOpen φ) α) (tuplePull φ z hz α)

@[simp] theorem tupleGamma_apply {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (s : Γ(threefold φ,opensInter (coordinateOpen φ) α)) :
    tupleGamma φ z hz α s =
      (modelIso φ z hz).hom.appLE (opensInter (coordinateOpen φ) α)
        (opensInter (coordinateOpen φ) α) (tupleStable φ z hz α) s := rfl

/-- The normalized coordinate has its literal numerator/denominator character. -/
theorem coordinate_pull {q : ℕ} (α : Fin (q + 1) → Fin 4) (i : Fin 4)
    (hi : opensInter (coordinateOpen φ) α ≤ coordinateOpen φ i) (j : Fin 5) :
    tupleGamma φ z hz α (coordinate φ i (opensInter (coordinateOpen φ) α) hi j) =
      algebraMap K Γ(threefold φ,opensInter (coordinateOpen φ) α)
        (coordinateScale z j * (coordinateScale z i.castSucc ^ 2) ^ geometricWeight j) *
          coordinate φ i (opensInter (coordinateOpen φ) α) hi j := by
  have he := normalized_coordinate_pullback φ z hz i j
    (opensInter (coordinateOpen φ) α) (opensInter (coordinateOpen φ) α)
    hi hi (tupleStable φ z hz α)
  have hx : CycleQ2WeightedChartTransition.evaluateAlg φ i
      (opensInter (coordinateOpen φ) α) hi (X j) =
    coordinate φ i (opensInter (coordinateOpen φ) α) hi j :=
    CycleQ2WeightedChartTransition.evaluate_eq_normalized φ i
      (opensInter (coordinateOpen φ) α) hi (X j)
      (isWeightedHomogeneous_X K geometricWeight j)
  rw [hx] at he
  exact he

end CycleQ2NativeCoordinateTuplePullback

#print axioms CycleQ2NativeCoordinateTuplePullback.tupleStable
#print axioms CycleQ2NativeCoordinateTuplePullback.coordinate_pull
