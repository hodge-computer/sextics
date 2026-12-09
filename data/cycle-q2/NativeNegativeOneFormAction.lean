import Proposal.NativeNegativeEulerAction
import Proposal.NativeCoordinateTuplePullback

/-!
# The original negative Euler action induces the actual one-form pullback

The coefficient action and the normalized coordinate differential carry
the same numerator/denominator character. Their exact formula proves the
square for the original ordinary one-form map. The original secToGamma
carrier equivalence then gives the square on shared de Rham sections.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeNegativeOneFormAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped KaehlerDifferential
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GenericOrbitAction (modelIso model_over coordinateScale)
open CycleQ2HodgeThreefoldTwist (twist chartFrame)
open CycleQ2HodgeCotangentEulerSheaf (ambient eulerMap pieces pieceMap coefficient)
open CycleQ2NativeRelativeCotangentFrames (coordinate nativeForm Form)
open CycleQ2ExactFrameThreeDeRham (onePullback onePullback_d)
open CycleQ2NativeTwistCechAction (transported tupleLinear tupleSet tupleSet_first tupleOpen_eq_face)
open CycleQ2NativeSixTwistAction (Face twistPull_frame)
open CycleQ2NativeNegativeEulerAction (ambientTuple ambientTuple_inclusion rawTuple_component)
open CycleQ2NativeCoordinateTuplePullback (tupleStable tuplePull tupleGamma coordinate_pull)
open CycleQ2NativeOneCarrierPullback (gammaPullback ordinaryToSharedOne_pullback)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra
attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K) (z : K) (hz : z ^ 3 = 1)

omit [CharZero K] in
/-- The arbitrary negative twist retains the denominator character in the
original chart frame, on the identical open after transport. -/
private theorem transported_negative_frame (n : ℕ) (S : Finset (Fin 4))
    (i : Fin 4) (hi : i ∈ S) (W : (threefold φ).Opens) (e : W = Face φ S)
    (hW : W ≤ coordinateOpen φ i) (hτW : W ≤ (modelIso φ z hz).hom ⁻¹ᵁ W)
    (s : Γ(twist φ (-(n : ℤ)),W)) :
    chartFrame φ (-(n : ℤ)) i W hW (transported φ z hz (-(n : ℤ)) S i hi W e s) =
      algebraMap K Γ(threefold φ,W) ((coordinateScale z i.castSucc ^ 2) ^ n) *
        gammaPullback φ W (secPullback (model_over φ z hz) hτW)
          (chartFrame φ (-(n : ℤ)) i W hW s) := by
  subst W
  have ht := twistPull_frame φ z hz (-(n : ℤ)) S i hi s
  simp only [zpow_neg, zpow_natCast] at ht
  exact ht

/-- Formula for the original tuple action, with no chosen replacement frame. -/
theorem tuple_negative_frame {q : ℕ} (α : Fin (q + 1) → Fin 4) (n : ℕ)
    (s : Γ(twist φ (-(n : ℤ)),opensInter (coordinateOpen φ) α)) :
    chartFrame φ (-(n : ℤ)) (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0) (tupleLinear φ z hz (-(n : ℤ)) α s) =
      algebraMap K Γ(threefold φ,opensInter (coordinateOpen φ) α)
        ((coordinateScale z (α 0).castSucc ^ 2) ^ n) *
          tupleGamma φ z hz α
            (chartFrame φ (-(n : ℤ)) (α 0) (opensInter (coordinateOpen φ) α)
              (opensInter_le (coordinateOpen φ) α 0) s) :=
  transported_negative_frame φ z hz n (tupleSet α) (α 0) (tupleSet_first α)
    (opensInter (coordinateOpen φ) α) (tupleOpen_eq_face φ α)
    (opensInter_le (coordinateOpen φ) α 0) (tupleStable φ z hz α) s

/-- The original ambient coefficient transforms by the normalized
coordinate character, before passage to any quotient or cohomology. -/
theorem coefficient_pull {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (a : Γ(ambient φ,opensInter (coordinateOpen φ) α)) (j : Fin 5) :
    coefficient φ (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0) (ambientTuple φ z hz α a) j =
      algebraMap K Γ(threefold φ,opensInter (coordinateOpen φ) α)
        (coordinateScale z j * (coordinateScale z (α 0).castSucc ^ 2) ^ geometricWeight j) *
          tupleGamma φ z hz α
            (coefficient φ (α 0) (opensInter (coordinateOpen φ) α)
              (opensInter_le (coordinateOpen φ) α 0) a j) := by
  have hincl := congrArg (fun s => (Pi.π (pieces φ) j).app (opensInter (coordinateOpen φ) α) s)
    (ambientTuple_inclusion φ z hz α a)
  have hpiece : (pieceMap φ j).app (opensInter (coordinateOpen φ) α) (ambientTuple φ z hz α a) =
      coordinateScale z j • tupleLinear φ z hz (-(geometricWeight j : ℤ)) α
        ((pieceMap φ j).app (opensInter (coordinateOpen φ) α) a) :=
    hincl.trans (rawTuple_component φ z hz α _ j)
  unfold coefficient
  rw [hpiece]
  change chartFrame φ (-(geometricWeight j : ℤ)) (α 0) _ _
      (algebraMap K Γ(threefold φ,opensInter (coordinateOpen φ) α) (coordinateScale z j) • _) = _
  rw [map_smul, tuple_negative_frame]
  change algebraMap K Γ(threefold φ,opensInter (coordinateOpen φ) α) (coordinateScale z j) *
      (algebraMap K Γ(threefold φ,opensInter (coordinateOpen φ) α)
        ((coordinateScale z (α 0).castSucc ^ 2) ^ geometricWeight j) * _) = _
  rw [← mul_assoc, ← map_mul]

/-- The original ordinary cotangent quotient map commutes with actual
pullback on every original ordered coordinate intersection. -/
theorem nativeForm_pull {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (a : Γ(ambient φ,opensInter (coordinateOpen φ) α)) :
    onePullback (tupleGamma φ z hz α)
        (nativeForm φ (α 0) (opensInter (coordinateOpen φ) α)
          (opensInter_le (coordinateOpen φ) α 0) a) =
      nativeForm φ (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0) (ambientTuple φ z hz α a) := by
  unfold nativeForm
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smulₛₗ, onePullback_d, coordinate_pull, coefficient_pull,
    Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  rw [smul_smul, mul_comm]
  rfl

/-- The same square on the original shared degree-one de Rham carrier. -/
theorem ordinaryToSharedOne_nativeForm_pull {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (a : Γ(ambient φ,opensInter (coordinateOpen φ) α)) :
    deRhamMap (tuplePull φ z hz α) 1
        (CycleQ2SharedNativeConormalFaces.ordinaryToSharedOne φ (opensInter (coordinateOpen φ) α)
          (nativeForm φ (α 0) (opensInter (coordinateOpen φ) α)
            (opensInter_le (coordinateOpen φ) α 0) a)) =
      CycleQ2SharedNativeConormalFaces.ordinaryToSharedOne φ (opensInter (coordinateOpen φ) α)
        (nativeForm φ (α 0) (opensInter (coordinateOpen φ) α)
          (opensInter_le (coordinateOpen φ) α 0) (ambientTuple φ z hz α a)) := by
  rw [ordinaryToSharedOne_pullback]
  exact congrArg (CycleQ2SharedNativeConormalFaces.ordinaryToSharedOne φ _)
    (nativeForm_pull φ z hz α a)

end CycleQ2NativeNegativeOneFormAction

#print axioms CycleQ2NativeNegativeOneFormAction.nativeForm_pull
#print axioms CycleQ2NativeNegativeOneFormAction.ordinaryToSharedOne_nativeForm_pull
