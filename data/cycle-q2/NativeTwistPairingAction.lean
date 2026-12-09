import Proposal.NativeTwistCechAction
import Proposal.NativeOneCarrierPullback

/-!
# Opposite actual twist coefficients under the original cyclic pullback

The original twist multiplication cancels the opposite frame characters.
All products below are in the original projective section ring. The field
scalars are the original structural coefficients.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeTwistPairingAction

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeThreefoldTwist (twist chartFrame product product_frame)
open CycleQ2NativeSixTwistAction (Face twistPull twistPull_frame twistPull_product)
open CycleQ2NativeTwistCechAction
open CycleQ2NativeOneCarrierPullback (gammaPullback)
open CycleQ2NativeStructureTraceAction (facePull)
open CycleQ2GenericOrbitAction (modelIso model_over coordinateScale coordinateScale_cube)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra
attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K) (z : K) (hz : z ^ 3 = 1)

theorem transported_opposite_frame (n : ℤ) (S : Finset (Fin 4))
    (i : Fin 4) (hi : i ∈ S) (W : (threefold φ).Opens) (e : W = Face φ S)
    (hW : W ≤ coordinateOpen φ i) (hτ : W ≤ (modelIso φ z hz).hom ⁻¹ᵁ W)
    (s : Γ(twist φ n,W)) (t : Γ(twist φ (-n),W)) :
    chartFrame φ n i W hW (transported φ z hz n S i hi W e s) *
        chartFrame φ (-n) i W hW (transported φ z hz (-n) S i hi W e t) =
      gammaPullback φ W (secPullback (model_over φ z hz) hτ)
        (chartFrame φ n i W hW s * chartFrame φ (-n) i W hW t) := by
  subst W
  change chartFrame φ n i (Face φ S) (Finset.inf_le hi) (twistPull φ z hz n S i hi s) *
      chartFrame φ (-n) i (Face φ S) (Finset.inf_le hi) (twistPull φ z hz (-n) S i hi t) =
    facePull φ z hz S (chartFrame φ n i (Face φ S) (Finset.inf_le hi) s *
      chartFrame φ (-n) i (Face φ S) (Finset.inf_le hi) t)
  have hf : chartFrame φ 0 i (Face φ S) (Finset.inf_le hi)
      (twistPull φ z hz 0 S i hi (product φ n (-n) 0 (add_neg_cancel n) (Face φ S) s t)) =
      facePull φ z hz S (chartFrame φ 0 i (Face φ S) (Finset.inf_le hi)
        (product φ n (-n) 0 (add_neg_cancel n) (Face φ S) s t)) := by
    simpa only [zpow_zero, Units.val_one, map_one, one_mul] using
      twistPull_frame φ z hz 0 S i hi (product φ n (-n) 0 (add_neg_cancel n) (Face φ S) s t)
  exact (product_frame φ n (-n) 0 (add_neg_cancel n) i (Face φ S) (Finset.inf_le hi)
    (twistPull φ z hz n S i hi s) (twistPull φ z hz (-n) S i hi t)).symm.trans
      ((congrArg (chartFrame φ 0 i (Face φ S) (Finset.inf_le hi))
        (twistPull_product φ z hz n (-n) 0 (add_neg_cancel n) S i hi s t).symm).trans
          (hf.trans (congrArg (facePull φ z hz S)
            (product_frame φ n (-n) 0 (add_neg_cancel n) i (Face φ S) (Finset.inf_le hi) s t))))

theorem tuple_opposite_frame (n : ℤ) {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (hτ : opensInter (coordinateOpen φ) α ≤
      (modelIso φ z hz).hom ⁻¹ᵁ opensInter (coordinateOpen φ) α)
    (s : Γ(twist φ n,opensInter (coordinateOpen φ) α))
    (t : Γ(twist φ (-n),opensInter (coordinateOpen φ) α)) :
    chartFrame φ n (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0) (tupleLinear φ z hz n α s) *
      chartFrame φ (-n) (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0) (tupleLinear φ z hz (-n) α t) =
      gammaPullback φ (opensInter (coordinateOpen φ) α) (secPullback (model_over φ z hz) hτ)
        (chartFrame φ n (α 0) (opensInter (coordinateOpen φ) α)
          (opensInter_le (coordinateOpen φ) α 0) s *
        chartFrame φ (-n) (α 0) (opensInter (coordinateOpen φ) α)
          (opensInter_le (coordinateOpen φ) α 0) t) :=
  transported_opposite_frame φ z hz n (tupleSet α) (α 0) (tupleSet_first α)
    (opensInter (coordinateOpen φ) α) (tupleOpen_eq_face φ α)
    (opensInter_le (coordinateOpen φ) α 0) hτ s t

/-- Direct and inverse coordinate characters cancel in the original
positive/negative coefficient product. -/
theorem tuple_weighted_opposite_frame (n : ℤ) (j : Fin 5) {q : ℕ}
    (α : Fin (q + 1) → Fin 4)
    (hτ : opensInter (coordinateOpen φ) α ≤
      (modelIso φ z hz).hom ⁻¹ᵁ opensInter (coordinateOpen φ) α)
    (s : Γ(twist φ n,opensInter (coordinateOpen φ) α))
    (t : Γ(twist φ (-n),opensInter (coordinateOpen φ) α)) :
    chartFrame φ n (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0) (coordinateScale z j ^ 2 • tupleLinear φ z hz n α s) *
      chartFrame φ (-n) (α 0) (opensInter (coordinateOpen φ) α)
        (opensInter_le (coordinateOpen φ) α 0) (coordinateScale z j • tupleLinear φ z hz (-n) α t) =
      gammaPullback φ (opensInter (coordinateOpen φ) α) (secPullback (model_over φ z hz) hτ)
        (chartFrame φ n (α 0) (opensInter (coordinateOpen φ) α)
          (opensInter_le (coordinateOpen φ) α 0) s *
        chartFrame φ (-n) (α 0) (opensInter (coordinateOpen φ) α)
          (opensInter_le (coordinateOpen φ) α 0) t) := by
  let W := opensInter (coordinateOpen φ) α
  have hf (k : ℤ) (c : K) (v : Γ(twist φ k,W)) :
      chartFrame φ k (α 0) W (opensInter_le (coordinateOpen φ) α 0) (c • v) =
        sectionCoefficients (toBase φ) W c *
          chartFrame φ k (α 0) W (opensInter_le (coordinateOpen φ) α 0) v :=
    (chartFrame φ k (α 0) W (opensInter_le (coordinateOpen φ) α 0)).map_smul
      (sectionCoefficients (toBase φ) W c) v
  rw [hf, hf]
  have hc : sectionCoefficients (toBase φ) W (coordinateScale z j ^ 2) *
      sectionCoefficients (toBase φ) W (coordinateScale z j) = 1 := by
    rw [← map_mul, ← pow_succ, coordinateScale_cube z hz, map_one]
  calc
    _ = (sectionCoefficients (toBase φ) W (coordinateScale z j ^ 2) *
        sectionCoefficients (toBase φ) W (coordinateScale z j)) *
        (chartFrame φ n (α 0) W (opensInter_le (coordinateOpen φ) α 0)
            (tupleLinear φ z hz n α s) *
          chartFrame φ (-n) (α 0) W (opensInter_le (coordinateOpen φ) α 0)
            (tupleLinear φ z hz (-n) α t)) := by ring
    _ = _ := by
      rw [hc, one_mul]
      exact tuple_opposite_frame φ z hz n α hτ s t

end CycleQ2NativeTwistPairingAction

#print axioms CycleQ2NativeTwistPairingAction.transported_opposite_frame
#print axioms CycleQ2NativeTwistPairingAction.tuple_weighted_opposite_frame
