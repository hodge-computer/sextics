import HodgeComputer.Constructions.CechDeRham.Core
import Proposal.NativeTwistCechAction
import Proposal.NativeOneCarrierPullback
import Proposal.NativePositiveEulerAction
import Proposal.NativeNegativeOneFormAction
import Proposal.NativeCanonicalTwoCech
import Proposal.NativeAllChartVolumeAction
import Proposal.NativeCanonicalTwoHOne
import Proposal.NativeFixedDeRham
import Proposal.CechColumnPullback

/-!
# The character of residue contraction under the cyclic action

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-! A scalar-twisted square on the original complexes induces the same
square on their original quotient cohomology. Prepared with OpenAI
ChatGPT assistance. -/
noncomputable section
namespace CycleQ2KComplexTwistedNaturality
open HodgeComputer.CechDeRham
universe u v
variable {K : Type u} [CommRing K] {C D : KComplex.{u,v} K}
  (a : KChainMap C C) (b : KChainMap D D) (f : KChainMap C D) (c : K)

/-- The scalar appears only in the actual cochain square. -/
theorem mapH (h : ∀ (n : ℤ) (x : C.obj n), b.f n (f.f n x) = c • f.f n (a.f n x))
    (n : ℤ) (x : C.H n) :
    b.mapH n (f.mapH n x) = c • f.mapH n (a.mapH n x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul]
    apply congrArg Submodule.Quotient.mk
    exact Subtype.ext (h n x.val)

end CycleQ2KComplexTwistedNaturality

end

/-!
## Opposite actual twist coefficients under the original cyclic pullback

The original twist multiplication cancels the opposite frame characters.
All products below are in the original projective section ring. The field
scalars are the original structural coefficients.
-/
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

end

/-!
## The actual positive normal-kernel action is dual to ordinary pullback

Opposite original twist coefficients pair in the original section ring.
Their coordinate characters cancel, and the actual ordinary conormal
presentation transports this identity to every relative one-form.
-/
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

end

/-!
## Actual residue contraction intertwines the original actions with character z²

The normal-kernel action is dual to the original ordinary one-form pullback.
The original oriented residue has character z² on every coordinate chart.
Interior naturality therefore proves the exact twisted square on every
ordered two-form cochain and on its original quotient cohomology.
-/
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

end

/-!
## Actual residue contraction intertwines the original actions with character z²

The normal-kernel action is dual to the original ordinary one-form pullback.
The original oriented residue has character z² on every coordinate chart.
Interior naturality therefore proves the exact twisted square on every
ordered two-form cochain and on its original quotient cohomology.
-/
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

end
