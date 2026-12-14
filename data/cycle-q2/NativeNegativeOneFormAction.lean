import Proposal.NativeTwistProductAction
import Proposal.NativeModuleKernelAction
import Proposal.NativeTwistCechAction
import Proposal.NativeOneCarrierPullback

/-!
# The cyclic action on the Euler and conormal sequences

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The actual cyclic action on the negative Euler and conormal rows

The polynomial multiplication squares retain the original twist actions.
The coordinate and gradient characters give the two actual sheaf-map
squares, and the categorical kernel lifts the action to the original
ambient cotangent row.
-/
noncomputable section
namespace CycleQ2NativeNegativeEulerAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen equation equation_homogeneous)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2HodgeThreefoldTwist (twist multiply)
open CycleQ2HodgeCotangentEulerSheaf
open CycleQ2SeedSectionSheafLocal (moduleRes)
open CycleQ2NativeConormalCech
open CycleQ2NativeTwistCechAction
open CycleQ2NativeTwistProductAction (productTupleLinear productTupleLinear_component)
open CycleQ2GenericOrbitAction (coordinateScale coordinateScale_cube action_X action_partial)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] (φ : CoeffRing →+* K) (z : K) (hz : z ^ 3 = 1)

abbrev degrees (j : Fin 5) : ℤ := -(geometricWeight j : ℤ)

def rawTuple {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Module.End K Γ(raw φ,opensInter (coordinateOpen φ) α) :=
  productTupleLinear φ z hz degrees (coordinateScale z) α

@[simp] theorem rawTuple_component {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (s : Γ(raw φ,opensInter (coordinateOpen φ) α)) (j : Fin 5) :
    (Pi.π (pieces φ) j).app (opensInter (coordinateOpen φ) α) (rawTuple φ z hz α s) =
      coordinateScale z j • tupleLinear φ z hz (degrees j) α
        ((Pi.π (pieces φ) j).app (opensInter (coordinateOpen φ) α) s) :=
  productTupleLinear_component φ z hz degrees (coordinateScale z) α s j

private def evaluateHom {M N : (threefold φ).Modules}
    (W : (threefold φ).Opens) (s : Γ(M,W)) : (M ⟶ N) →+ Γ(N,W) where
  toFun f := f.app W s
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The original Euler component has the original homogeneous coordinate character. -/
theorem eulerComponent_square {q : ℕ} (α : Fin (q + 1) → Fin 4) (j : Fin 5)
    (s : Γ(pieces φ j,opensInter (coordinateOpen φ) α)) :
    tupleLinear φ z hz 0 α ((eulerComponent φ j).app (opensInter (coordinateOpen φ) α) s) =
      coordinateScale z j • (eulerComponent φ j).app (opensInter (coordinateOpen φ) α)
        (tupleLinear φ z hz (degrees j) α s) := by
  have ht := tupleLinear_multiply_eigen φ z hz (geometricWeight j) (X j)
    (isWeightedHomogeneous_X K geometricWeight j) (coordinateScale z j) (action_X z j)
    (degrees j) 0 (by simp [degrees]) α s
  have hm (v : Γ(pieces φ j,opensInter (coordinateOpen φ) α)) :
      (eulerComponent φ j).app (opensInter (coordinateOpen φ) α) v =
        geometricWeight j •
          (multiply φ (CycleQ2GeometricHodgeThreefold.coord φ j)
            (CycleQ2GeometricHodgeThreefold.coord_mem_grade φ j)
              (degrees j) 0 (by simp [degrees])).app (opensInter (coordinateOpen φ) α) v := by
    change evaluateHom φ (opensInter (coordinateOpen φ) α) v
      (geometricWeight j • _) = _
    exact map_nsmul (evaluateHom φ (opensInter (coordinateOpen φ) α) v) _ _
  rw [hm, hm, map_nsmul]
  exact (congrArg (fun v : Γ(twist φ 0,opensInter (coordinateOpen φ) α) =>
    geometricWeight j • v) ht).trans (smul_comm (geometricWeight j) (coordinateScale z j) _)

/-- Evaluation of the original sum defining the Euler map. -/
theorem euler_apply (W : (threefold φ).Opens) (s : Γ(raw φ,W)) :
    (eulerMap φ).app W s = ∑ j : Fin 5,
      (eulerComponent φ j).app W ((Pi.π (pieces φ) j).app W s) := by
  change evaluateHom φ W s (∑ j, Pi.π (pieces φ) j ≫ eulerComponent φ j) = _
  rw [map_sum]
  rfl

/-- The actual negative Euler square on each original ordered overlap. -/
theorem euler_square {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (s : Γ(raw φ,opensInter (coordinateOpen φ) α)) :
    moduleHomLinear φ (eulerMap φ) (opensInter (coordinateOpen φ) α)
      (rawTuple φ z hz α s) =
    tupleLinear φ z hz 0 α
      (moduleHomLinear φ (eulerMap φ) (opensInter (coordinateOpen φ) α) s) := by
  change (eulerMap φ).app _ (rawTuple φ z hz α s) =
    tupleLinear φ z hz 0 α ((eulerMap φ).app _ s)
  rw [euler_apply, euler_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [rawTuple_component]
  exact ((moduleHomLinear φ (eulerComponent φ j) (opensInter (coordinateOpen φ) α)).map_smul
    (coordinateScale z j) _).trans (eulerComponent_square φ z hz α j _).symm

theorem rawTuple_face {q : ℕ} (α : Fin (q + 2) → Fin 4) (j : Fin (q + 2))
    (s : Γ(raw φ,opensInter (coordinateOpen φ) (α ∘ j.succAbove))) :
    moduleRes (raw φ) (opensInter_le_face (coordinateOpen φ) α j)
      (rawTuple φ z hz (α ∘ j.succAbove) s) =
    rawTuple φ z hz α (moduleRes (raw φ) (opensInter_le_face (coordinateOpen φ) α j) s) :=
  CycleQ2NativeTwistProductAction.productTupleLinear_face φ z hz degrees (coordinateScale z) α j s

/-- The original categorical Euler kernel is invariant under this action. -/
def ambientTuple {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Module.End K Γ(ambient φ,opensInter (coordinateOpen φ) α) :=
  CycleQ2NativeModuleKernelAction.kernelTuple φ (eulerMap φ)
    (rawTuple φ z hz) (tupleLinear φ z hz 0) (euler_square φ z hz) α

@[simp] theorem ambientTuple_inclusion {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (s : Γ(ambient φ,opensInter (coordinateOpen φ) α)) :
    moduleHomLinear φ (kernel.ι (eulerMap φ)) (opensInter (coordinateOpen φ) α)
      (ambientTuple φ z hz α s) =
    rawTuple φ z hz α
      (moduleHomLinear φ (kernel.ι (eulerMap φ)) (opensInter (coordinateOpen φ) α) s) :=
  CycleQ2NativeModuleKernelAction.kernelLinear_inclusion φ (eulerMap φ) _ _ _ _ s

def ambientChain : KChainMap (moduleComplex φ (ambient φ)) (moduleComplex φ (ambient φ)) :=
  CycleQ2NativeModuleKernelAction.kernelChain φ (eulerMap φ)
    (rawTuple φ z hz) (tupleLinear φ z hz 0) (euler_square φ z hz) (rawTuple_face φ z hz)

/-- The actual sextic partial has inverse coordinate character. -/
theorem normalComponent_square {q : ℕ} (α : Fin (q + 1) → Fin 4) (j : Fin 5)
    (s : Γ(twist φ (-6),opensInter (coordinateOpen φ) α)) :
    tupleLinear φ z hz (degrees j) α
      ((normalComponent φ j).app (opensInter (coordinateOpen φ) α) s) =
      coordinateScale z j ^ 2 • (normalComponent φ j).app (opensInter (coordinateOpen φ) α)
        (tupleLinear φ z hz (-6) α s) := by
  exact tupleLinear_multiply_eigen φ z hz (6 - geometricWeight j) (pderiv j (equation φ))
    ((equation_homogeneous φ).pderiv (Nat.sub_add_cancel (by fin_cases j <;> decide)))
    (coordinateScale z j ^ 2) (action_partial φ z hz j) (-6) (degrees j)
    (by fin_cases j <;> decide) α s

/-- Direct and inverse coordinate characters cancel in the original normal map. -/
theorem normalRaw_square {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (s : Γ(twist φ (-6),opensInter (coordinateOpen φ) α)) :
    rawTuple φ z hz α ((normalRaw φ).app (opensInter (coordinateOpen φ) α) s) =
      (normalRaw φ).app (opensInter (coordinateOpen φ) α) (tupleLinear φ z hz (-6) α s) := by
  apply (CycleQ2SeedSectionSheafLimits.sectionProductEquiv (pieces φ)
    (opensInter (coordinateOpen φ) α)).injective
  funext j
  rw [CycleQ2SeedSectionSheafLimits.sectionProductEquiv_apply,
    CycleQ2SeedSectionSheafLimits.sectionProductEquiv_apply, rawTuple_component]
  have hn (v : Γ(twist φ (-6),opensInter (coordinateOpen φ) α)) :
      (Pi.π (pieces φ) j).app (opensInter (coordinateOpen φ) α)
        ((normalRaw φ).app (opensInter (coordinateOpen φ) α) v) =
      (normalComponent φ j).app (opensInter (coordinateOpen φ) α) v := by
    change (normalRaw φ ≫ Pi.π (pieces φ) j).app _ v = _
    rw [normalRaw, Pi.lift_comp_π]
  rw [hn, hn, normalComponent_square, smul_smul]
  have hcube : coordinateScale z j * coordinateScale z j ^ 2 = 1 := by
    rw [mul_comm, ← pow_succ, coordinateScale_cube z hz]
  rw [hcube, one_smul]

/-- The conormal map itself commutes with the original cyclic pullback. -/
theorem conormal_square {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (s : Γ(twist φ (-6),opensInter (coordinateOpen φ) α)) :
    ambientTuple φ z hz α ((conormalMap φ).app (opensInter (coordinateOpen φ) α) s) =
      (conormalMap φ).app (opensInter (coordinateOpen φ) α) (tupleLinear φ z hz (-6) α s) := by
  apply CycleQ2NativeModuleKernelAction.inclusion_injective φ (eulerMap φ) _
  rw [ambientTuple_inclusion]
  have hn (v : Γ(twist φ (-6),opensInter (coordinateOpen φ) α)) :
      moduleHomLinear φ (kernel.ι (eulerMap φ)) (opensInter (coordinateOpen φ) α)
        ((conormalMap φ).app (opensInter (coordinateOpen φ) α) v) =
      (normalRaw φ).app (opensInter (coordinateOpen φ) α) v := by
    change (conormalMap φ ≫ kernel.ι (eulerMap φ)).app _ v = _
    rw [conormalMap_ι]
  rw [hn, hn]
  exact normalRaw_square φ z hz α s

end CycleQ2NativeNegativeEulerAction

end

/-!
## Original section-ring pullback on every ordered coordinate overlap

The original cyclic scheme map preserves the open represented by each
ordered tuple. Its algebra pullback and the original Gamma carrier map
are exposed here for both Euler rows.
-/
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

end

/-!
## The original negative Euler action induces the actual one-form pullback

The coefficient action and the normalized coordinate differential carry
the same numerator/denominator character. Their exact formula proves the
square for the original ordinary one-form map. The original secToGamma
carrier equivalence then gives the square on shared de Rham sections.
-/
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

end
