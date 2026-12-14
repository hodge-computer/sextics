import Proposal.NativeTwistProductAction
import Proposal.NativeModuleKernelAction

/-!
# Actual positive Euler and normal action squares

The original homogeneous coordinate and derivative eigenidentities prove
that the weighted five-twist action commutes with the actual radial and
normal morphisms. The normal-kernel action is induced through the original
categorical inclusion on every ordered tuple.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativePositiveEulerAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen equation equation_homogeneous)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeEulerSheaf (pieces raw radialMap radialComponent normalMap normalComponent)
open CycleQ2NativeConormalCech
open CycleQ2NativeTwistCechAction
open CycleQ2NativeTwistProductAction
open CycleQ2GenericOrbitAction (coordinateScale coordinateScale_cube action_X action_partial)
open CycleQ2SeedSectionSheafLimits

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] (φ : CoeffRing →+* K) (z : K) (hz : z ^ 3 = 1)

abbrev positiveTuple {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Module.End K Γ(CycleQ2HodgeEulerSheaf.raw φ,opensInter (coordinateOpen φ) α) :=
  productTupleLinear φ z hz (fun j => (geometricWeight j : ℤ))
    (fun j => coordinateScale z j ^ 2) α

private def evaluateHom {M N : (threefold φ).Modules} (W : (threefold φ).Opens)
    (s : Γ(M,W)) : (M ⟶ N) →+ Γ(N,W) where
  toFun f := f.app W s
  map_zero' := rfl
  map_add' _ _ := rfl

theorem normal_app (W : (threefold φ).Opens) (s : Γ(CycleQ2HodgeEulerSheaf.raw φ,W)) :
    (normalMap φ).app W s = ∑ j : Fin 5,
      (normalComponent φ j).app W ((Pi.π (CycleQ2HodgeEulerSheaf.pieces φ) j).app W s) := by
  change evaluateHom φ W s (∑ j : Fin 5,
    Pi.π (CycleQ2HodgeEulerSheaf.pieces φ) j ≫ normalComponent φ j) = _
  rw [map_sum]
  rfl

theorem normalComponent_square (j : Fin 5) {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (s : Γ(twist φ (geometricWeight j),opensInter (coordinateOpen φ) α)) :
    tupleLinear φ z hz 6 α ((normalComponent φ j).app (opensInter (coordinateOpen φ) α) s) =
      coordinateScale z j ^ 2 • (normalComponent φ j).app (opensInter (coordinateOpen φ) α)
        (tupleLinear φ z hz (geometricWeight j) α s) :=
  tupleLinear_multiply_eigen φ z hz (6 - geometricWeight j)
    (pderiv j (equation φ))
    ((equation_homogeneous φ).pderiv (Nat.sub_add_cancel (by fin_cases j <;> decide)))
    (coordinateScale z j ^ 2) (action_partial φ z hz j)
    (geometricWeight j) 6 (by fin_cases j <;> decide) α s

/-- The actual normal map intertwines the five positive twists and O(6). -/
theorem normal_square {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (s : Γ(CycleQ2HodgeEulerSheaf.raw φ,opensInter (coordinateOpen φ) α)) :
    (normalMap φ).app (opensInter (coordinateOpen φ) α) (positiveTuple φ z hz α s) =
      tupleLinear φ z hz 6 α ((normalMap φ).app (opensInter (coordinateOpen φ) α) s) := by
  rw [normal_app, normal_app, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [productTupleLinear_component]
  change moduleHomLinear φ (normalComponent φ j) _
      (coordinateScale z j ^ 2 • tupleLinear φ z hz (geometricWeight j) α _) = _
  rw [map_smul]
  exact (normalComponent_square φ z hz j α _).symm

private theorem radialComponent_app (j : Fin 5) (W : (threefold φ).Opens)
    (s : Γ(twist φ 0,W)) :
    (radialComponent φ j).app W s = geometricWeight j •
      (CycleQ2HodgeThreefoldTwist.multiply φ (CycleQ2GeometricHodgeThreefold.coord φ j)
        (CycleQ2GeometricHodgeThreefold.coord_mem_grade φ j) 0 (geometricWeight j)
          (by simp)).app W s := by
  change evaluateHom φ W s (geometricWeight j • _) = _
  rw [map_nsmul]
  rfl

theorem radialComponent_eigen (j : Fin 5) {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (s : Γ(twist φ 0,opensInter (coordinateOpen φ) α)) :
    tupleLinear φ z hz (geometricWeight j) α
      ((radialComponent φ j).app (opensInter (coordinateOpen φ) α) s) =
      coordinateScale z j • (radialComponent φ j).app (opensInter (coordinateOpen φ) α)
        (tupleLinear φ z hz 0 α s) := by
  rw [radialComponent_app, map_nsmul, radialComponent_app]
  have h := tupleLinear_multiply_eigen φ z hz (geometricWeight j) (X j)
    (isWeightedHomogeneous_X K geometricWeight j) (coordinateScale z j) (action_X z j)
    0 (geometricWeight j) (by simp) α s
  exact (congrArg (fun v : Γ(twist φ (geometricWeight j),opensInter (coordinateOpen φ) α) =>
    geometricWeight j • v) h).trans (smul_comm _ _ _)

/-- The original radial image is stable under the actual positive action. -/
theorem radial_square {q : ℕ} (α : Fin (q + 1) → Fin 4)
    (s : Γ(twist φ 0,opensInter (coordinateOpen φ) α)) :
    positiveTuple φ z hz α ((radialMap φ).app (opensInter (coordinateOpen φ) α) s) =
      (radialMap φ).app (opensInter (coordinateOpen φ) α) (tupleLinear φ z hz 0 α s) := by
  apply (productSectionLinearEquiv φ (CycleQ2HodgeEulerSheaf.pieces φ)
    (opensInter (coordinateOpen φ) α)).injective
  funext j
  rw [productSectionLinearEquiv_apply, productSectionLinearEquiv_apply,
    productTupleLinear_component]
  change coordinateScale z j ^ 2 • tupleLinear φ z hz (geometricWeight j) α
      ((radialMap φ ≫ Pi.π (CycleQ2HodgeEulerSheaf.pieces φ) j).app _ s) =
    (radialMap φ ≫ Pi.π (CycleQ2HodgeEulerSheaf.pieces φ) j).app _ _
  rw [radialMap, Pi.lift_comp_π, radialComponent_eigen, smul_smul,
    ← pow_succ, coordinateScale_cube z hz, one_smul]

/-- The original normal kernel inherits the actual cyclic action. -/
def normalKernelChain :
    KChainMap (moduleComplex φ (kernel (normalMap φ))) (moduleComplex φ (kernel (normalMap φ))) :=
  CycleQ2NativeModuleKernelAction.kernelChain φ (normalMap φ)
    (fun α => positiveTuple φ z hz α) (fun α => tupleLinear φ z hz 6 α)
    (fun α s => normal_square φ z hz α s)
    (fun α j s => productTupleLinear_face φ z hz
      (fun j => (geometricWeight j : ℤ)) (fun j => coordinateScale z j ^ 2) α j s)

/-- The normal square on the original complexes, including their negative degrees. -/
theorem normal_chain_square :
    (moduleHomChain φ (normalMap φ)).comp (positiveRawChain φ z hz) =
      (twistChain φ z hz 6).comp (moduleHomChain φ (normalMap φ)) := by
  ext n s
  cases n with
  | ofNat q =>
    funext α
    exact normal_square φ z hz α (s α)
  | negSucc q => rfl

/-- The normal-kernel inclusion square uses the original sheaf inclusion. -/
theorem normal_inclusion_square :
    (moduleHomChain φ (kernel.ι (normalMap φ))).comp (normalKernelChain φ z hz) =
      (positiveRawChain φ z hz).comp (moduleHomChain φ (kernel.ι (normalMap φ))) := by
  ext n s
  cases n with
  | ofNat q =>
    funext α
    exact CycleQ2NativeModuleKernelAction.kernelLinear_inclusion φ (normalMap φ)
      (opensInter (coordinateOpen φ) α) (positiveTuple φ z hz α)
      (tupleLinear φ z hz 6 α) (fun s => normal_square φ z hz α s) (s α)
  | negSucc q => rfl

end CycleQ2NativePositiveEulerAction

#print axioms CycleQ2NativePositiveEulerAction.normal_square
#print axioms CycleQ2NativePositiveEulerAction.radial_square
#print axioms CycleQ2NativePositiveEulerAction.normalKernelChain
#print axioms CycleQ2NativePositiveEulerAction.normal_chain_square
#print axioms CycleQ2NativePositiveEulerAction.normal_inclusion_square
