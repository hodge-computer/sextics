import Proposal.NativeTwistProductAction
import Proposal.NativeModuleKernelAction

/-!
# The actual cyclic action on the negative Euler and conormal rows

The polynomial multiplication squares retain the original twist actions.
The coordinate and gradient characters give the two actual sheaf-map
squares, and the categorical kernel lifts the action to the original
ambient cotangent row.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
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

#print axioms CycleQ2NativeNegativeEulerAction.euler_square
#print axioms CycleQ2NativeNegativeEulerAction.ambientChain
#print axioms CycleQ2NativeNegativeEulerAction.conormal_square
