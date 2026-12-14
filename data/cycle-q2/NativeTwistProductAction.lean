import Proposal.NativeTwistCechAction
import Proposal.GeometricHodgeCotangentEulerSheaf

/-!
# Original ordered actions on the two five-twist Euler rows

The action is assembled through the actual categorical product sections.
Positive components have the inverse homogeneous coordinate character;
negative components have its direct character. The arbitrary twisting
degree action already retains each chart denominator's character.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeTwistProductAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_app)
open CycleQ2SeedSectionSheafLimits
open CycleQ2NativeConormalCech
open CycleQ2NativeTwistCechAction
open CycleQ2GenericOrbitAction (coordinateScale)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] (φ : CoeffRing →+* K) (z : K) (hz : z ^ 3 = 1)

/-- The original product-section equivalence is linear for the structural K. -/
def productSectionLinearEquiv (M : Fin 5 → (threefold φ).Modules) (W : (threefold φ).Opens) :
    Γ(∏ᶜ M,W) ≃ₗ[K] (∀ j, Γ(M j,W)) where
  toAddEquiv := sectionProductEquiv M W
  map_smul' a s := by
    funext j
    change sectionProductEquiv M W (a • s) j = a • sectionProductEquiv M W s j
    rw [sectionProductEquiv_apply, sectionProductEquiv_apply]
    exact (moduleHomLinear φ (Pi.π M j) W).map_smul a s

@[simp] theorem productSectionLinearEquiv_apply
    (M : Fin 5 → (threefold φ).Modules) (W : (threefold φ).Opens)
    (s : Γ(∏ᶜ M,W)) (j : Fin 5) :
    productSectionLinearEquiv φ M W s j = (Pi.π M j).app W s :=
  sectionProductEquiv_apply M W s j

@[simp] theorem productSectionLinearEquiv_symm_apply
    (M : Fin 5 → (threefold φ).Modules) (W : (threefold φ).Opens)
    (s : ∀ j, Γ(M j,W)) (j : Fin 5) :
    (Pi.π M j).app W ((productSectionLinearEquiv φ M W).symm s) = s j :=
  sectionProductEquiv_symm_apply M W s j

abbrev pieces (d : Fin 5 → ℤ) := fun j => twist φ (d j)
abbrev raw (d : Fin 5 → ℤ) := ∏ᶜ pieces φ d

def productTupleLinear (d : Fin 5 → ℤ) (c : Fin 5 → K) {q : ℕ}
    (α : Fin (q + 1) → Fin 4) :
    Module.End K Γ(raw φ d,opensInter (coordinateOpen φ) α) :=
  let E := productSectionLinearEquiv φ (pieces φ d) (opensInter (coordinateOpen φ) α)
  E.symm.toLinearMap.comp
    ((LinearMap.pi fun j => (c j • tupleLinear φ z hz (d j) α).comp (LinearMap.proj j)).comp
      E.toLinearMap)

@[simp] theorem productTupleLinear_component (d : Fin 5 → ℤ) (c : Fin 5 → K) {q : ℕ}
    (α : Fin (q + 1) → Fin 4) (s : Γ(raw φ d,opensInter (coordinateOpen φ) α)) (j : Fin 5) :
    (Pi.π (pieces φ d) j).app (opensInter (coordinateOpen φ) α)
      (productTupleLinear φ z hz d c α s) =
    c j • tupleLinear φ z hz (d j) α
      ((Pi.π (pieces φ d) j).app (opensInter (coordinateOpen φ) α) s) := by
  change (Pi.π (pieces φ d) j).app _ ((productSectionLinearEquiv φ (pieces φ d) _).symm _) = _
  rw [productSectionLinearEquiv_symm_apply]
  change c j • tupleLinear φ z hz (d j) α
    (productSectionLinearEquiv φ (pieces φ d) _ s j) = _
  rw [productSectionLinearEquiv_apply]

theorem productTupleLinear_face (d : Fin 5 → ℤ) (c : Fin 5 → K) {q : ℕ}
    (α : Fin (q + 2) → Fin 4) (i : Fin (q + 2))
    (s : Γ(raw φ d,opensInter (coordinateOpen φ) (α ∘ i.succAbove))) :
    moduleRes (raw φ d) (opensInter_le_face (coordinateOpen φ) α i)
      (productTupleLinear φ z hz d c (α ∘ i.succAbove) s) =
    productTupleLinear φ z hz d c α
      (moduleRes (raw φ d) (opensInter_le_face (coordinateOpen φ) α i) s) := by
  apply (productSectionLinearEquiv φ (pieces φ d) (opensInter (coordinateOpen φ) α)).injective
  funext j
  rw [productSectionLinearEquiv_apply, productSectionLinearEquiv_apply,
    ← moduleRes_app, productTupleLinear_component, productTupleLinear_component,
    ← moduleRes_app]
  change moduleRestriction φ (twist φ (d j)) (opensInter_le_face (coordinateOpen φ) α i)
      (c j • tupleLinear φ z hz (d j) (α ∘ i.succAbove) _) = _
  rw [map_smul]
  exact congrArg (fun v => c j • v) (tupleLinear_face φ z hz (d j) α i _)

def productCochain (d : Fin 5 → ℤ) (c : Fin 5 → K) (q : ℕ) :
    Module.End K (moduleCochains φ (raw φ d) q) :=
  LinearMap.pi fun α => (productTupleLinear φ z hz d c α).comp (LinearMap.proj α)

theorem productCochain_comm (d : Fin 5 → ℤ) (c : Fin 5 → K) (q : ℕ)
    (s : moduleCochains φ (raw φ d) q) :
    moduleDiff φ (raw φ d) q (productCochain φ z hz d c q s) =
      productCochain φ z hz d c (q + 1) (moduleDiff φ (raw φ d) q s) := by
  funext α
  change (∑ i : Fin (q + 2), (-1 : ℤ)^i.val •
      moduleRes (raw φ d) (opensInter_le_face (coordinateOpen φ) α i)
        (productTupleLinear φ z hz d c (α ∘ i.succAbove) (s (α ∘ i.succAbove)))) =
    productTupleLinear φ z hz d c α
      (∑ i : Fin (q + 2), (-1 : ℤ)^i.val •
        moduleRes (raw φ d) (opensInter_le_face (coordinateOpen φ) α i)
          (s (α ∘ i.succAbove)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun v => (-1 : ℤ)^i.val • v)
    (productTupleLinear_face φ z hz d c α i (s (α ∘ i.succAbove)))

def productChain (d : Fin 5 → ℤ) (c : Fin 5 → K) :
    KChainMap (moduleComplex φ (raw φ d)) (moduleComplex φ (raw φ d)) :=
  CycleQ2KComplexOfNatChainMap.ofNat
    (moduleDiff φ (raw φ d)) (moduleDiff φ (raw φ d))
    ((moduleData φ (raw φ d)).faceDiff_comp_faceDiff (coordinateOpen φ) 0)
    ((moduleData φ (raw φ d)).faceDiff_comp_faceDiff (coordinateOpen φ) 0)
    (productCochain φ z hz d c) (fun q => LinearMap.ext (productCochain_comm φ z hz d c q))

/-- Actual positive Euler coefficients have inverse homogeneous characters. -/
def positiveRawChain :
    KChainMap (moduleComplex φ (CycleQ2HodgeEulerSheaf.raw φ))
      (moduleComplex φ (CycleQ2HodgeEulerSheaf.raw φ)) :=
  productChain φ z hz (fun j => (geometricWeight j : ℤ)) (fun j => coordinateScale z j ^ 2)

/-- Actual negative Euler coefficients have direct homogeneous characters. -/
def negativeRawChain :
    KChainMap (moduleComplex φ (CycleQ2HodgeCotangentEulerSheaf.raw φ))
      (moduleComplex φ (CycleQ2HodgeCotangentEulerSheaf.raw φ)) :=
  productChain φ z hz (fun j => -(geometricWeight j : ℤ)) (fun j => coordinateScale z j)

end CycleQ2NativeTwistProductAction

#print axioms CycleQ2NativeTwistProductAction.productTupleLinear_face
#print axioms CycleQ2NativeTwistProductAction.positiveRawChain
#print axioms CycleQ2NativeTwistProductAction.negativeRawChain
