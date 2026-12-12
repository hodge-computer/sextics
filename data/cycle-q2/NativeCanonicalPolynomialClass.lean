import Proposal.NativeCanonicalTwoHOne
import Proposal.NativeModuleGlobalSections
import Proposal.NativePositiveHomogeneousNormal

/-!
# Original global polynomial sections in the two-form H¹ column

The actual global-section augmentation is composed with the actual positive
normal boundary and ordinary volume contraction. Original Jacobian products
vanish by their concrete homogeneous positive-normal lifts.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeCanonicalPolynomialClass

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold
  (threefold coordinateOpen vertexCoefficient equation quotient quotient_mem_grade)
open CycleQ2HodgeThreefoldTwist (twist homogeneousSection)
open CycleQ2HodgeEulerSheaf (raw normalMap)
open CycleQ2NativeCanonicalTwoCech (twoFormComplex)
open CycleQ2NativeModuleGlobalSections (globalClass globalClass_surjective globalClass_natural)
open CycleQ2NativePositiveHomogeneousNormal
  (homogeneousSlot normalMap_homogeneousSlot jacobianProduct_homogeneous)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- Actual global O(6) sections map to the actual ordered two-form H¹. -/
def fromGlobal : Γ(twist φ 6,⊤) →ₗ[K] (twoFormComplex φ).H 1 :=
  (CycleQ2NativeCanonicalTwoHOne.fromPositive φ hg).comp
    (globalClass φ (twist φ 6))

theorem fromGlobal_surjective (h : IsUnit (φ vertexCoefficient)) :
    Function.Surjective (fromGlobal φ hg) :=
  (CycleQ2NativeCanonicalTwoHOne.fromPositive_surjective φ hg h).comp
    (globalClass_surjective φ (twist φ 6)
      (CycleQ2GeometricHodgeThreefold.coordinateOpens_cover φ h))

theorem fromGlobal_normal_image (s : Γ(raw φ,⊤)) :
    fromGlobal φ hg ((normalMap φ).app ⊤ s) = 0 := by
  exact (congrArg (CycleQ2NativeCanonicalTwoHOne.fromPositive φ hg)
    (globalClass_natural φ (raw φ) (normalMap φ) s).symm).trans
      (CycleQ2NativeCanonicalTwoHOne.fromPositive_normal_image φ hg
        (globalClass φ (raw φ) s))

/-- The class of the exact original degree-six homogeneous polynomial. -/
def polynomialClass (p : MvPolynomial (Fin 5) K)
    (hp : p.IsWeightedHomogeneous geometricWeight 6) : (twoFormComplex φ).H 1 :=
  fromGlobal φ hg (homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) ⊤)

/-- Every original gradient product has its concrete normal lift and hence
vanishes under this actual geometric class map. -/
theorem polynomialClass_jacobianProduct (j : Fin 5) (P : MvPolynomial (Fin 5) K)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j)) :
    polynomialClass φ hg (P * pderiv j (equation φ))
      (jacobianProduct_homogeneous φ j P hP) = 0 := by
  exact (congrArg (fromGlobal φ hg)
    (normalMap_homogeneousSlot φ ⊤ j P hP).symm).trans
      (fromGlobal_normal_image φ hg (homogeneousSlot φ ⊤ j P hP))

end CycleQ2NativeCanonicalPolynomialClass

#print axioms CycleQ2NativeCanonicalPolynomialClass.fromGlobal_surjective
#print axioms CycleQ2NativeCanonicalPolynomialClass.polynomialClass_jacobianProduct
