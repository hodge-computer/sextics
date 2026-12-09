import Proposal.NativeCanonicalPolynomialClass
import Proposal.NativeHomogeneousSectionLinear
import Proposal.NativeGlobalPolynomialSections

/-!
# A genuine polynomial surjection onto the actual two-form H¹ column

Homogeneous polynomial sections have their original structural-field
linearity. Actual global Laurent coordinates give their surjectivity.
The concrete positive normal map kills every original Jacobian product.
This module does not assert automorphism equivariance or a fixed-space bound.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeCanonicalPolynomialLinear
open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient equation)
open CycleQ2NativeCanonicalTwoCech (twoFormComplex)
open CycleQ2NativeHomogeneousSectionLinear (PolynomialSpace sectionLinear)
open CycleQ2NativeCanonicalPolynomialClass (fromGlobal fromGlobal_surjective polynomialClass)
open CycleQ2NativePositiveHomogeneousNormal (jacobianProduct_homogeneous)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- The original degree-six homogeneous polynomial maps to its actual
normal-boundary/contraction class in the ordinary two-form column. -/
def classMap : PolynomialSpace (K := K) 6 →ₗ[K] (twoFormComplex φ).H 1 :=
  (fromGlobal φ hg).comp (sectionLinear φ 6 ⊤)

@[simp] theorem classMap_apply (p : PolynomialSpace (K := K) 6) :
    classMap φ hg p = polynomialClass φ hg p.val p.property := rfl

theorem classMap_surjective (h : IsUnit (φ vertexCoefficient)) :
    Function.Surjective (classMap φ hg) := by
  intro x
  obtain ⟨s, hs⟩ := fromGlobal_surjective φ hg h x
  obtain ⟨p, hp, ep⟩ :=
    CycleQ2NativeGlobalTwistMonomials.homogeneousSection_surjective φ h 6 s
  refine ⟨⟨p,hp⟩, ?_⟩
  exact (congrArg (fromGlobal φ hg) ep).trans hs

theorem classMap_jacobianProduct (j : Fin 5) (P : MvPolynomial (Fin 5) K)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j)) :
    classMap φ hg ⟨P * pderiv j (equation φ),
      jacobianProduct_homogeneous φ j P hP⟩ = 0 :=
  CycleQ2NativeCanonicalPolynomialClass.polynomialClass_jacobianProduct φ hg j P hP

end CycleQ2NativeCanonicalPolynomialLinear

#print axioms CycleQ2NativeCanonicalPolynomialLinear.classMap_surjective
#print axioms CycleQ2NativeCanonicalPolynomialLinear.classMap_jacobianProduct
