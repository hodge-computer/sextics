import Proposal.NativeCanonicalPolynomialAction
import Proposal.GenericFixedPolynomialImage

/-! The original geometric polynomial map bounds the literal fixed kernel
on the ordinary two-form complex, before public-cover carrier transport.
Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeFixedTwoColumnRaw
open AlgebraicGeometry CategoryTheory MvPolynomial Module
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2NativeCanonicalPolynomialLinear (classMap classMap_surjective classMap_jacobianProduct)
open CycleQ2NativeCanonicalPolynomialAction (classMap_pull)
open CycleQ2NativeCanonicalTwoAction (twoAction)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
    CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)
  (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1) (hz1 : z ≠ 1)

include hg hz1 in
/-- The actual polynomial image bounds its literal fixed kernel. -/
theorem finite_finrank_le (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1))) :
    Module.Finite K (CycleQ2OrderThreeTwistedCharacter.Fixed ((twoAction φ z hz h).mapH 1)) ∧
      Module.finrank K (CycleQ2OrderThreeTwistedCharacter.Fixed ((twoAction φ z hz h).mapH 1)) ≤ 33 := by
  exact CycleQ2GenericFixedPolynomialImage.finite_finrank_le z hz hz1
    ((twoAction φ z hz h).mapH 1) (classMap φ hg)
    (classMap_pull φ z hz hg h) φ hd (classMap_surjective φ hg h) (by
      intro j P hP
      have hw : (CycleQ2IncidenceNormalForm.fullGrading j).1 =
          CycleQ2GeometricIncidenceProj.geometricWeight j := by fin_cases j <;> rfl
      have hP' : P.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight
          (CycleQ2GeometricIncidenceProj.geometricWeight j) := by
        simpa only [hw] using CycleQ2GeometricIncidenceProj.homogeneous_of_character hP
      exact classMap_jacobianProduct φ hg j P hP')

end CycleQ2NativeFixedTwoColumnRaw

#print axioms CycleQ2NativeFixedTwoColumnRaw.finite_finrank_le
