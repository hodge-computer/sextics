import Proposal.NativeCanonicalPolynomialAction
import Proposal.GenericFixedPolynomialImage

/-! The original geometric comparison and universal character frame bound
the actual fixed two-form column over any characteristic-zero field with
its original gradient and frame certificates. Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeFixedTwoColumnGeneric
open MvPolynomial Module
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)
open CycleQ2NativeCanonicalPolynomialLinear (classMap classMap_surjective classMap_jacobianProduct)
open CycleQ2NativeCanonicalPolynomialAction (classMap_pull)
open CycleQ2NativeCanonicalTwoAction (twoAction)
open CycleQ2NativeFixedDeRham (FixedColumn)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
    CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)
  (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1) (hz1 : z ≠ 1)

/-- Original gradient/frame certificates suffice for the actual fixed column. -/
theorem finite_finrank_le (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1))) :
    Module.Finite K (FixedColumn φ h z hz 2 1) ∧
      Module.finrank K (FixedColumn φ h z hz 2 1) ≤ 33 := by
  apply CycleQ2GenericFixedPolynomialImage.finite_finrank_le z hz hz1
    ((twoAction φ z hz h).mapH 1) (classMap φ hg)
    (classMap_pull φ z hz hg h) φ hd (classMap_surjective φ hg h)
  intro j P hP
  have hw : (CycleQ2IncidenceNormalForm.fullGrading j).1 =
      CycleQ2GeometricIncidenceProj.geometricWeight j := by fin_cases j <;> rfl
  have hP' : P.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight
      (CycleQ2GeometricIncidenceProj.geometricWeight j) := by
    simpa only [hw] using CycleQ2GeometricIncidenceProj.homogeneous_of_character hP
  exact classMap_jacobianProduct φ hg j P hP'

end CycleQ2NativeFixedTwoColumnGeneric

#print axioms CycleQ2NativeFixedTwoColumnGeneric.finite_finrank_le
