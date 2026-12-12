import Proposal.NativeCanonicalTopCech
import Proposal.NativeConstantGlobalSections

/-! # The original canonical residue generates the actual top-form H0
Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeTopFormGlobalSections

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2NativeCanonicalTopCech (topFormComplex cohomologyEquiv)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)

def canonicalClass : K →ₗ[K] (topFormComplex φ).H 0 :=
  (cohomologyEquiv φ hg 0).toLinearMap.comp
    (CycleQ2NativeConstantGlobalSections.constantClass φ)

theorem canonicalClass_surjective (h : IsUnit (φ vertexCoefficient)) :
    Function.Surjective (canonicalClass φ hg) :=
  (cohomologyEquiv φ hg 0).surjective.comp
    (CycleQ2NativeConstantGlobalSections.constantClass_surjective φ h)

end CycleQ2NativeTopFormGlobalSections
end
#print axioms CycleQ2NativeTopFormGlobalSections.canonicalClass_surjective
