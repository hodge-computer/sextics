import Proposal.NativeCanonicalTwoCech
import Proposal.NativePositiveNormalConnecting
import Proposal.KComplexExactSurjectivity

/-!
# Surjection onto the actual ordered ordinary two-form H¹

SOURCE-ONLY: elaboration and independent kernel replay are pending.

The original ordered O(0) row has H²=0 by its actual Laurent primitives.
The actual radial short exact sequence therefore makes ordinary contraction
surjective on H¹. Composing with the original positive normal connecting
map gives a surjection from the actual H⁰(O(6)) row to the shared ordinary
two-form H¹. The separate NativeGenericCanonicalTwoHOne module specializes
both geometric certificates to the original monic generic coefficient point.
No cohomological vanishing, comparison, equivariance, or literal-fiber
smoothness assumption is added.

This does not identify the source with the Jacobian quotient or prove an
automorphism character formula.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeCanonicalTwoHOne

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial gradient_span)
open CycleQ2NativeCanonicalTwoCech

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

include hg in
/-- The original affine gradient certificate, transported only by the
published normal-first coordinate permutation. -/
theorem normalGradient (i : Fin 4) :
    Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤ :=
  gradient_span φ i (hg i)

def contractionHOne : (normalComplex φ).H 1 →ₗ[K] (twoFormComplex φ).H 1 :=
  (toTwoChain φ (normalGradient φ hg)).mapH 1

variable (h : IsUnit (φ vertexCoefficient))

include h in
/-- The kernel cohomology vanishing is supplied by the original ordered
twist primitive theorem, rather than introduced as a new premise. -/
theorem contractionHOne_surjective : Function.Surjective (contractionHOne φ hg) := by
  letI : Subsingleton ((radialComplex φ).H ((1 : ℤ) + 1)) :=
    CycleQ2NativeTwistCechVanishing.hTwo φ h 0
  exact CycleQ2KComplexExactSurjectivity.mapH_surjective
    (radialChain φ) (toTwoChain φ (normalGradient φ hg))
    (radialChain_injective φ)
    (toTwoChain_surjective φ (normalGradient φ hg))
    (chain_exact φ (normalGradient φ hg)) 1

/-- The actual positive normal connecting map, followed by actual ordinary
residue contraction on the shared ordered two-form column. -/
def fromPositive : (CycleQ2NativePositiveNormalConnecting.positiveComplex φ).H 0 →ₗ[K]
    (twoFormComplex φ).H 1 :=
  (contractionHOne φ hg).comp
    (CycleQ2NativePositiveNormalConnecting.delta0 φ hg)

include h in
theorem fromPositive_surjective : Function.Surjective (fromPositive φ hg) :=
  (contractionHOne_surjective φ hg h).comp
    (CycleQ2NativePositiveNormalConnecting.delta0_surjective φ hg h)

/-- The original global normal-map image is killed before any polynomial
or Jacobian-quotient identification is made. -/
theorem fromPositive_normal_image
    (x : (CycleQ2NativePositiveNormalConnecting.rawComplex φ).H 0) :
    fromPositive φ hg
      ((CycleQ2NativePositiveNormalConnecting.normalChain φ).mapH 0 x) = 0 := by
  change contractionHOne φ hg
    (CycleQ2NativePositiveNormalConnecting.delta0 φ hg
      ((CycleQ2NativePositiveNormalConnecting.normalChain φ).mapH 0 x)) = 0
  rw [CycleQ2NativePositiveNormalConnecting.delta0_normal_image, map_zero]

end CycleQ2NativeCanonicalTwoHOne

#print axioms CycleQ2NativeCanonicalTwoHOne.contractionHOne_surjective
#print axioms CycleQ2NativeCanonicalTwoHOne.fromPositive_surjective
#print axioms CycleQ2NativeCanonicalTwoHOne.fromPositive_normal_image
