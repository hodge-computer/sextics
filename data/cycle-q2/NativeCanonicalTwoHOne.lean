import Proposal.KComplexShortExactConnecting
import Proposal.NativeCanonicalTwoCech
import Proposal.NativePositiveNormalConnecting

/-!
# Surjectivity onto the first cohomology of two-forms

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Surjectivity after a vanishing kernel cohomology group

Verification status and exact-source receipts are recorded in the checkpoint manifest.

A cocycle in the quotient has an actual cochain lift. Its derivative lies
in the original kernel complex; vanishing in the next cohomological degree
gives a primitive there. Subtracting that primitive corrects the lift to
an actual cocycle. This applies to the radial sequence after its native
section maps and exactness have been supplied.
-/

noncomputable section

namespace CycleQ2KComplexExactSurjectivity

open HodgeComputer.CechDeRham
open CycleQ2KComplexShortExactConnecting (composition_zero)

universe u v
variable {K : Type u} [CommRing K] {A B C : KComplex.{u,v} K}
    (i : KChainMap A B) (g : KChainMap B C)
    (hi : ∀ n, Function.Injective (i.f n))
    (hg : ∀ n, Function.Surjective (g.f n))
    (hexact : ∀ n, Function.Exact (i.f n) (g.f n))

include hi hg hexact in
/-- The original quotient map is surjective in cohomology when the next
cohomology group of its original kernel complex vanishes. -/
theorem mapH_surjective (n : ℤ) [Subsingleton (A.H (n + 1))] :
    Function.Surjective (g.mapH n) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : C.d n c.val = 0 := c.property
    obtain ⟨b, hb⟩ := hg n c.val
    have hgb : g.f (n + 1) (B.d n b) = 0 := by
      rw [← g.comm_apply n b, hb, hc]
    obtain ⟨a, ha⟩ := (hexact (n + 1) (B.d n b)).mp hgb
    have hda : A.d (n + 1) a = 0 := by
      apply hi (n + 1 + 1)
      rw [map_zero, ← i.comm_apply (n + 1) a, ha, B.d_d]
    have hclass : A.mkH (n + 1) a hda = 0 := Subsingleton.elim _ _
    obtain ⟨w, hw⟩ := (A.mem_boundaries_succ_iff n a).mp
      ((A.mkH_eq_zero_iff (n + 1) a hda).mp hclass)
    have hdb : B.d n (b - i.f n w) = 0 := by
      rw [map_sub, i.comm_apply n w, hw, ha, sub_self]
    have hgc : g.f n (b - i.f n w) = c.val := by
      rw [map_sub, composition_zero i g hexact, hb, sub_zero]
    refine ⟨B.mkH n (b - i.f n w) hdb, ?_⟩
    rw [KChainMap.mapH_mkH]
    change C.mkH n (g.f n (b - i.f n w)) _ = C.mkH n c.val hc
    apply congrArg (C.boundariesInCycles n).mkQ
    exact Subtype.ext hgc

end CycleQ2KComplexExactSurjectivity

end

/-!
## Surjection onto the actual ordered ordinary two-form H¹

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
-/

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

end
