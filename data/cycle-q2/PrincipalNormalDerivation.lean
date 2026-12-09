import Proposal.GeometricCartierNormalLift
import Mathlib.RingTheory.Smooth.Basic

/-!
# A normalized principal normal over an arbitrary coefficient ring

The quotient's formal smoothness splits the square-zero thickening.
The actual principal ideal coordinate then defines a derivation along
the quotient whose value on the original equation is one.

This is the base-ring generalization of the normalized normal used by
PrincipalSmoothAdjunction. Development elaboration and independent kernel replay are recorded separately from
full certificate verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2PrincipalNormalDerivation

open Module
open scoped TensorProduct
open CycleQ2GeometricCartierNormalLift (principalIdealEquiv)

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- A regular principal quotient, formally smooth over the coefficient
ring, has an actual normalized normal derivation. -/
theorem exists_normalized_derivation [Algebra.FormallySmooth k S]
    (f : R) (hf : IsSMulRegular R f)
    (hI : RingHom.ker (algebraMap R S) = Ideal.span {f})
    (hsurj : Function.Surjective (algebraMap R S)) :
    ∃ v : Derivation k R S, v f = 1 := by
  let I := RingHom.ker (algebraMap R S)
  have hmem : f ∈ I := by
    change f ∈ RingHom.ker (algebraMap R S)
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton f)
  let e : I := ⟨f, hmem⟩
  let E := principalIdealEquiv I f hf hI
  let c : I →ₗ[R] S := (Algebra.linearMap R S).comp E.symm.toLinearMap
  have hc : ∀ x y : I, c (x * y) = 0 := by
    intro x y
    change c ((x : R) • y) = 0
    rw [map_smul]
    rw [Algebra.smul_def]
    rw [x.property, zero_mul]
  let ν : I.Cotangent →ₗ[R] S := Ideal.Cotangent.lift c hc
  have he : E 1 = e := by
    apply Subtype.ext
    change 1 * f = f
    exact one_mul f
  have hν : ν (I.toCotangent e) = 1 := by
    change algebraMap R S (E.symm e) = 1
    rw [← he, LinearEquiv.symm_apply_apply, map_one]
  let q := IsScalarTower.toAlgHom k R S
  have hs : Function.Surjective q.kerSquareLift :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ hsurj
  have hz : RingHom.ker q.kerSquareLift.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  let s := Algebra.FormallySmooth.liftOfSurjective
    (AlgHom.id k S) q.kerSquareLift hs ⟨2, hz⟩
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := k) hsurj).symm
    ⟨s, Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _⟩
  let v : Derivation k R S :=
    (ν ∘ₗ l ∘ₗ TensorProduct.mk R S (KaehlerDifferential k R) 1).compDer
      (KaehlerDifferential.D k R)
  refine ⟨v, ?_⟩
  exact (congrArg ν (LinearMap.congr_fun hl (I.toCotangent e))).trans hν

end CycleQ2PrincipalNormalDerivation
end

#print axioms CycleQ2PrincipalNormalDerivation.exists_normalized_derivation
