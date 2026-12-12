import Proposal.CurveRegularPrimitive

/-!
# Injectivity of the differential on curve principal parts

Development elaboration and independent kernel replay are recorded separately
from full certificate verification.

Place CurveRegularPrimitive.lean at Proposal/CurveRegularPrimitive.lean when
adding these two files to the proposal import tree.

These are the actual quotients of the fraction field and its Kähler
differentials by the images of the original ring and its Kähler module.
Injectivity is proved from the universal-differential regular-primitive
theorems, not assumed.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2CurvePrincipalParts

open Algebra KaehlerDifferential
open CycleQ2DVRFractionOneForms

variable {k A F : Type} [Field k] [CommRing A] [Field F]
  [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F]

/-- The original regular functions inside their rational function field. -/
def regularFunctions : Submodule k F :=
  LinearMap.range (IsScalarTower.toAlgHom k A F).toLinearMap

/-- The image of the original universal one-forms in rational one-forms. -/
def regularForms : Submodule k Ω[F⁄k] :=
  LinearMap.range ((KaehlerDifferential.map k k A F).restrictScalars k)

private def differentialToQuotient :
    F →ₗ[k] (Ω[F⁄k] ⧸ regularForms (k := k) (A := A) (F := F)) :=
  (regularForms (k := k) (A := A) (F := F)).mkQ.comp (D k F).toLinearMap

private theorem regular_differential :
    regularFunctions (k := k) (A := A) (F := F) ≤
      LinearMap.ker (differentialToQuotient (k := k) (A := A) (F := F)) := by
  rintro z ⟨a, rfl⟩
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨D k A a, ?_⟩
  exact KaehlerDifferential.map_D k k A F a

/-- The universal differential on the actual function and form principal parts. -/
def differential :
    (F ⧸ regularFunctions (k := k) (A := A) (F := F)) →ₗ[k]
      (Ω[F⁄k] ⧸ regularForms (k := k) (A := A) (F := F)) :=
  (regularFunctions (k := k) (A := A) (F := F)).liftQ
    (differentialToQuotient (k := k) (A := A) (F := F))
    (regular_differential (k := k) (A := A) (F := F))

@[simp]
theorem differential_mk (z : F) :
    differential (k := k) (A := A) (F := F)
        ((regularFunctions (k := k) (A := A) (F := F)).mkQ z) =
      (regularForms (k := k) (A := A) (F := F)).mkQ (D k F z) := rfl

private theorem injective_of_regular_primitives
    (hprimitive : ∀ z : F,
      (∃ ω : Ω[A⁄k], D k F z = mapRegular ω) →
        ∃ a : A, z = algebraMap A F a) :
    Function.Injective (differential (k := k) (A := A) (F := F)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨z, rfl⟩ :=
    (regularFunctions (k := k) (A := A) (F := F)).mkQ_surjective x
  have hz : D k F z ∈ regularForms (k := k) (A := A) (F := F) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    exact hx
  obtain ⟨ω, hω⟩ := hz
  obtain ⟨a, ha⟩ := hprimitive z ⟨ω, hω.symm⟩
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨a, ha.symm⟩

section Local

variable [CharZero k] [IsDomain A] [IsDiscreteValuationRing A]
  [IsFractionRing A F] [Algebra.IsSeparable k (IsLocalRing.ResidueField A)]

/-- The degree-one local support obstruction on a smooth curve is zero:
a function principal part with zero derivative principal part vanishes. -/
theorem differential_injective_local (e : Ω[A⁄k] ≃ₗ[A] A) :
    Function.Injective (differential (k := k) (A := A) (F := F)) :=
  injective_of_regular_primitives
    (CycleQ2CurveRegularPrimitive.local_regular_of_differential_regular e)

end Local

section Affine

variable [CharZero k] [IsDedekindDomain A] [Algebra.FiniteType k A]
  [IsFractionRing A F]

/-- The same assertion holds on a normal affine curve, without a global
trivialization of its cotangent line. -/
theorem differential_injective_affine (hA : ¬ IsField A)
    (hrank : Module.finrank F Ω[F⁄k] = 1) :
    Function.Injective (differential (k := k) (A := A) (F := F)) :=
  injective_of_regular_primitives
    (CycleQ2CurveRegularPrimitive.affine_regular_of_differential_regular hA hrank)

end Affine

end CycleQ2CurvePrincipalParts

#print axioms CycleQ2CurvePrincipalParts.differential_injective_local
#print axioms CycleQ2CurvePrincipalParts.differential_injective_affine
