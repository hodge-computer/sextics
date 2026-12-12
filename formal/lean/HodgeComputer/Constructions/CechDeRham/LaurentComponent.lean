import HodgeComputer.Constructions.CechDeRham.LaurentRational
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# A finite field of evaluation on the Laurent overlap

The generic fibre of a finite dominant map to the Laurent chart is a
nonzero finite algebra over the rational function field. A maximal ideal
of this fibre provides a finite field extension in which to evaluate both
chart restrictions. The overlap ring itself can have several components.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open scoped LaurentPolynomial TensorProduct nonZeroDivisors

namespace HodgeComputer.CechDeRham.IntegralTrace.LaurentRational

universe u

/-- A point of the generic fibre with finite residue field. -/
theorem exists_field_evaluation (k A F B : Type u) [Field k] [CommRing A] [Field F]
    [CommRing B] [Algebra k A] [Algebra k F] [Algebra k B] [Algebra A F] [Algebra A B]
    [IsScalarTower k A F] [IsScalarTower k A B] [Module.Flat A F] [Module.Finite A B]
    (hinj : Function.Injective (algebraMap A B)) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra k M) (_ : Algebra F M)
      (_ : IsScalarTower k F M) (_ : FiniteDimensional F M) (_ : Algebra B M)
      (_ : IsScalarTower k B M), ∀ x : A,
      algebraMap B M (algebraMap A B x) = algebraMap F M (algebraMap A F x) := by
  let T := F ⊗[A] B
  have : Nontrivial T :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left A F B hinj
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  let M := T ⧸ m
  let : Field M := Ideal.Quotient.field m
  let : Algebra k M := ((algebraMap F M).comp (algebraMap k F)).toAlgebra
  let i : B →ₐ[A] T := Algebra.TensorProduct.includeRight
  let : Algebra B M := ((Ideal.Quotient.mk m).comp i.toRingHom).toAlgebra
  have e (x : A) : algebraMap B M (algebraMap A B x) = algebraMap F M (algebraMap A F x) := by
    change Ideal.Quotient.mk m (i (algebraMap A B x)) = _
    rw [i.commutes, IsScalarTower.algebraMap_apply A F T]
    rfl
  refine ⟨M, inferInstance, inferInstance, inferInstance, ?_, inferInstance,
    inferInstance, ?_, e⟩
  · exact IsScalarTower.of_algebraMap_eq fun _ => rfl
  · apply IsScalarTower.of_algebraMap_eq
    intro y
    rw [IsScalarTower.algebraMap_apply k A B, e, ← IsScalarTower.algebraMap_apply k A F]
    rfl

/-- Evaluate a finite dominant Laurent algebra over a domain `D` inside a
finite extension of the rational functions over its fraction field `L`. -/
theorem exists_component_of_fractionRing (k D L B : Type u) [Field k] [CommRing D] [IsDomain D]
    [Field L] [Algebra k D] [Algebra k L] [Algebra D L] [IsScalarTower k D L]
    [IsFractionRing D L] [CommRing B] [Algebra k B] [Algebra D[T;T⁻¹] B]
    [IsScalarTower k D[T;T⁻¹] B] [Module.Finite D[T;T⁻¹] B]
    (hinj : Function.Injective (algebraMap D[T;T⁻¹] B)) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra k M) (_ : Algebra (RatFunc L) M)
      (_ : IsScalarTower k (RatFunc L) M) (_ : FiniteDimensional (RatFunc L) M)
      (_ : Algebra B M) (_ : IsScalarTower k B M), ∀ x : D[T;T⁻¹],
      algebraMap B M (algebraMap D[T;T⁻¹] B x) = algebraMap (RatFunc L) M (laurentMap D L x) := by
  let := laurentAlgebra D L
  have := laurentTower k D L
  have := laurentFraction D L
  have := IsLocalization.flat (RatFunc L) (D[T;T⁻¹])⁰
  exact exists_field_evaluation k D[T;T⁻¹] (RatFunc L) B hinj

/-- Any finite Laurent algebra with injective structure map admits an
evaluation compatible with the canonical `RatFunc L` action. -/
theorem exists_component (k L B : Type u) [Field k] [Field L] [Algebra k L]
    [CommRing B] [Algebra k B] [Algebra L[T;T⁻¹] B] [IsScalarTower k L[T;T⁻¹] B]
    [Module.Finite L[T;T⁻¹] B] (hinj : Function.Injective (algebraMap L[T;T⁻¹] B)) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra k M) (_ : Algebra (RatFunc L) M)
      (_ : IsScalarTower k (RatFunc L) M) (_ : FiniteDimensional (RatFunc L) M)
      (_ : Algebra B M) (_ : IsScalarTower k B M), ∀ x : L[T;T⁻¹],
      algebraMap B M (algebraMap L[T;T⁻¹] B x) = algebraMap (RatFunc L) M (laurentMap L L x) :=
  exists_component_of_fractionRing k L L B hinj

end HodgeComputer.CechDeRham.IntegralTrace.LaurentRational
