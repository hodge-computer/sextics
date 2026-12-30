import HodgeComputer.Constructions.EllipticPoints.Statements
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Field of definition of the moving data

A finite list of moving points and vector fields over an algebraic extension
is already defined over a finite intermediate field. The partial derivatives
restrict to this field by separability. No assumption of normality is needed.
-/

noncomputable section
namespace EllipticPoints

variable {I : Type} [Fintype I] {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]

/-- Transport the moving identity along a differential field embedding. -/
theorem Moving.map {d : I → Derivation ℚ k k} {f : k} (h : Moving d f)
    (φ : k →+* K) (D : I → Derivation ℚ K K)
    (hD : ∀ i x, D i (φ x) = φ (d i x)) : Moving D (φ f) := by
  obtain ⟨J, hJ, a, y, v, w, he, hy, hw, hf⟩ := h
  refine ⟨J, hJ, φ ∘ a, φ ∘ y, φ ∘ v, fun j => φ ∘ w j, ?_, ?_, ?_, ?_⟩
  · intro j
    simpa only [Function.comp_apply, map_add, map_one, map_pow] using congrArg φ (he j)
  · intro j
    exact fun h => hy j (φ.injective (h.trans (map_zero φ).symm))
  · intro j
    simpa only [Function.comp_apply, hD, map_sum, map_zero] using congrArg φ (hw j)
  · simp only [Function.comp_apply, hD, hf, map_add, map_sum, map_mul, map_div₀, map_ofNat]

variable [Algebra k K]

/-- Extend a base derivation to any finite intermediate field. -/
theorem finite_derivation (d : Derivation ℚ k k) (E : IntermediateField k K)
    [FiniteDimensional k E] :
    ∃ de : Derivation ℚ E E, ∀ x, de (algebraMap k E x) = algebraMap k E (d x) := by
  let : Differential k := ⟨d.restrictScalars ℤ⟩
  let δ : Derivation ℤ E E := Differential.deriv
  exact ⟨Derivation.mk' δ.toLinearMap.toAddMonoidHom.toRatLinearMap
    (fun a b => δ.leibniz a b), fun x => deriv_algebraMap x⟩

/-- Any two extensions of the same base derivative agree on a finite subfield. -/
theorem finite_compatible (d : Derivation ℚ k k) (D : Derivation ℚ K K)
    (hD : ∀ x, D (algebraMap k K x) = algebraMap k K (d x))
    (E : IntermediateField k K) [FiniteDimensional k E] (de : Derivation ℚ E E)
    (he : ∀ x, de (algebraMap k E x) = algebraMap k E (d x)) (x : E) :
    D (E.val x) = E.val (de x) := by
  let : Differential k := ⟨d.restrictScalars ℤ⟩
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  let : Differential E := ⟨de.restrictScalars ℤ⟩
  let : DifferentialAlgebra k K := ⟨hD⟩
  let : DifferentialAlgebra k E := ⟨he⟩
  exact (Differential.algHom_deriv' E.val E.val.injective x).symm

/-- A moving identity in an algebraic extension is equivalent to one over
a finite intermediate field equipped with extensions of the base derivations.
In particular this applies to an algebraic closure. -/
theorem moving_iff_finite [Algebra.IsAlgebraic k K]
    (d : I → Derivation ℚ k k) (D : I → Derivation ℚ K K)
    (hD : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x)) (f : k) :
    Moving D (algebraMap k K f) ↔
    ∃ (E : IntermediateField k K) (_ : FiniteDimensional k E) (de : I → Derivation ℚ E E),
      (∀ i x, de i (algebraMap k E x) = algebraMap k E (d i x)) ∧
      Moving de (algebraMap k E f) := by
  constructor
  · rintro ⟨J, hJ, a, y, v, w, he, hy, hw, hf⟩
    let S := Set.range a ∪ Set.range y ∪ Set.range v ∪ Set.range (Function.uncurry w)
    have hS : S.Finite :=
      (((Set.finite_range a).union (Set.finite_range y)).union
        (Set.finite_range v)).union (Set.finite_range _)
    have : Finite S := hS.to_subtype
    let E := IntermediateField.adjoin k S
    have hE : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
    choose de hd using fun i => finite_derivation (d i) E
    have compat (i : I) (x : E) : E.val.toRingHom (de i x) = D i (E.val x) :=
      (finite_compatible (d i) (D i) (hD i) E (de i) (hd i) x).symm
    have mem : S ⊆ E := IntermediateField.subset_adjoin k S
    let A (j : J) : E := ⟨a j, mem (.inl (.inl (.inl ⟨j, rfl⟩)))⟩
    let Y (j : J) : E := ⟨y j, mem (.inl (.inl (.inr ⟨j, rfl⟩)))⟩
    let V (i : I) : E := ⟨v i, mem (.inl (.inr ⟨i, rfl⟩))⟩
    let W (j : J) (i : I) : E := ⟨w j i, mem (.inr ⟨(j, i), rfl⟩)⟩
    refine ⟨E, hE, de, hd, J, hJ, A, Y, V, W, ?_, ?_, ?_, ?_⟩
    · intro j
      apply E.val.injective
      rw [map_pow, map_add, map_pow, map_one]
      exact he j
    · intro j hj
      exact hy j ((congrArg E.val hj).trans (map_zero E.val))
    · intro j
      apply E.val.injective
      simp only [map_sum, compat, map_zero]
      exact hw j
    · apply E.val.injective
      simp only [map_sum, map_add, map_div₀, map_mul, map_ofNat, compat]
      exact hf
  · rintro ⟨E, hE, de, he, hm⟩
    rw [← E.val.commutes f]
    exact hm.map E.val.toRingHom D (fun i => finite_compatible (d i) (D i) (hD i) E (de i) (he i))

end EllipticPoints
