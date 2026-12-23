import HodgeComputer.Constructions.EllipticPoints.FiniteData
import Mathlib.RingTheory.Derivation.Lie

/-!
# Lifting parameter derivatives through an algebraic extension

In characteristic zero every element belongs to a finite differential
subfield over the base. The derivatives on these subfields agree under
inclusions, so their union defines a derivative on the whole extension.
-/

noncomputable section
namespace EllipticPoints

open IntermediateField

variable {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]
  [Algebra k K] [Algebra.IsAlgebraic k K]

/-- Extension to any algebraic field, including the algebraic closure.
Differentiation of each element is computed in its simple subextension. -/
theorem extend_derivation (d : Derivation ℚ k k) :
    ∃ D : Derivation ℚ K K, ∀ x, D (algebraMap k K x) = algebraMap k K (d x) := by
  let : Differential k := ⟨d.restrictScalars ℤ⟩
  have : Algebra.IsIntegral k K := Algebra.IsAlgebraic.isIntegral
  let δ (x : K) : K := k⟮x⟯.val (Differential.deriv (AdjoinSimple.gen k x))
  have compat (E : IntermediateField k K) [FiniteDimensional k E] (x : E) :
      δ (E.val x) = E.val (Differential.deriv x) := by
    let ι : k⟮E.val x⟯ →ₐ[k] E := inclusion (adjoin_simple_le_iff.mpr x.property)
    exact congrArg E.val (Differential.algHom_deriv' ι ι.injective (AdjoinSimple.gen k (E.val x)))
  have laws (x y : K) :
      δ (x+y) = δ x + δ y ∧ δ (x*y) = x * δ y + y * δ x := by
    let E := k⟮x, y⟯
    let a : E := ⟨x, subset_adjoin k ({x, y} : Set K) (by simp)⟩
    let b : E := ⟨y, subset_adjoin k ({x, y} : Set K) (by simp)⟩
    change δ (E.val a + E.val b) = δ (E.val a) + δ (E.val b) ∧
      δ (E.val a * E.val b) = E.val a * δ (E.val b) + E.val b * δ (E.val a)
    rw [← map_add, ← map_mul, compat E, compat E a, compat E b, compat E]
    simp only [map_add, Differential.deriv.leibniz, smul_eq_mul, map_mul, and_self]
  let D : Derivation ℚ K K := Derivation.mk'
    (AddMonoidHom.mk' δ (fun x y => (laws x y).1)).toRatLinearMap
    (fun x y => (laws x y).2)
  refine ⟨D, fun x => ?_⟩
  let E : IntermediateField k K := ⊥
  change δ (E.val (algebraMap k E x)) = E.val (algebraMap k E (d x))
  rw [compat E, deriv_algebraMap]
  rfl

/-- Any two lifts are equal since their values on each simple subfield coincide. -/
theorem extend_derivation_unique (d : Derivation ℚ k k) (D E : Derivation ℚ K K)
    (hD : ∀ x, D (algebraMap k K x) = algebraMap k K (d x))
    (hE : ∀ x, E (algebraMap k K x) = algebraMap k K (d x)) : D = E := by
  apply Derivation.ext
  intro x
  have : FiniteDimensional k k⟮x⟯ :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  obtain ⟨δ, hδ⟩ := finite_derivation d k⟮x⟯
  let a := AdjoinSimple.gen k x
  exact (finite_compatible d D hD k⟮x⟯ δ hδ a).trans
    (finite_compatible d E hE k⟮x⟯ δ hδ a).symm

/-- Commuting partial derivatives stay commuting on the algebraic extension. -/
theorem extend_derivation_commute (d e : Derivation ℚ k k) (D E : Derivation ℚ K K)
    (hD : ∀ x, D (algebraMap k K x) = algebraMap k K (d x))
    (hE : ∀ x, E (algebraMap k K x) = algebraMap k K (e x))
    (h : Function.Commute d e) : Function.Commute D E := by
  have hzero : ⁅D, E⁆ = 0 := by
    apply extend_derivation_unique (0 : Derivation ℚ k k)
    · intro x
      simp only [Derivation.commutator_apply, hD, hE, h x, sub_self,
        zero_apply, map_zero]
    · intro x
      simp
  intro x
  exact sub_eq_zero.mp (DFunLike.congr_fun hzero x)

end EllipticPoints
