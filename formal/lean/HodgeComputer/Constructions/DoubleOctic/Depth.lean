import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.LocalRing.Module

/-!
# Free kernels over a regular local ring

Each step in a resolution gains one regular parameter. When the parameters
generate the maximal ideal, the last kernel is free. This is the local
algebra input to the trace lemma. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Depth

open Function RingTheory.Sequence IsLocalRing

variable {R M F : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup F] [Module R F]

private theorem regular_prefix {s : List R} (h : IsWeaklyRegular M s) (i : ℕ) :
    IsWeaklyRegular M (s.take i) := by
  have e : IsWeaklyRegular M (s.take i ++ s.drop i) := by
    rw [List.take_append_drop]
    exact h
  exact ((isWeaklyRegular_append_iff M _ _).mp e).1

/-- The kernel stays embedded after quotienting by a sequence regular on
the target. -/
theorem kernel_injective (p : F →ₗ[R] M) (hp : Surjective p) {s : List R}
    (h : IsWeaklyRegular M s) :
    Injective (Submodule.mapQ _ _ _
      (Submodule.smul_top_le_comap_smul_top (Ideal.ofList s) (LinearMap.ker p).subtype)) := by
  have hzero : Exact (0 : F →ₗ[R] LinearMap.ker p) (LinearMap.ker p).subtype := by
    rw [LinearMap.exact_iff, Submodule.ker_subtype, LinearMap.range_zero]
  have he := map_first_exact_on_four_term_right_exact_of_isSMulRegular_last hzero
    (LinearMap.exact_subtype_ker_map p) hp h
  rw [LinearMap.exact_iff, Submodule.mapQ_zero, LinearMap.range_zero] at he
  exact LinearMap.ker_eq_bot.mp he

/-- A free presentation gains one parameter, for an arbitrary parameter list. -/
theorem kernel_regular [Module.Free R F] (p : F →ₗ[R] M) (hp : Surjective p)
    {s : List R} {r : R} (hs : IsWeaklyRegular R (s ++ [r]))
    (h : IsWeaklyRegular M s) : IsWeaklyRegular (LinearMap.ker p) (s ++ [r]) := by
  have hf : IsWeaklyRegular F (s ++ [r]) :=
    ((TensorProduct.lid R F).isWeaklyRegular_congr _).mp hs.isWeaklyRegular_rTensor
  constructor
  intro i hi
  have hx := hf.regular_mod_prev i hi
  have hle : i ≤ s.length := by simpa using hi
  rw [List.take_append_of_le_length hle] at hx ⊢
  exact IsSMulRegular.of_injective _ (kernel_injective p hp (regular_prefix h i)) hx

/-- Over a Noetherian local ring, regularity on all the generators of the
maximal ideal implies freeness. The induction changes the coefficient ring. -/
theorem free_of_parameters {s : List R} (h : IsWeaklyRegular M s) :
    ∀ [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M],
      Ideal.ofList s = maximalIdeal R → Module.Free R M := by
  refine IsWeaklyRegular.ndrecWithRing (motive := fun A _ V _ _ xs =>
    ∀ [IsLocalRing A] [IsNoetherianRing A] [Module.Finite A V],
      Ideal.ofList xs = maximalIdeal A → Module.Free A V) ?_ ?_ h
  · intro A _ V _ _ _ _ _ hs
    have hfield : IsField A := isField_iff_maximalIdeal_eq.mpr (by simpa using hs.symm)
    let := hfield.toField
    infer_instance
  · intro A _ V _ _ x xs hreg _ ih _ _ _ hs
    let I : Ideal A := Ideal.span {x}
    have he : I ⊔ Ideal.ofList xs = maximalIdeal A := by
      rwa [Ideal.ofList_cons] at hs
    have hle : I ≤ maximalIdeal A := le_sup_left.trans he.le
    have he' : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hle
    have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr he'
    have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have := isNoetherianRing_of_surjective A (A ⧸ I) (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
    have := Module.Finite.of_restrictScalars_finite A (A ⧸ I) (QuotSMulTop x V)
    have := Module.finitePresentation_of_finite A V
    apply (Module.free_quotSMulTop_iff_free A V _ hreg).mp
    · apply ih
      let π := Ideal.Quotient.mk I
      have hbot : Ideal.map π I = ⊥ := by rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      rw [← Ideal.map_ofList, ← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective,
        ← he, Ideal.map_sup, hbot, bot_sup_eq]
    · rw [ringJacobson_eq_maximalIdeal]
      exact (Ideal.span_singleton_le_iff_mem _).mp hle

end DoubleOctic.Depth
