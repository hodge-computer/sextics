import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Operations

/-!
# Dropping transcendence degree by equations

Lift a transcendence basis through a surjection, then augment it by a
nonzero element of the kernel. Two independent cuts of four-space leave
transcendence degree at most two. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Dimension

open Algebra Cardinal MvPolynomial
noncomputable section

universe u
variable {L A B : Type u} [Field L] [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]

/-- If a family stays independent after specialization, adjoining a
nonzero element killed by specialization preserves independence. -/
theorem add_kernel [IsDomain A] (φ : A →ₐ[L] B) {ι : Type*} (x : ι → A)
    (hx : AlgebraicIndependent L (φ ∘ x)) (a : A) (ha : a ≠ 0) (hφ : φ a = 0) :
    AlgebraicIndependent L (fun i : Option ι => i.elim a x) := by
  have h := AlgebraicIndependent.of_comp φ hx
  apply (h.option_iff_transcendental a).mpr
  intro halg
  obtain ⟨r, hr, y, hy⟩ := halg.exists_ne_zero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  have he : φ (r : A) = 0 := by
    change (r : A) = a * y at hy
    rw [hy, map_mul, hφ, zero_mul]
  have hr' : (r : A) ∈ (aeval (R := L) x).range := by
    rw [← adjoin_range_eq_range_aeval]
    exact r.property
  obtain ⟨p, hp⟩ := hr'
  have hz : aeval (φ ∘ x) p = (0 : B) :=
    (comp_aeval_apply x φ p).symm.trans ((congrArg φ hp).trans he)
  have hp₀ := algebraicIndependent_iff_injective_aeval.mp hx (hz.trans (map_zero _).symm)
  exact hr (Subtype.ext (hp.symm.trans (hp₀ ▸ map_zero _)))

theorem drop_one [IsDomain A] [IsDomain B] (φ : A →ₐ[L] B)
    (hs : Function.Surjective φ) (a : A) (ha : a ≠ 0) (hφ : φ a = 0) :
    trdeg L B + 1 ≤ trdeg L A := by
  obtain ⟨s, h⟩ := exists_isTranscendenceBasis L B
  choose x hx using fun i : s => hs i.val
  have hh : AlgebraicIndependent L (φ ∘ x) := (show φ ∘ x = Subtype.val from funext hx).symm ▸ h.1
  have e := (add_kernel φ x hh a ha hφ).cardinalMk_le_trdeg
  rwa [Cardinal.mk_option, h.cardinalMk_eq_trdeg] at e

/-- Two strict inclusions of primes above the zero ideal. -/
theorem drop_two (L : Type u) [Field L] [Algebra L A] [IsDomain A]
    (I J : Ideal A) [I.IsPrime] [J.IsPrime] (hi : I ≠ ⊥) (hij : I < J) :
    trdeg L (A ⧸ J) + 1 + 1 ≤ trdeg L A := by
  obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  obtain ⟨b, hb, hb'⟩ := IsConcreteLE.exists_of_lt hij
  have h₁ := drop_one (Ideal.Quotient.mkₐ L I) (Ideal.Quotient.mkₐ_surjective L I)
    a ha₀ (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have hs : Function.Surjective (Ideal.Quotient.factorₐ L hij.le) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective L J x
    exact ⟨Ideal.Quotient.mk I y, rfl⟩
  have h₂ := drop_one _ hs (Ideal.Quotient.mk I b)
    (mt Ideal.Quotient.eq_zero_iff_mem.mp hb') (Ideal.Quotient.eq_zero_iff_mem.mpr hb)
  exact le_trans (add_le_add_left h₂ 1) h₁

private theorem bound {c : Cardinal.{u}} (h : c + 1 + 1 ≤ 4) : c ≤ 2 := by
  by_contra! hn
  have h₃ : 3 ≤ c := by
    have : (2 : ℕ) < c := hn
    convert Cardinal.natCast_add_one_le_iff.mpr this using 1
    norm_num
  have he : (3 : Cardinal.{u}) + 1 + 1 ≤ 4 :=
    (add_le_add_left (add_le_add_left h₃ 1) 1).trans h
  norm_num at he

theorem four (L : Type u) [Field L] (I J : Ideal (MvPolynomial (Fin 4) L))
    [I.IsPrime] [J.IsPrime] (hi : I ≠ ⊥) (hij : I < J) :
    trdeg L (MvPolynomial (Fin 4) L ⧸ J) ≤ 2 := by
  apply bound
  have h := drop_two L I J hi hij
  simpa [MvPolynomial.trdeg_of_isDomain] using h

end
end DoubleOctic.Dimension
