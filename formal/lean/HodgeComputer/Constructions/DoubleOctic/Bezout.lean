import HodgeComputer.Constructions.DoubleOctic.SeedRelation
import HodgeComputer.Constructions.DoubleOctic.Dimension
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# A base-field denominator in the ideal of the two presentation entries

A prime containing two relatively prime entries of a moving presentation
forces two strict transcendence drops. If the parameter field has at most
one degree of freedom, such a prime must meet the nonzero base polynomials.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Bezout

open Algebra DoubleOctic.Dimension DoubleOctic.SeedRelation DoubleOctic.Euler MvPolynomial
noncomputable section
universe u

theorem prime_below {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    (J : Ideal A) [J.IsPrime] {h : A} (hh : h ≠ 0) (hj : h ∈ J) :
    ∃ p, Prime p ∧ p ∣ h ∧ p ∈ J := by
  induction h using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hh rfl).elim
  | h₂ a ha => exact (Ideal.IsPrime.ne_top ‹J.IsPrime› (Ideal.eq_top_of_isUnit_mem _ hj ha)).elim
  | h₃ a p ha hp ih =>
    rcases Ideal.IsPrime.mem_or_mem ‹J.IsPrime› hj with h | h
    · exact ⟨p, hp, dvd_mul_right _ _, h⟩
    · obtain ⟨q, hq, hqa, hqj⟩ := ih ha h
      exact ⟨q, hq, dvd_mul_of_dvd_right hqa _, hqj⟩

theorem intermediate_prime {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    (J : Ideal A) [J.IsPrime] {b h : A} (hh : h ≠ 0) (hbh : IsRelPrime b h)
    (hb : b ∈ J) (hj : h ∈ J) : ∃ I : Ideal A, I.IsPrime ∧ I ≠ ⊥ ∧ I < J := by
  obtain ⟨p, hp, hph, hpj⟩ := prime_below J hh hj
  refine ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp,
    mt Ideal.span_singleton_eq_bot.mp hp.ne_zero, lt_of_le_not_ge ?_ ?_⟩
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpj)
  · intro he
    exact hp.not_isUnit (hbh (Ideal.mem_span_singleton.mp (he hb)) hph)

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

private theorem meets_base (hL : trdeg K L ≤ 1) (J : Ideal (Poly L)) [J.IsPrime]
    (hj : trdeg L (Poly L ⧸ J) ≤ 2) : ∃ p : Poly K, p ≠ 0 ∧
      MvPolynomial.map (algebraMap K L) p ∈ J := by
  by_contra! ht
  let i : Poly K →ₐ[K] (Poly L ⧸ J) := (Ideal.Quotient.mkₐ K J).comp
    (MvPolynomial.mapAlgHom (Algebra.ofId K L))
  have hi : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).mpr
    intro p hp
    by_contra hn
    exact ht p hn (Ideal.Quotient.eq_zero_iff_mem.mp hp)
  have hl : 4 ≤ trdeg K (Poly L ⧸ J) := by
    have h := trdeg_le_of_injective i hi
    simpa [Poly, MvPolynomial.trdeg_of_isDomain] using h
  have hu : trdeg K (Poly L ⧸ J) ≤ 1 + 2 := by
    rw [← trdeg_add_eq K L]
    exact add_le_add hL hj
  have he := hl.trans hu
  norm_num at he

/-- The pair (h,b) generates the unit ideal after inverting the
nonzero spatial polynomials over K. -/
theorem bezout (hL : trdeg K L ≤ 1) {b h : Poly L} (hh : h ≠ 0)
    (hbh : IsRelPrime b h) : Bezout K b h := by
  let M := (nonZeroDivisors (Poly K)).map (MvPolynomial.map (algebraMap K L))
  let I := Ideal.span ({h, b} : Set (Poly L))
  by_contra hn
  have hd : Disjoint (I : Set (Poly L)) (M : Set (Poly L)) := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx ⟨p, hp, rfl⟩
    exact hn ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, Ideal.mem_span_pair.mp hx⟩
  obtain ⟨J, hJ, hij, hdis⟩ := Ideal.exists_le_prime_disjoint I M hd
  obtain ⟨Q, hq, h₀, hlt⟩ := intermediate_prime J hh hbh
    (hij (Ideal.subset_span (by simp))) (hij (Ideal.subset_span (by simp)))
  obtain ⟨p, hp, hpj⟩ := meets_base hL J (four L Q J h₀ hlt)
  exact Set.disjoint_left.mp hdis hpj ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp, rfl⟩

end
end DoubleOctic.Bezout
