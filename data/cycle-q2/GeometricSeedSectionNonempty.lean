import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Proposal.GeometricSeedConeSection

/-!
# Nonemptiness of the seed curve by a graded degree comparison

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## A lower-degree class cannot be a multiple of a higher-degree class

This elementary graded-quotient argument uses nonnegative variable weights.
It does not assume that the quotient ring is a domain or that the multiplier
is homogeneous. In the seed application the two degrees are 10 and 14.

This module was checked against Lean 4.36.0.
Prepared for fqlx with OpenAI ChatGPT assistance, 15 November 2026.
-/

noncomputable section

namespace CycleQ2SectionDegreeGap

open MvPolynomial

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {R σ : Type*} [CommRing R]

/-- Every coefficient below the weight of a homogeneous factor vanishes. -/
theorem coeff_mul_eq_zero_below (w : σ → ℕ) (f p : MvPolynomial σ R)
    (m : ℕ) (hf : f.IsWeightedHomogeneous w m)
    (d : σ →₀ ℕ) (hd : Finsupp.weight w d < m) :
    (f * p).coeff d = 0 := by
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  by_cases ha : f.coeff ab.1 = 0
  · rw [ha, zero_mul]
  · have hweight := hf ha
    have he : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hadd : Finsupp.weight w ab.1 + Finsupp.weight w ab.2 =
        Finsupp.weight w d := by
      rw [← map_add, he]
    have hle : m ≤ Finsupp.weight w d := by
      rw [← hadd, hweight]
      exact Nat.le_add_right m _
    exact (not_le_of_gt hd hle).elim

/-- No nonnegative-degree multiplier can create a lower weighted component. -/
theorem component_mul_eq_zero_below (w : σ → ℕ) (f p : MvPolynomial σ R)
    (m n : ℕ) (hf : f.IsWeightedHomogeneous w m) (hn : n < m) :
    weightedHomogeneousComponent w n (f * p) = 0 := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_weightedHomogeneousComponent]
  change (if Finsupp.weight w d = n then (f * p).coeff d else 0) = 0
  by_cases hd : Finsupp.weight w d = n
  · rw [if_pos hd]
    exact coeff_mul_eq_zero_below w f p m hf d (by simpa only [hd] using hn)
  · rw [if_neg hd]

/-- In a homogeneous quotient, an equation `f*p = l` with `deg l < deg f`
forces the class of `l` to vanish. The multiplier is completely unrestricted. -/
theorem lower_class_zero_of_multiple (w : σ → ℕ)
    (I : Ideal (MvPolynomial σ R))
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule R w))
    (f p l : MvPolynomial σ R) (m n : ℕ)
    (hf : f.IsWeightedHomogeneous w m)
    (hl : l.IsWeightedHomogeneous w n) (hn : n < m)
    (h : Ideal.Quotient.mk I f * Ideal.Quotient.mk I p =
      Ideal.Quotient.mk I l) :
    Ideal.Quotient.mk I l = 0 := by
  have hmem : f * p - l ∈ I := Ideal.Quotient.eq.mp (by
    simpa only [map_mul] using h)
  have hc := weightedHomogeneousComponent_mem_of_mem R w hI hmem n
  rw [map_sub, component_mul_eq_zero_below w f p m n hf hn,
    weightedHomogeneousComponent_eq_self hl, zero_sub] at hc
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  simpa only [neg_neg] using I.neg_mem hc

end CycleQ2SectionDegreeGap

end

/-!
## Nonemptiness of the original specialized seed curve

This is the closed source-level assembly. It has no extra geometric,
regularity, nonunit, compatibility, or grading hypothesis. Assuming the
original specialized curve empty produces a global scalar p in the
unchanged seed ring. Its products with the degree-fourteen rows equal
the original degree-ten left generators. Homogeneous degree extraction
forces every one of those generators to vanish, contradicting the
value-one inverse in a nonzero actual chart.

This avoids asserting that an arbitrary inverse is character-homogeneous.
The only grading argument takes place in the original polynomial quotient.
No target polynomial, residue statement, or certificate is changed.

Prepared for fqlx with OpenAI ChatGPT assistance, 15 November 2026.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2SeedSectionNonempty

open MvPolynomial
open CycleQ2IncidenceNormalForm CycleQ2IncidenceEquations
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2GeometricIncidenceProj
  CycleQ2SegreTangentLocal CycleQ2SeedQuotientFiniteFree
  CycleQ2SegreFactorChartExact CycleQ2SeedFactorHomogeneous
  CycleQ2SeedSectionInverse CycleQ2SeedConeSection
  CycleQ2SpecializedProjectiveCurve

attribute [local instance] MvPolynomial.weightedGradedAlgebra

def seedIdeal : Ideal P :=
  equationsIdeal (smoothH Complex.I) (smoothF (57 : ℂ) Complex.I)

theorem seedIdeal_homogeneous :
    seedIdeal.IsHomogeneous (weightedHomogeneousSubmodule ℂ geometricWeight) := by
  apply Ideal.homogeneous_span
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact ⟨3, homogeneous_of_character (smoothH_homogeneous Complex.I)⟩
  · exact ⟨6, homogeneous_of_character (smoothF_homogeneous (57 : ℂ) Complex.I)⟩

theorem rowPolynomial_homogeneous (t : Fin 3 → ℂ) (a : Fin 3) :
    (rowPolynomial t a).IsWeightedHomogeneous geometricWeight 14 := by
  apply (weightedHomogeneousSubmodule ℂ geometricWeight 14).sum_mem
  intro j _
  exact (homogeneous_of_character (rawSeedMatrix_homogeneous (57 : ℂ) a j)).C_mul (t j)

theorem polynomialLeft_degree_ten (a : Fin 3) :
    (polynomialLeft (57 : ℂ) a).IsWeightedHomogeneous geometricWeight 10 :=
  homogeneous_of_character (polynomialLeft_homogeneous (57 : ℂ) a)

/-- The actual seed quotient is nonzero, using its existing rank-nine basis. -/
theorem seed_nontrivial : Nontrivial A := by
  let b := seedBasis ℂ (57 : ℂ) Complex.I
  exact ⟨b (0, 0), 0, b.ne_zero (0, 0)⟩

/-- The old coordinate localization is faithful, so it is nonzero as well. -/
theorem cone_nontrivial (s : Finset (Fin 3)) : Nontrivial (Chart s) := by
  letI := seed_nontrivial
  have h10 : (1 : Chart s) ≠ 0 := by
    intro h
    have hA : (1 : A) = 0 :=
      CycleQ2SeedCechGlobalGluing.localization_injective ℂ 57 Complex.I s
        (by simpa only [map_one, map_zero] using h)
    exact one_ne_zero hA
  exact ⟨1, 0, h10⟩

/-- The all-polynomial degree comparison rules out the global inverse
forced by emptiness, without any constraint on the degree of that inverse. -/
theorem no_empty_specializedCurve (t : Fin 3 → ℂ)
    [IsEmpty (specializedCurve seed t)] : False := by
  obtain ⟨p, hp⟩ := exists_global_inverse t
  obtain ⟨P0, hP0⟩ := Ideal.Quotient.mk_surjective p
  have hleft (a : Fin 3) : quotient (polynomialLeft (57 : ℂ) a) = 0 := by
    apply CycleQ2SectionDegreeGap.lower_class_zero_of_multiple
      geometricWeight seedIdeal seedIdeal_homogeneous
      (rowPolynomial t a) P0 (polynomialLeft (57 : ℂ) a) 14 10
      (rowPolynomial_homogeneous t a) (polynomialLeft_degree_ten a) (by decide)
    change quotient (rowPolynomial t a) * quotient P0 =
      quotient (polynomialLeft (57 : ℂ) a)
    have hP0' : quotient P0 = p := hP0
    rw [hP0']
    exact hp a
  let s : Finset (Fin 3) := {0}
  have hs : s.Nonempty := Finset.singleton_nonempty 0
  letI := cone_nontrivial s
  have hlocal (a : Fin 3) : (factorData s hs).left a = 0 := by
    rw [left_eq_polynomial, polynomialToCone_apply, hleft a, map_zero]
  have hideal : (factorData s hs).leftIdeal = ⊥ := by
    rw [CycleQ2SeedProjectiveImageTwist.Regrading.leftIdeal_eq_span]
    apply le_antisymm ?_ bot_le
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change (factorData s hs).left a = 0
    exact hlocal a
  have hz : (coneInverse t s hs : Chart s) = 0 := by
    simpa only [hideal, Submodule.mem_bot] using (coneInverse t s hs).property
  have hinverse : coneInverse t s hs = 0 := Subtype.ext hz
  have hone := coneInverse_spec t s hs
  rw [hinverse, map_zero] at hone
  exact zero_ne_one hone

/-- CLOSED SOURCE-LEVEL ENDPOINT: every original fixed complex vector has
nonempty zero locus on the original literal seed surface. -/
theorem seed_specializedCurve_nonempty (t : Fin 3 → ℂ) :
    Nonempty (specializedCurve (seedPoint (57 : ℂ) Complex.I) t) := by
  classical
  by_contra h
  letI : IsEmpty (specializedCurve seed t) := ⟨fun x => h ⟨x⟩⟩
  exact no_empty_specializedCurve t

end CycleQ2SeedSectionNonempty

end

end
