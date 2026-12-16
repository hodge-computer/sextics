import HodgeComputer.Constructions.StrictCertificate.CoeffMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Specialization of certificates to a number field

Generate a rational algebra with the coefficients of the strict
certificate and the inverse of one nonzero denominator coefficient.
Any maximal ideal now specializes the equations, and Zariski's lemma
makes its residue field a finite extension of the rationals.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.SpecializeCoefficients

open MvPolynomial StrictCertificate.Axis StrictCertificate.CoeffMap

variable {F A : P ℚ} {j : ℕ} {D : P ℂ} {N : I → P ℂ}

theorem represent {B : Subalgebra ℚ ℂ} (p : P ℂ) (hp : ∀ c ∈ p.coeffs, c ∈ B) :
    ∃ q : Poly B, lift B.val q = p := by
  change p ∈ Set.range (MvPolynomial.map B.val.toRingHom)
  rw [mem_range_map_iff_coeffs_subset]
  exact fun c hc => ⟨⟨c, hp c hc⟩, rfl⟩

theorem choose_ring (h : System F A j D N) (hd : D ≠ 0) :
    ∃ B : Subalgebra ℚ ℂ, Algebra.FiniteType ℚ B ∧
      ∃ (E : Poly B) (M : I → Poly B) (a : I →₀ ℕ), System F A j E M ∧ IsUnit (E.coeff a) := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero hd
  let t := insert (D.coeff a)⁻¹ (D.coeffs ∪ Finset.univ.biUnion fun i => (N i).coeffs)
  let B := Algebra.adjoin ℚ (t : Set ℂ)
  have hmem (c : ℂ) (hc : c ∈ t) : c ∈ B := Algebra.subset_adjoin hc
  obtain ⟨E, hE⟩ := represent (B := B) D fun c hc => hmem c
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ hc))
  have repr (i : I) : ∃ q : Poly B, lift B.val q = N i :=
    represent _ fun c hc => hmem c (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩)))
  choose M hM using repr
  refine ⟨B, Algebra.FiniteType.adjoin_of_finite t.finite_toSet, E, M, a, ?_, ?_⟩
  · apply pull B.val Subtype.val_injective
    simp_rw [hE, hM]
    exact h
  · let r : B := ⟨(D.coeff a)⁻¹, hmem _ (Finset.mem_insert_self _ _)⟩
    have he : B.val (E.coeff a) = D.coeff a := by
      rw [← hE, lift, coeff_map]
      rfl
    refine isUnit_iff_exists_inv.mpr ⟨r, ?_⟩
    apply (show Function.Injective B.val from Subtype.val_injective)
    rw [map_mul, he, map_one]
    exact mul_inv_cancel₀ ha

theorem descend (h : StrictCertificate.Strict.Solution (extend ℂ F) (extend ℂ A))
    (step : ∀ (K : Type) [Field K] [Algebra ℚ K] [Module.Finite ℚ K],
      StrictCertificate.Strict.Solution (extend K F) (extend K A) → StrictCertificate.Strict.Solution F A) :
    StrictCertificate.Strict.Solution F A := by
  obtain ⟨j, D, N, hd, hD, hN, hn, hv⟩ := h
  have hs : System F A j D N := ⟨hd.zero, hD, hN, hn, hv⟩
  obtain ⟨B, hB, E, M, a, hsys, hu⟩ := choose_ring hs hd.ne
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let K := B ⧸ m
  let : Field K := Ideal.Quotient.field m
  let : Module.Finite ℚ K := finite_of_finite_type_of_isJacobsonRing ℚ K
  let f : B →ₐ[ℚ] K := Ideal.Quotient.mkₐ ℚ m
  apply step K
  refine solution (hsys.push f) ?_
  intro hz
  have he := congrArg (fun p : Poly K => p.coeff a) hz
  rw [lift, coeff_map] at he
  exact (hu.map f.toRingHom).ne_zero he

end StrictCertificate.SpecializeCoefficients
end
