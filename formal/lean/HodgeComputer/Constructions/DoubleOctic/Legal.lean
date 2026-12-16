import HodgeComputer.Constructions.ResidueCalculus.HomogeneousCertificate
import HodgeComputer.Constructions.ResidueCalculus.Piola
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus
import Mathlib.RingTheory.Localization.AsSubring

/-!
# From a regular rational vector field to a sextic certificate

The local ring at a prime sextic is a subalgebra of the ambient
function field. Clear all components and the divergence quotient by
one denominator outside that prime, then apply the shared homogeneous
normalization theorem.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Legal

open MvPolynomial ResidueCalculus
noncomputable section

abbrev R := HodgeComputer.Sextic.Poly

variable {F A : R} (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

def away (hf : Prime F) : Submonoid R :=
  have : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  (Ideal.span {F}).primeCompl

theorem away_iff (hf : Prime F) (d : R) : d ∈ away hf ↔ ¬F ∣ d := by
  change d ∉ Ideal.span {F} ↔ _
  rw [Ideal.mem_span_singleton]

theorem good (hf : Prime F) : away hf ≤ nonZeroDivisors R := by
  intro d hd
  exact mem_nonZeroDivisors_iff_ne_zero.mpr fun he => (away_iff hf d).mp hd (by rw [he]; simp)

abbrev localRing (hf : Prime F) : Subalgebra R K :=
  Localization.subalgebra.ofField K (away hf) (good hf)

def dz (i : Fin 6) : Derivation ℤ K K := extendRingDerivation (integerPartial i (R := ℂ))

theorem dz_map (i : Fin 6) (p : R) :
    dz K i (algebraMap R K p) = algebraMap R K (pderiv i p) :=
  extendRingDerivation_apply (integerPartial i) p

theorem mixed (i j : Fin 6) : Function.Commute (dz K i) (dz K j) :=
  extendRingDerivation_commute _ _ (integerPartials_commute i j)

theorem regular (hf : Prime F) {x : K} (hx : x ∈ localRing K hf) (i : Fin 6) :
    dz K i x ∈ localRing K hf := by
  obtain ⟨a, d, hd, rfl⟩ := hx
  let S := localRing K hf
  have hi : (algebraMap R K d)⁻¹ ∈ S :=
    ⟨1, d, hd, by rw [map_one, one_mul]⟩
  rw [Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dz_map, dz_map]
  exact S.add_mem (S.mul_mem (S.algebraMap_mem _) (S.mul_mem (S.neg_mem (S.pow_mem hi _))
    (S.algebraMap_mem _))) (S.mul_mem hi (S.algebraMap_mem _))

variable {K}

theorem common (hf : Prime F) (v : Fin 6 → K) (r : K)
    (hv : ∀ i, v i ∈ localRing K hf) (hr : r ∈ localRing K hf) :
    ∃ (d : R) (n : Fin 6 → R) (q : R), ¬ F ∣ d ∧
      (∀ i, algebraMap R K (n i) = algebraMap R K d * v i) ∧
      algebraMap R K q = algebraMap R K d * r := by
  let S := localRing K hf
  let w : Option (Fin 6) → S := fun i => i.elim ⟨r, hr⟩ (fun j => ⟨v j, hv j⟩)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (away hf) w
  choose p hp using hd
  simp_rw [Algebra.smul_def] at hp
  refine ⟨d.val, fun i => p (some i), p none, (away_iff hf _).mp d.property, ?_, ?_⟩
  · intro i
    exact congrArg Subtype.val (hp (some i))
  · exact congrArg Subtype.val (hp none)

theorem clear_normal {v : Fin 6 → K} {d : R} {n : Fin 6 → R}
    (hc : ∀ i, algebraMap R K (n i) = algebraMap R K d * v i)
    (he : ∑ i, v i * dz K i (algebraMap R K F) = algebraMap R K A) :
    HodgeTestbed.directional F n = A*d := by
  rw [← polynomialDirectional_eq_directional]
  apply IsFractionRing.injective R K
  simp only [polynomialDirectional, map_sum, map_mul, hc, ← dz_map, mul_assoc,
    ← Finset.mul_sum, he]
  exact mul_comm _ _

theorem clear_div {v : Fin 6 → K} {d : R} {n : Fin 6 → R} {r : K} {q : R}
    (hc : ∀ i, algebraMap R K (n i) = algebraMap R K d * v i)
    (hq : algebraMap R K q = algebraMap R K d * r)
    (he : fieldDivergence (dz K) v = algebraMap R K F * r) :
    HodgeTestbed.divergenceNumerator d n = F * (d*q) := by
  let f := algebraMap R K
  have ht (i : Fin 6) :
      f d * f (pderiv i (n i)) - f (n i) * f (pderiv i d) = f d ^ 2 * dz K i (v i) := by
    unfold f
    rw [← dz_map, ← dz_map, hc, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [← polynomialDivNum_eq_divergenceNumerator]
  apply IsFractionRing.injective R K
  simp only [polynomialDivNum, polynomialDivergence, polynomialDirectional, map_mul, map_sub,
    map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  change (∑ i, (f d * f (pderiv i (n i)) - f (n i) * f (pderiv i d))) = _
  simp_rw [ht]
  unfold fieldDivergence at he
  rw [← Finset.mul_sum, he, hq]
  unfold f
  ring

/-- Normalized rational criterion in the local ring at the hypersurface. -/
theorem certificate (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 6) (hf : Prime F)
    (i : Fin 6) (hi : ¬ F ∣ pderiv i F)
    (v : Fin 6 → K) (r : K) (hv : ∀ j, v j ∈ localRing K hf) (hr : r ∈ localRing K hf)
    (h₁ : ∑ j, v j * dz K j (algebraMap R K F) = algebraMap R K A)
    (h₂ : fieldDivergence (dz K) v = algebraMap R K F * r) :
    HodgeComputer.HasCertificate F 1 A := by
  obtain ⟨d, n, q, hd, hc, hq⟩ := common hf v r hv hr
  exact hasCertificate_of_normalized F A d n (d*q) hF hA hf
    (hf.irreducible.isRelPrime_iff_not_dvd.mpr hd) (clear_normal hc h₁)
    (clear_div hc hq h₂) i hi

end
end DoubleOctic.Legal
