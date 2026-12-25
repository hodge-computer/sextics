import Proposal.DelPezzo
import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Removing the auxiliary constants

Descend a primitive by normalized trace and specialize its coefficients only
after clearing the rational identity. The hypersurface and the source will be
constant in those parameters. Prepared with OpenAI Codex assistance.
-/
noncomputable section
namespace CyclicTriple.Directions
open MvPolynomial ResidueCalculus

abbrev Poly := HodgeComputer.Sextic.Poly
abbrev FieldOfFractions := FractionRing Poly

def partials (i : I) := extendRingDerivation (L := K) (integerPartial i (R := Aux))

theorem partials_map (i : I) (p : Base) :
    partials i (algebraMap Base K p) = algebraMap Base K (pderiv i p) :=
  extendRingDerivation_apply (L := K) (integerPartial i) p

theorem descend {L : Type} [Field L] [Algebra K L] [Module.Finite K L]
    (F A : K) (w : I → L)
    (hw : (algebraMap K L F)^2 *
      fieldDivergence (fun i => extendFiniteDerivation (partials i)) w = algebraMap K L A) :
    ∃ v : I → K, F^2 * fieldDivergence partials v = A := by
  refine ⟨fun i => Algebra.normalizedTrace K L (w i), ?_⟩
  have he : fieldDivergence partials (fun i => Algebra.normalizedTrace K L (w i)) =
      Algebra.normalizedTrace K L
        (fieldDivergence (fun i => extendFiniteDerivation (partials i)) w) := by
    unfold fieldDivergence
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (finiteNormalizedTrace_derivation _ _ (extendFiniteDerivation_apply _) _).symm
  rw [he, ← smul_eq_mul, ← map_smul, Algebra.smul_def, map_pow, hw,
    Algebra.normalizedTrace_algebraMap_apply_eq_self]

def cleared {R : Type} [CommRing R] (b : MvPolynomial I R) (N : I → MvPolynomial I R) :=
  ∑ i, (b * pderiv i (N i) - N i * pderiv i b)

theorem div_eq {R L : Type} [CommRing R] [Field L] (φ : MvPolynomial I R →+* L)
    (D : I → Derivation ℤ L L) (hD : ∀ i p, D i (φ p) = φ (pderiv i p))
    (b : MvPolynomial I R) (N : I → MvPolynomial I R) (v : I → L)
    (hv : ∀ i, φ (N i) = φ b * v i) :
    φ (cleared b N) = (φ b)^2 * fieldDivergence D v := by
  rw [cleared, map_sum, fieldDivergence, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_mul, map_mul, ← hD, ← hD, hv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem clear_aux (F A : Base) (v : I → K)
    (hv : (algebraMap Base K F)^2 * fieldDivergence partials v = algebraMap Base K A) :
    ∃ b : Base, ∃ N : I → Base, b ≠ 0 ∧ F^2 * cleared b N = b^2 * A := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Base) v
  choose N hN using hb
  refine ⟨b, N, mem_nonZeroDivisors_iff_ne_zero.mp b.property, ?_⟩
  apply IsFractionRing.injective Base K
  rw [map_mul, map_pow, div_eq _ partials partials_map _ _ v
    (fun i => (hN i).trans (Algebra.smul_def _ _)), mul_left_comm, hv, map_mul, map_pow]

theorem specialize (F A : Poly) (hF : F ≠ 0) (v : I → K)
    (hv : (algebraMap Base K (MvPolynomial.map C F))^2 *
        fieldDivergence partials v = algebraMap Base K (MvPolynomial.map C A)) :
    ∃ w : I → FieldOfFractions, fieldDivergence (DoubleOctic.Legal.dz FieldOfFractions) w =
      algebraMap Poly FieldOfFractions A / (algebraMap Poly FieldOfFractions F)^2 := by
  obtain ⟨b, N, hb, he⟩ := clear_aux _ _ _ hv
  obtain ⟨c, hc⟩ : ∃ c : I → ℂ, MvPolynomial.map (eval c) b ≠ 0 := by
    by_contra! h
    apply hb
    apply MvPolynomial.ext
    intro d
    apply MvPolynomial.funext
    intro c
    simpa [coeff_map] using congrArg (fun p : Poly => p.coeff d) (h c)
  let ψ : Base →+* Poly := MvPolynomial.map (eval c)
  have hconst (p : Poly) : ψ (MvPolynomial.map C p) = p := by
    have hh : (eval c).comp (C : ℂ →+* Aux) = RingHom.id ℂ := by
      apply RingHom.ext
      intro x
      simp
    simp [ψ, MvPolynomial.map_map, hh, MvPolynomial.map_id]
  have he' : F^2 * cleared (ψ b) (fun i => ψ (N i)) = (ψ b)^2 * A := by
    have ht := congrArg ψ he
    rw [map_mul, map_pow, map_mul, map_pow, hconst, hconst] at ht
    simpa only [cleared, ψ, map_sum, map_sub, map_mul, pderiv_map] using ht
  let ι := algebraMap Poly FieldOfFractions
  have nz (p : Poly) (hp : p ≠ 0) : ι p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Poly FieldOfFractions)).mpr hp
  have hd := nz (ψ b) hc
  let w := fun i => ι (ψ (N i)) / ι (ψ b)
  refine ⟨w, (eq_div_iff (pow_ne_zero 2 (nz F hF))).mpr ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  have ht := congrArg ι he'
  rw [map_mul, map_pow, div_eq _ _ (DoubleOctic.Legal.dz_map FieldOfFractions) _ _ w
    (fun i => (mul_div_cancel₀ _ hd).symm), map_mul, map_pow] at ht
  rw [← mul_assoc, mul_comm _ ((algebraMap Poly FieldOfFractions F)^2)]
  exact ht

end CyclicTriple.Directions
