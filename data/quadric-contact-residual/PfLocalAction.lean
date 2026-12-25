import Proposal.PfProjection

/-!
# Signed permutations of a rational primitive

Transfer a divergence through a change of variables by extending the
polynomial chain rule over the fraction field. The vector components
carry the inverse Jacobian. This argument works for poles along any
equation fixed by the signed permutation.

Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent
open MvPolynomial DoubleOctic.Directions DoubleOctic.LocalCalculus
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra

variable {K : Type*} [Field K]

abbrev RatFunc (K : Type*) [Field K] := FractionRing (Poly K)

/-- Rational exactness in the spatial variables at pole four. -/
def Exact (f g : Poly K) : Prop :=
  ∃ w : Fin 6 → RatFunc K, (∑ i, spatial K (RatFunc K) i (w i)) =
    algebraMap (Poly K) (RatFunc K) g / (algebraMap (Poly K) (RatFunc K) f)^4

variable {f g p : Poly K}

theorem spatial_poly (i : Fin 6) (p : Poly K) :
    spatial K (RatFunc K) i (algebraMap (Poly K) (RatFunc K) p) =
      algebraMap (Poly K) (RatFunc K) (pderiv i p) :=
  extend_map (nonZeroDivisors (Poly K)) (RatFunc K) (partialD K i) p

private theorem spatial_const (i : Fin 6) (t : K) (x : RatFunc K) :
    spatial K (RatFunc K) i (algebraMap (Poly K) (RatFunc K) (C t) * x) =
      algebraMap (Poly K) (RatFunc K) (C t) * spatial K (RatFunc K) i x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [spatial_poly, pderiv_C, map_zero, mul_zero, add_zero]

theorem Exact.C_mul (hg : Exact f g) (t : K) : Exact f (C t * g) := by
  obtain ⟨w, hw⟩ := hg
  refine ⟨fun i => algebraMap (Poly K) (RatFunc K) (C t) * w i, ?_⟩
  simp only [spatial_const, ← Finset.mul_sum, hw, map_mul, mul_div_assoc]

theorem Exact.add (hg : Exact f g) (hp : Exact f p) : Exact f (g + p) := by
  obtain ⟨v, hv⟩ := hg
  obtain ⟨w, hw⟩ := hp
  refine ⟨fun i => v i + w i, ?_⟩
  simp only [map_add, Finset.sum_add_distrib, hv, hw, add_div]

theorem Exact.change (hg : Exact f g) (τ : Equiv.Perm (Fin 6)) (t : Fin 6 → K)
    (φ : Poly K →+* Poly K) (hφ : Function.Injective φ) (hf : φ f = f)
    (hder : ∀ i p, C (t i) * pderiv (τ i) (φ p) = φ (pderiv i p)) :
    Exact f (φ g) := by
  let F := RatFunc K
  let ι := algebraMap (Poly K) F
  have hi : Function.Injective (ι.comp φ) :=
    (IsFractionRing.injective _ F).comp hφ
  let Φ : F →+* F := IsFractionRing.lift hi
  have hΦ (p : Poly K) : Φ (ι p) = ι (φ p) := IsFractionRing.lift_algebraMap hi p
  have h (i : Fin 6) (x : F) :
      spatial K F (τ i) (ι (C (t i)) * Φ x) = Φ (spatial K F i x) := by
    rw [spatial_const]
    apply intertwine (nonZeroDivisors (Poly K)) Φ (spatial K F i)
      (ι (C (t i)) • spatial K F (τ i))
    intro y
    change ι (C (t i)) * spatial K F (τ i) (Φ (ι y)) = Φ (spatial K F i (ι y))
    rw [hΦ]
    unfold ι F
    rw [spatial_poly, spatial_poly, ← map_mul]
    exact (congrArg ι (hder i y)).trans (hΦ _).symm
  obtain ⟨w, hw⟩ := hg
  refine ⟨fun i => ι (C (t (τ.symm i))) * Φ (w (τ.symm i)), ?_⟩
  rw [← Equiv.sum_comp τ]
  simp only [Equiv.symm_apply_apply]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => h i (w i))) ?_
  rw [← map_sum]
  change Φ (∑ i, spatial K F i (w i)) = ι (φ g) / ι f ^ 4
  rw [hw, map_div₀, map_pow, hΦ g, hΦ f, hf]

theorem Exact.rename (hg : Exact f g) (τ : Equiv.Perm (Fin 6))
    (hf : MvPolynomial.rename τ f = f) : Exact f (MvPolynomial.rename τ g) := by
  apply hg.change τ (fun _ => 1) (MvPolynomial.rename τ).toRingHom
    (rename_injective _ τ.injective) hf
  intro i q
  rw [map_one, one_mul]
  exact pderiv_rename τ.injective i q

end
end PfaffianCurrent
