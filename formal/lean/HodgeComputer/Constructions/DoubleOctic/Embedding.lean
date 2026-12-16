import HodgeComputer.Constructions.DoubleOctic.LocalVanish

/-!
# A regular rational function field on independent coordinates

Apply the differentiated relation test, then localize. The same lemma
will be applied first to the parameter and then to the four spatial
coordinates. Conjugacy of the derivations holds on the whole field.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Embedding

open DoubleOctic.Legal DoubleOctic.LocalVanish MvPolynomial ResidueCalculus DoubleOctic.LocalCalculus

noncomputable section

variable {F : R} {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {hf : Prime F} {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
  (B : Type*) [Field B] [Algebra (MvPolynomial ι k) B] [IsFractionRing (MvPolynomial ι k) B]

theorem regular_lift [CharZero k] (φ : k →+* K) (u : ι → K)
    (hφ : ∀ a, φ a ∈ localRing K hf) (hu : ∀ i, u i ∈ localRing K hf)
    (D : ι → Derivation ℤ K K)
    (hF : ∀ j, D j (algebraMap R K F) = 0)
    (hr : ∀ j z, z ∈ localRing K hf → D j z ∈ localRing K hf)
    (hc : ∀ j a, D j (φ a) = 0) (hx : ∀ j i, D j (u i) = if i = j then 1 else 0) :
    ∃ ψ : B →+* K, (∀ z, ψ z ∈ localRing K hf) ∧
      ∀ p, ψ (algebraMap (MvPolynomial ι k) B p) = eval₂Hom φ u p := by
  have ho := outside φ u hφ D hF hr hc hx
  have inj : Function.Injective (eval₂Hom φ u) := by
    rw [injective_iff_map_eq_zero]
    exact fun p hp => ho p (hp.symm ▸ vanish_zero hf)
  let ψ : B →+* K := IsFractionRing.lift inj
  have hp (p : MvPolynomial ι k) : ψ (algebraMap _ B p) = eval₂Hom φ u p :=
    IsFractionRing.lift_algebraMap inj p
  refine ⟨ψ, fun z => ?_, hp⟩
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) z
  rw [map_div₀, hp, hp, div_eq_mul_inv]
  exact (localRing K hf).mul_mem (eval_mem φ u hφ hu p)
    (inverse (eval_mem φ u hφ hu q)
      (fun h => mem_nonZeroDivisors_iff_ne_zero.mp hq (ho q h)))

variable {B} {φ : k →+* K} {u : ι → K} {ψ : B →+* K}
  (hp : ∀ p, ψ (algebraMap (MvPolynomial ι k) B p) = eval₂Hom φ u p)
  (D : Derivation ℤ K K) (hc : ∀ a, D (φ a) = 0)

include hp hc

omit [Algebra R K] [IsFractionRing R K] in
theorem fixed (hx : ∀ i, D (u i) = 0) (b : B) : D (ψ b) = 0 := by
  suffices h : D (ψ b) = ψ ((0 : Derivation ℤ B B) b) by simpa using h
  apply intertwine (nonZeroDivisors (MvPolynomial ι k))
  intro p
  rw [hp, derivation_eval₂_chain _ _ _ hc]
  simp [hx]

omit [Algebra R K] [IsFractionRing R K] in
theorem partial_rule (j : ι) (hx : ∀ i, D (u i) = if i = j then 1 else 0) (b : B) :
    D (ψ b) = ψ (extendRingDerivation (integerPartial (R := k) j) b) := by
  apply intertwine (nonZeroDivisors (MvPolynomial ι k))
  intro p
  have he : extendRingDerivation (integerPartial (R := k) j)
      (algebraMap (MvPolynomial ι k) B p) = algebraMap _ B (pderiv j p) :=
    extendRingDerivation_apply (integerPartial j) p
  rw [hp, derivation_eval₂_chain _ _ _ hc, he, hp]
  simp [hx]

end
end DoubleOctic.Embedding
