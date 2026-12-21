import Proposal.PowerTwist
import HodgeComputer.Constructions.DoubleOctic.Pullback

/-!
# Divergences under constant linear substitutions

The two reflections and the final change of variables use the same
chain rule. The shared fraction-field theorem reduces the verification
to the images of coefficients and coordinates.
-/

namespace Power.Linear
open MvPolynomial DoubleOctic.Directions DoubleOctic.Pullback ResidueCalculus
  Power.Grading Power.Twist
noncomputable section

variable {K : Type} [Field K] (F : Type*) [Field F]
  [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

/-- Numerators with an ordinary rational primitive at a given pole. -/
def atPole (f : Poly K) (d : ℕ) : Submodule K (Poly K) where
  carrier := {g | ∃ w : Fin 6 → F, (∑ i, dx K F i (w i)) =
    algebraMap (Poly K) F g / (algebraMap (Poly K) F f)^d}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro g g' ⟨w, hw⟩ ⟨v, hv⟩
    exact ⟨w+v, by simp [Finset.sum_add_distrib, hw, hv, add_div]⟩
  smul_mem' := by
    rintro c g ⟨w, hw⟩
    refine ⟨fun i ↦ inc F c * w i, ?_⟩
    simp only [Derivation.leibniz, dx_inc, smul_eq_mul, mul_zero, add_zero, ← Finset.mul_sum, hw,
      smul_eq_C_mul, map_mul, mul_div_assoc]
    rfl

variable {F} {f g : Poly K} {d : ℕ}

theorem pull (φ : Poly K →ₐ[K] Poly K) (hinj : Function.Injective φ)
    (N : Fin 6 → Fin 6 → K)
    (hN : ∀ i k : Fin 6, (∑ j, C (N j i) * partialD K j (φ (X k))) = if k = i then 1 else 0)
    (hg : g ∈ atPole F f d) : φ g ∈ atPole F (φ f) d := by
  let A := algebraMap (Poly K) F
  have hi : Function.Injective (A.comp φ.toRingHom) :=
    (IsFractionRing.injective (Poly K) F).comp hinj
  let ψ : F →+* F := IsFractionRing.lift hi
  have hm (p : Poly K) : ψ (algebraMap (Poly K) F p) = algebraMap (Poly K) F (φ p) :=
    IsFractionRing.lift_algebraMap hi p
  let M := Matrix.of fun j i ↦ inc F (N j i)
  have hφ (c : K) : φ (C c) = C c := φ.commutes c
  have hd (i : Fin 6) : ∀ z : F, coords (dx K F) M i (ψ z) = ψ (dx K F i z) := by
    apply derivation_intertwines_quotient_fraction (RingHom.id (Poly K)) Function.surjective_id ψ
    · intro c
      simp only [RingHom.id_apply, hm, hφ, chain, dx_map, partialD_C, map_zero, mul_zero,
        Finset.sum_const_zero]
    intro k
    simp only [RingHom.id_apply, hm, chain, dx_map, partialD_X, M, Matrix.of_apply,
      inc, RingHom.comp_apply, ← map_mul, ← map_sum, hN, apply_ite, map_one, map_zero]
    split <;> simp_all only
  obtain ⟨w, hw⟩ := hg
  refine ⟨fun j ↦ ∑ i, inc F (N j i) * ψ (w i), ?_⟩
  have he (i : Fin 6) : (∑ j, inc F (N j i) * dx K F j (ψ (w i))) =
      ψ (dx K F i (w i)) := by
    simpa only [chain, M, Matrix.of_apply] using hd i (w i)
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, dx_inc, mul_zero, add_zero]
  rw [Finset.sum_comm]
  simp only [he, ← map_sum, hw, map_div₀, map_pow, hm]

def reflect (s : Fin 6 → K) : Poly K →ₐ[K] Poly K :=
  aeval fun i ↦ C (s i) * X i

@[simp] theorem reflect_X (s : Fin 6 → K) (i : Fin 6) :
    reflect s (X i) = C (s i) * X i := aeval_X _ i

@[simp] theorem reflect_C (s : Fin 6 → K) (c : K) :
    reflect s (C c) = C c := (reflect s).commutes c

theorem reflect_inj {s : Fin 6 → K} (hs : ∀ i, s i * s i = 1) :
    Function.Injective (reflect s) := by
  have he : (reflect s).comp (reflect s) = AlgHom.id K (Poly K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, reflect_X, map_mul, reflect_C, reflect_X, ← mul_assoc, ← map_mul,
      hs, map_one, one_mul, AlgHom.id_apply]
  exact Function.LeftInverse.injective (g := reflect s) (fun p ↦ DFunLike.congr_fun he p)

theorem reflection {s : Fin 6 → K} (hs : ∀ i, s i * s i = 1)
    (hg : g ∈ atPole F f d) : reflect s g ∈ atPole F (reflect s f) d := by
  refine pull _ (reflect_inj hs) (fun j i ↦ if j = i then s i else 0) ?_ hg
  intro i k
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases h : k = i
    · subst k
      simp [Derivation.leibniz, ← map_mul, hs]
    · simp [Derivation.leibniz, h]
  · intro j _ h
    simp [h]

theorem reflect_monomial (s : Fin 6 → K) (m : Exp) (c : K) :
    reflect s (monomial m c) = monomial m ((∏ i, s i ^ m i) * c) := by
  rw [reflect, aeval_monomial, monomial_eq]
  change C c * _ = _
  rw [Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow]
  ring

theorem reflect_coeff (s : Fin 6 → K) (p : Poly K) (m : Exp) :
    (reflect s p).coeff m = (∏ i, s i ^ m i) * p.coeff m := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum, Finset.sum_eq_single m]
  · simp [reflect_monomial]
  · intro n _ hn
    simp [reflect_monomial, coeff_monomial, hn]
  · intro hm
    simp [notMem_support_iff.mp hm]

def signAB (K : Type) [Field K] : Fin 6 → K := ![1, 1, 1, -1, -1, 1]
def signP (K : Type) [Field K] : Fin 6 → K := ![1, 1, 1, 1, 1, -1]

theorem coeff_AB (p : Poly K) (m : Exp) :
    (reflect (signAB K) p).coeff m =
      if (wt m).2.1 = 0 then p.coeff m else -p.coeff m := by
  rw [reflect_coeff]
  simp [Fin.prod_univ_succ, signAB, ← pow_add, wt]
  simp only [← Nat.cast_add, ZMod.natCast_eq_zero_iff, neg_one_pow_eq_ite, even_iff_two_dvd]
  split <;> simp

theorem coeff_P (p : Poly K) (m : Exp) :
    (reflect (signP K) p).coeff m =
      if (wt m).2.2 = 0 then p.coeff m else -p.coeff m := by
  rw [reflect_coeff]
  simp [Fin.prod_univ_succ, signP, wt]
  simp only [ZMod.natCast_eq_zero_iff, neg_one_pow_eq_ite, even_iff_two_dvd]
  split <;> simp

theorem fixed (hf : Pure (6, 0, 0) f) :
    reflect (signAB K) f = f ∧ reflect (signP K) f = f := by
  constructor
  · ext m
    by_cases h : wt m = (6, 0, 0)
    · simp [coeff_AB, h]
    · simp [coeff_AB, hf m h]
  · ext m
    by_cases h : wt m = (6, 0, 0)
    · simp [coeff_P, h]
    · simp [coeff_P, hf m h]

theorem total_degree (m : Exp) : (wt m).1 = Finsupp.degree m := by
  simp [wt, Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc]

theorem average [CharZero K] {n : ℕ} (hg : g.IsHomogeneous n) :
    cut (n, 1, 0) g =
      (4 : K)⁻¹ • ((g - reflect (signAB K) g) +
        reflect (signP K) (g - reflect (signAB K) g)) := by
  ext m
  rw [cut_coeff, coeff_smul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_P, coeff_sub, coeff_AB]
  by_cases ht : Finsupp.degree m = n
  · have hd := (total_degree m).trans (congrArg Nat.cast ht)
    have htwo : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    have he : wt m = ((n : ℤ), (wt m).2.1, (wt m).2.2) := by rw [← hd]
    have ha := htwo (wt m).2.1
    have hp := htwo (wt m).2.2
    rw [he]
    rcases ha with ha | ha <;> rcases hp with hp | hp <;>
      simp [ha, hp, smul_eq_mul]
    ring
  · simp [hg.coeff_eq_zero ht]

/-- Keep the odd-even component of a homogeneous numerator by the two reflections. -/
theorem cut_divergence [CharZero K] {n : ℕ} (hf : Pure (6, 0, 0) f)
    (hg : g.IsHomogeneous n) (w : Fin 6 → F)
    (hw : (∑ i, PowerData.spatial K F i (w i)) =
      algebraMap (Poly K) F g / (algebraMap (Poly K) F f)^d) :
    ∃ v : Fin 6 → F, (∑ i, PowerData.spatial K F i (v i)) =
      algebraMap (Poly K) F (cut (n, 1, 0) g) / (algebraMap (Poly K) F f)^d := by
  have hs : ∀ i, signAB K i * signAB K i = 1 := by intro i; fin_cases i <;> simp [signAB]
  have ht : ∀ i, signP K i * signP K i = 1 := by intro i; fin_cases i <;> simp [signP]
  have h₁ : g ∈ atPole F f d := ⟨w, hw⟩
  have h₂ := reflection hs h₁
  rw [(fixed hf).1] at h₂
  have h₃ := (atPole F f d).sub_mem h₁ h₂
  have h₄ := reflection ht h₃
  rw [(fixed hf).2] at h₄
  change cut (n, 1, 0) g ∈ atPole F f d
  rw [average hg]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ h₃ h₄)

end
end Power.Linear
