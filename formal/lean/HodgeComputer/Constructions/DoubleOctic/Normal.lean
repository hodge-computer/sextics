import HodgeComputer.Constructions.DoubleOctic.Coprime

/-!
# A homogeneous normal basis for the generic gradient ideal

We normalize the Fermat polynomial by 1/8, so its partials are the
seventh powers. Replace every factor xᵢ⁷ of a monomial by the i-th
partial of f. This linear substitution preserves both gradings and is
the identity at the Fermat point. It gives an isomorphism in each
bidegree as well as on the whole polynomial ring.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Normal

open MvPolynomial Module DoubleOctic.Labels DoubleOctic.Grading DoubleOctic.Presentation DoubleOctic.Directions
  DoubleOctic.Specializes DoubleOctic.Euler
noncomputable section

variable {K L : Type*} [Field K] [Field L]

theorem eight (i : Fin 4) : (8 : ℕ) • varWt i = octic := by
  fin_cases i <;> simp [varWt, wt, octic] <;> decide

theorem seven (i : Fin 4) : (7 : ℕ) • varWt i = octic - varWt i := by
  apply eq_sub_iff_add_eq.mpr
  exact (succ_nsmul _ _).symm.trans (eight i)

theorem total (a : Exp) : ∑ i, a i • varWt i = wt a := by
  simp [Fin.sum_univ_succ, varWt, wt, Prod.mk_add_mk, add_assoc]

/-- The same Fermat point up to an overall rational scaling. -/
def fermat (K : Type*) [Field K] : Poly K :=
  ∑ i : Fin 4, C (8⁻¹ : K) * X i ^ 8

theorem pure_fermat : Pure octic (fermat K) := by
  apply pure_sum
  intro i _
  rw [C_mul_X_pow_eq_monomial]
  have h := pure_monomial (Finsupp.single i 8) (8⁻¹ : K)
  rwa [wt_single, eight] at h

theorem fermat_partial [CharZero K] (i : Fin 4) :
    partialD K i (fermat K) = X i ^ 7 := by
  change pderiv i (∑ j : Fin 4, C (8⁻¹ : K) * X j ^ 8) = _
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, ← mul_assoc]
    have hu : C (8⁻¹ : K) * (↑(8 : ℕ) : Poly K) = 1 := by
      rw [← map_natCast (C (σ := Fin 4) (R := K)), ← map_mul]
      norm_num
    rw [hu, one_mul]
  · intro j _ h
    rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne h, mul_zero, mul_zero]

def factor (f : Poly K) (i : Fin 4) (n : ℕ) : Poly K :=
  X i ^ (n % 7) * (partialD K i f) ^ (n / 7)

/-- A polynomial word in the derivatives, with a reduced monomial in front. -/
def word (f : Poly K) (a : Exp) : Poly K := ∏ i, factor f i (a i)

def changeBasis (f : Poly K) : Poly K →ₗ[K] Poly K :=
  (basisMonomials (Fin 4) K).constr K (word f)

theorem change_monomial (f : Poly K) (a : Exp) (c : K) :
    changeBasis f (monomial a c) = c • word f a := by
  have h : monomial a c = c • basisMonomials (Fin 4) K a := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, changeBasis, Basis.constr_basis]

theorem factor_step (f : Poly K) (i : Fin 4) (n : ℕ) :
    factor f i (n + 7) = factor f i n * partialD K i f := by
  rw [factor, factor, Nat.add_mod_right, Nat.add_div_right _ (by decide), pow_succ, mul_assoc]

theorem word_step (f : Poly K) (a : Exp) (i : Fin 4) :
    word f (a + Finsupp.single i 7) = word f a * partialD K i f := by
  have e (j : Fin 4) : factor f j ((a + Finsupp.single i 7 : Exp) j) =
      factor f j (a j) * if j = i then partialD K j f else 1 := by
    by_cases h : j = i
    · subst j
      simp [factor_step]
    · simp [h]
  simp only [word, e, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

theorem change_step (f : Poly K) (p : Poly K) (i : Fin 4) :
    changeBasis f (p * X i ^ 7) = changeBasis f p * partialD K i f := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]
  | monomial a c =>
    rw [← monomial_add_single, change_monomial, change_monomial, word_step, smul_mul_assoc]

theorem factor_pure {f : Poly K} (hf : Pure octic f) (i : Fin 4) (n : ℕ) :
    Pure (n • varWt i) (factor f i n) := by
  have h := ((pure_X (K := K) i).pow (n%7)).mul ((hf.partialD i).pow (n/7))
  rwa [← seven i, smul_smul, ← add_smul, mul_comm (n / 7), Nat.mod_add_div] at h

theorem word_pure {f : Poly K} (hf : Pure octic f) (a : Exp) :
    Pure (wt a) (word f a) := by
  rw [← total a]
  exact pure_prod _ _ _ fun i => factor_pure hf i _

theorem change_pure {f p : Poly K} {g : Grade} (hf : Pure octic f) (hp : Pure g p) :
    Pure g (changeBasis f p) := by
  rw [p.as_sum, map_sum]
  apply pure_sum
  intro a ha
  rw [change_monomial, ← hp.of_mem ha]
  exact (word_pure hf a).smul _

theorem word_fermat [CharZero K] (a : Exp) : word (fermat K) a = monomial a 1 := by
  simp only [word, factor, fermat_partial, ← pow_mul, ← pow_add, Nat.mod_add_div,
    monomial_eq, map_one, one_mul, Finsupp.prod_pow]

theorem word_reduced (f : Poly K) (a : Exp) (h : ∀ i, a i < 7) : word f a = monomial a 1 := by
  simp [word, factor, Nat.mod_eq_of_lt (h _), Nat.div_eq_of_lt (h _), monomial_eq,
    Finsupp.prod_pow]

section Generic
variable [Algebra K L] [CharZero K] (t : Test K L) {f : Poly L}

omit [CharZero K] in
theorem poly_pow {p : Poly L} {q : Poly K} (h : t.Poly p q) (n : ℕ) : t.Poly (p ^ n) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    simpa only [map_one] using t.poly_fixed (1 : Poly K)
  | succ n ih => rw [pow_succ, pow_succ]; exact t.poly_mul ih h

omit [CharZero K] in
theorem specialize (h : t.Poly f (fermat K)) (a : Exp) :
    t.Poly (word f a) (word (fermat K) a) := by
  have hs (s : Finset (Fin 4)) : t.Poly (∏ i ∈ s, factor f i (a i))
      (∏ i ∈ s, factor (fermat K) i (a i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using t.poly_fixed (1 : Poly K)
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      apply t.poly_mul _ ih
      apply t.poly_mul _ (poly_pow t (t.poly_partial h i) _)
      apply poly_pow
      simpa using t.poly_fixed (X i)
  exact hs _

theorem independent (h : t.Poly f (fermat K)) : Function.Injective (changeBasis f) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have he (j : p.support) : t.Poly (word f j.val) (monomial j.val 1) := by
    rw [← word_fermat]
    exact specialize t h _
  have hc : ∑ j : p.support, p.coeff j.val • word f j.val = 0 := by
    rw [Finset.sum_coe_sort p.support (fun a => p.coeff a • word f a)]
    simp_rw [← change_monomial]
    rw [← map_sum, ← p.as_sum, hp]
  have hz := DoubleOctic.Coprime.distinct t (fun j : p.support => j.val) Subtype.val_injective
    (fun j => word f j.val) he (fun j => p.coeff j.val) hc
  ext a
  by_cases ha : a ∈ p.support
  · exact congrFun hz ⟨a, ha⟩
  · exact not_ne_iff.mp (mt mem_support_iff.mpr ha)

theorem homogeneous_preimage (h : t.Poly f (fermat K)) (hf : Pure octic f)
    {g : Grade} {p : Poly L} (hp : Pure g p) :
    ∃ q : Poly L, Pure g q ∧ changeBasis f q = p := by
  let S := piece L g
  let a : S →ₗ[L] S := (changeBasis f).restrict
    (fun _ hh => change_pure hf hh)
  have hi : Function.Injective a := fun _ _ e => Subtype.ext (independent t h
    (congrArg Subtype.val e))
  obtain ⟨q, hq⟩ := LinearMap.surjective_of_injective hi (⟨p, hp⟩ : S)
  exact ⟨q.val, q.property, congrArg Subtype.val hq⟩

theorem bijective (h : t.Poly f (fermat K)) (hf : Pure octic f) :
    Function.Bijective (changeBasis f) := by
  refine ⟨independent t h, fun p => ?_⟩
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    obtain ⟨q, _, hq⟩ := homogeneous_preimage t h hf (pure_monomial a c)
    exact ⟨q, hq⟩
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x+y, map_add _ _ _⟩

end Generic
end
end DoubleOctic.Normal
