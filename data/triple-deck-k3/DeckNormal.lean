import Proposal.DeckGrading
import HodgeComputer.Constructions.DoubleOctic.Expansion
import HodgeComputer.Constructions.DoubleOctic.Parameters

/-!
# The weighted Jacobian frame

The normalized Fermat model has gradient (x⁵, y⁵, a⁵, U³, V³).
As in DoubleOctic.Normal and DoubleOctic.Expansion, replacing these powers
by partial derivatives gives a basis specializing to the monomial basis.
-/

namespace Deck.Normal

open MvPolynomial Module Deck.Labels Deck.Grading DoubleOctic.Directions
  DoubleOctic.Specializes
noncomputable section

variable {K L : Type*} [Field K] [Field L]

def cap (i : Fin 5) : ℕ := if i.val < 3 then 5 else 3
def period (i : Fin 5) : ℕ := cap i + 1

theorem cap_pos (i : Fin 5) : 0 < cap i := by fin_cases i <;> decide
theorem period_pos (i : Fin 5) : 0 < period i := Nat.succ_pos _

theorem fullGrade (i : Fin 5) : period i • varWt i = degree := by
  fin_cases i <;> simp [period, cap, varWt, wt, degree] <;> decide

theorem partialGrade (i : Fin 5) : cap i • varWt i = degree - varWt i := by
  apply eq_sub_iff_add_eq.mpr
  exact (succ_nsmul (varWt i) (cap i)).symm.trans (fullGrade i)

theorem total (a : Exp) : ∑ i, a i • varWt i = wt a := by
  ext <;> simp [Fin.sum_univ_succ, varWt, wt, Prod.mk_add_mk, add_assoc] <;> ring

/-- The normalization makes all spatial partials monic. -/
def fermat (K : Type*) [Field K] : Poly K :=
  ∑ i : Fin 5, C ((period i : K)⁻¹) * X i ^ period i

theorem pure_fermat : Pure degree (fermat K) := by
  apply pure_sum
  intro i _
  rw [C_mul_X_pow_eq_monomial]
  have h := pure_monomial (Finsupp.single i (period i)) ((period i : K)⁻¹)
  rwa [wt_single, fullGrade] at h

theorem fermat_partial [CharZero K] (i : Fin 5) :
    partialD K i (fermat K) = X i ^ cap i := by
  change pderiv i (∑ j : Fin 5, C ((period j : K)⁻¹) * X j ^ period j) = _
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, ← mul_assoc]
    have hu : C ((period i : K)⁻¹) * (↑(period i) : Poly K) = 1 := by
      rw [← map_natCast (C (σ := Fin 5) (R := K)), ← map_mul]
      exact (congrArg _ (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (period_pos i).ne_zero))).trans (map_one _)
    rw [hu, one_mul, period, Nat.add_sub_cancel]
  · intro j _ h
    rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne h, mul_zero, mul_zero]

def factor (f : Poly K) (i : Fin 5) (n : ℕ) : Poly K :=
  X i ^ (n % cap i) * (partialD K i f) ^ (n / cap i)

/-- A polynomial word in the derivatives, with a reduced monomial in front. -/
def word (f : Poly K) (a : Exp) : Poly K := ∏ i, factor f i (a i)

def changeBasis (f : Poly K) : Poly K →ₗ[K] Poly K :=
  (basisMonomials (Fin 5) K).constr K (word f)

theorem change_monomial (f : Poly K) (a : Exp) (c : K) :
    changeBasis f (monomial a c) = c • word f a := by
  have h : monomial a c = c • basisMonomials (Fin 5) K a := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, changeBasis, Basis.constr_basis]

theorem factor_step (f : Poly K) (i : Fin 5) (n : ℕ) :
    factor f i (n + cap i) = factor f i n * partialD K i f := by
  rw [factor, factor, Nat.add_mod_right, Nat.add_div_right _ (cap_pos i), pow_succ, mul_assoc]

theorem word_step (f : Poly K) (a : Exp) (i : Fin 5) :
    word f (a + Finsupp.single i (cap i)) = word f a * partialD K i f := by
  have e (j : Fin 5) : factor f j ((a + Finsupp.single i (cap i) : Exp) j) =
      factor f j (a j) * if j = i then partialD K j f else 1 := by
    by_cases h : j = i
    · subst j
      simp [factor_step]
    · simp [h]
  simp only [word, e, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

theorem change_step (f : Poly K) (p : Poly K) (i : Fin 5) :
    changeBasis f (p * X i ^ cap i) = changeBasis f p * partialD K i f := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]
  | monomial a c =>
    rw [← monomial_add_single, change_monomial, change_monomial, word_step, smul_mul_assoc]

theorem factor_pure {f : Poly K} (hf : Pure degree f) (i : Fin 5) (n : ℕ) :
    Pure (n • varWt i) (factor f i n) := by
  have h := ((pure_X (K := K) i).pow (n%cap i)).mul ((hf.partialD i).pow (n/cap i))
  rwa [← partialGrade i, smul_smul, ← add_smul, mul_comm (n / cap i), Nat.mod_add_div] at h

theorem word_pure {f : Poly K} (hf : Pure degree f) (a : Exp) :
    Pure (wt a) (word f a) := by
  rw [← total a]
  exact pure_prod _ _ _ fun i => factor_pure hf i _

theorem change_pure {f p : Poly K} {g : Grade} (hf : Pure degree f) (hp : Pure g p) :
    Pure g (changeBasis f p) := by
  rw [p.as_sum, map_sum]
  apply pure_sum
  intro a ha
  rw [change_monomial, ← hp.of_mem ha]
  exact (word_pure hf a).smul _

theorem word_fermat [CharZero K] (a : Exp) : word (fermat K) a = monomial a 1 := by
  simp only [word, factor, fermat_partial, ← pow_mul, ← pow_add, Nat.mod_add_div,
    monomial_eq, map_one, one_mul, Finsupp.prod_pow]

theorem word_reduced (f : Poly K) (a : Exp) (h : ∀ i, a i < cap i) : word f a = monomial a 1 := by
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
theorem specialize {g : Poly K} (h : t.Poly f g) (a : Exp) :
    t.Poly (word f a) (word g a) := by
  have hs (s : Finset (Fin 5)) : t.Poly (∏ i ∈ s, factor f i (a i))
      (∏ i ∈ s, factor g i (a i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using t.poly_fixed (1 : Poly K)
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      apply t.poly_mul _ ih
      apply t.poly_mul _ (poly_pow t (t.poly_partial h i) _)
      apply poly_pow
      simpa using t.poly_fixed (X i)
  exact hs _

end Generic
end
end Deck.Normal

namespace Deck.Expansion

open MvPolynomial Matrix Deck.Normal Deck.Grading DoubleOctic.Specializes Deck.Labels

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (t : Test K L)

variable [CharZero K] {g : Grade} {f p : Poly L}

theorem expand (h : t.Poly f (fermat K)) (hf : Pure degree f) (hp : Pure g p) :
    ∃ (c : L) (v : Label g → L), t.rel c 1 ∧
      (∑ a : Label g, v a • word f a.val) = c • p ∧
      ∀ q : Poly K, t.Poly p q → ∀ a : Label g, t.rel (v a) (q.coeff a.val) := by
  classical
  let A := Matrix.of fun i j : Label g => (word f j.val).coeff i.val
  have ha : t.Mat A 1 := by
    intro i j
    have e := specialize t h j.val i.val
    rw [word_fermat] at e
    change t.rel ((word f j.val).coeff i.val) ((1 : Matrix (Label g) (Label g) K) i j)
    rw [Matrix.one_apply]
    simpa only [coeff_monomial, Subtype.val_inj, eq_comm (a := j)] using e
  let b := fun i : Label g => p.coeff i.val
  let v := A.cramer b
  refine ⟨A.det, v, (by simpa using t.det ha), ?_, fun q hq =>
    DoubleOctic.Expansion.cramer_at t ha (w := fun i => q.coeff i.val) (fun i => hq i.val)⟩
  have hu : Pure g (∑ a : Label g, v a • word f a.val) := by
    apply pure_sum
    intro a _
    have hw := word_pure hf a.val
    rw [a.property] at hw
    exact hw.smul _
  apply coefficients_injective hu (hp.smul _)
  funext i
  have he := congrFun (mulVec_cramer A b) i
  change (∑ a : Label g, (word f a.val).coeff i.val * v a) = A.det * p.coeff i.val at he
  change (∑ a : Label g, v a • word f a.val).coeff i.val = (A.det • p).coeff i.val
  simp only [coeff_sum, coeff_smul, smul_eq_mul]
  simpa only [mul_comm] using he

end
end Deck.Expansion

namespace Deck.Family
open MvPolynomial Deck.Labels Deck.Grading Deck.Normal DoubleOctic.Directions DoubleOctic.Specializes
  DoubleOctic.Parameters DoubleOctic.Differential
noncomputable section

variable {K L : Type*} [Field K] [Field L]

/-- The spatial gradient ideal. -/
def gradient (f : Poly K) : Ideal (Poly K) :=
  Ideal.span (Set.range fun i => partialD K i f)

theorem derivative_mem (f : Poly K) (i : Fin 5) : partialD K i f ∈ gradient f :=
  Ideal.subset_span ⟨i, rfl⟩

theorem fermat_map (i : K →+* L) : MvPolynomial.map i (fermat K) = fermat L := by
  simp [fermat]

def family (x : Base → K) : Poly K :=
  fermat K + assemble degree (fun i => x (.inl i))

theorem pure_family (x : Base → K) : Pure degree (family x) :=
  pure_fermat.add (pure_assemble _)

theorem at_zero [CharZero K] {x : Base → K} (hx : AlgebraicIndependent ℚ x) :
    (Test.atPoint hx 0).Poly (family x) (fermat ℚ) := by
  let t := Test.atPoint hx 0
  have hf := t.poly_fixed (fermat ℚ)
  rw [fermat_map] at hf
  have ha := assemble_rel t (g := degree) (v := fun a => x (.inl a))
    (w := 0) (fun a => Test.variable_at hx 0 (.inl a))
  rw [map_zero] at ha
  simpa only [family, add_zero] using t.poly_add hf ha

theorem family_map (i : K →+* L) (x : Base → K) :
    MvPolynomial.map i (family x) = family (i ∘ x) := by
  simp [family, fermat_map, assemble, map_monomial]

def universalForm (K : Type) [Field K] [Algebra (MvPolynomial Base ℚ) K] : Poly K :=
  family (variableAt K)

theorem pure_universalForm {K : Type} [Field K] [Algebra (MvPolynomial Base ℚ) K] :
    Pure degree (universalForm K) := pure_family _

variable [Algebra K L] [CharZero K] (t : Test K L) {f : Poly L}

theorem high (h : t.Poly f (fermat K)) (hf : Pure degree f) {g : Grade}
    (hg : 36 < g.1) {p : Poly L} (hp : Pure g p) : p ∈ gradient f := by
  obtain ⟨c, v, hc, he, _⟩ := Deck.Expansion.expand t h hf hp
  have hc' := t.nonzero hc one_ne_zero
  rw [← inv_smul_smul₀ hc' p, ← he, smul_eq_C_mul]
  apply Ideal.mul_mem_left
  apply Ideal.sum_mem
  intro b _
  let a := b.val
  have hb : ∃ i, cap i ≤ a i := by
    by_contra! hc
    rw [← b.property, wt] at hg
    dsimp at hg
    have := hc 0
    have := hc 1
    have := hc 2
    have := hc 3
    have := hc 4
    simp [a, cap] at *
    omega
  obtain ⟨i, hi⟩ := hb
  have he : Finsupp.single i (cap i) ≤ a := Finsupp.single_le_iff.mpr hi
  have hm := (gradient f).mul_mem_left (word f (a - Finsupp.single i (cap i))) (derivative_mem f i)
  rw [← word_step, tsub_add_cancel_of_le he] at hm
  rw [smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ hm

theorem at_origin (p : Poly L) : zeroEval L (Fin 5) p = p.coeff 0 := by
  have he : (zeroEval L (Fin 5)).toRingHom = constantCoeff := by
    apply ringHom_ext
    · intro c; simp [zeroEval]
    · intro i; simp [zeroEval]
  exact DFunLike.congr_fun he p

theorem radical (h : t.Poly f (fermat K)) (hf : Pure degree f) :
    (gradient f).radical = RingHom.ker (zeroEval L (Fin 5)).toRingHom := by
  apply le_antisymm
  · apply (RingHom.ker_isPrime _).isRadical.radical_le_iff.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change zeroEval L (Fin 5) (partialD L i f) = 0
    rw [at_origin]
    apply hf.partialD i
    fin_cases i <;> simp [degree, varWt, wt]
  · intro p hp
    change zeroEval L (Fin 5) p = 0 at hp
    rw [at_origin] at hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro a ha
    refine ⟨37, high t h hf ?_ ((pure_monomial a (p.coeff a)).pow 37)⟩
    have hn : a ≠ 0 := by
      rintro rfl
      exact mem_support_iff.mp ha hp
    have hp : 0 < (wt a).1 := by
      simp only [wt]
      by_contra! hle
      apply hn
      ext i
      fin_cases i <;> simp <;> omega
    change 36 < (37 : ℕ) • (wt a).1
    rw [nsmul_eq_mul]
    omega

end
end Deck.Family
