import HodgeComputer.Constructions.DoubleOctic.Normal
import HodgeComputer.Constructions.DoubleOctic.Regular
import HodgeComputer.Constructions.KoszulTrace.GradedChart
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Normal basis, regularity, and cubic-cover radical for generic even sextics

Adapts the Fermat normal basis from degree 8 (`xᵢ⁷`) to degree 6 (`xᵢ⁵`),
establishing weak regularity of the spatial gradient sequence and identifying
the radical of both the 4-variable gradient ideal `J_H` and the 5-variable
cubic-cover ideal `J_H + (u)` for any `σ`-even sextic specializing to the
normalized Fermat sextic.
-/

set_option autoImplicit false

namespace FptSexticNormal

open MvPolynomial Module RingTheory.Sequence
  DoubleOctic.Grading DoubleOctic.Labels DoubleOctic.Directions DoubleOctic.Euler
  DoubleOctic.Specializes DoubleOctic.Separation DoubleOctic.Presentation DoubleOctic.Parameters
  KoszulTrace.GradedChart

noncomputable section

/-- The bidegree `(6, 0)` of `σ`-even sextics. -/
def sextic : Grade := (6, 0)

theorem six_varWt (i : Fin 4) : (6 : ℕ) • varWt i = sextic := by
  fin_cases i <;> simp [varWt, wt, sextic] <;> decide

theorem five_varWt (i : Fin 4) : (5 : ℕ) • varWt i = sextic - varWt i := by
  apply eq_sub_iff_add_eq.mpr
  exact (succ_nsmul _ _).symm.trans (six_varWt i)

variable {K L : Type*} [Field K] [Field L]

/-- The Fermat sextic normalized by `1 / 6` so its partials are `xᵢ⁵`. -/
def fermat6 (K : Type*) [Field K] : Poly K :=
  ∑ i : Fin 4, C (6⁻¹ : K) * X i ^ 6

theorem fermat6_map (i : K →+* L) : MvPolynomial.map i (fermat6 K) = fermat6 L := by
  simp [fermat6, map_ofNat]

theorem pure_fermat6 : Pure sextic (fermat6 K) := by
  apply pure_sum
  intro i _
  rw [C_mul_X_pow_eq_monomial]
  have h := pure_monomial (Finsupp.single i 6) (6⁻¹ : K)
  rwa [wt_single, six_varWt] at h

theorem fermat6_partial [CharZero K] (i : Fin 4) :
    partialD K i (fermat6 K) = X i ^ 5 := by
  change pderiv i (∑ j : Fin 4, C (6⁻¹ : K) * X j ^ 6) = _
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, ← mul_assoc]
    have hu : C (6⁻¹ : K) * (↑(6 : ℕ) : Poly K) = 1 := by
      rw [← map_natCast (C (σ := Fin 4) (R := K)), ← map_mul]
      norm_num
    rw [hu, one_mul]
  · intro j _ h
    rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne h, mul_zero, mul_zero]

def factor6 (f : Poly K) (i : Fin 4) (n : ℕ) : Poly K :=
  X i ^ (n % 5) * (partialD K i f) ^ (n / 5)

def word6 (f : Poly K) (a : Exp) : Poly K :=
  ∏ i, factor6 f i (a i)

def changeBasis6 (f : Poly K) : Poly K →ₗ[K] Poly K :=
  (basisMonomials (Fin 4) K).constr K (word6 f)

theorem change6_monomial (f : Poly K) (a : Exp) (c : K) :
    changeBasis6 f (monomial a c) = c • word6 f a := by
  have h : monomial a c = c • basisMonomials (Fin 4) K a := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, changeBasis6, Basis.constr_basis]

theorem factor6_step (f : Poly K) (i : Fin 4) (n : ℕ) :
    factor6 f i (n + 5) = factor6 f i n * partialD K i f := by
  rw [factor6, factor6, Nat.add_mod_right, Nat.add_div_right _ (by decide), pow_succ, mul_assoc]

theorem word6_step (f : Poly K) (a : Exp) (i : Fin 4) :
    word6 f (a + Finsupp.single i 5) = word6 f a * partialD K i f := by
  have e (j : Fin 4) : factor6 f j ((a + Finsupp.single i 5 : Exp) j) =
      factor6 f j (a j) * if j = i then partialD K j f else 1 := by
    by_cases h : j = i
    · subst j; simp [factor6_step]
    · simp [h]
  simp only [word6, e, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

theorem change6_step (f : Poly K) (p : Poly K) (i : Fin 4) :
    changeBasis6 f (p * X i ^ 5) = changeBasis6 f p * partialD K i f := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]
  | monomial a c =>
    rw [← monomial_add_single, change6_monomial, change6_monomial, word6_step, smul_mul_assoc]

theorem factor6_pure {f : Poly K} (hf : Pure sextic f) (i : Fin 4) (n : ℕ) :
    Pure (n • varWt i) (factor6 f i n) := by
  have h := ((pure_X (K := K) i).pow (n % 5)).mul ((hf.partialD i).pow (n / 5))
  rwa [← five_varWt i, smul_smul, ← add_smul, mul_comm (n / 5), Nat.mod_add_div] at h

theorem word6_pure {f : Poly K} (hf : Pure sextic f) (a : Exp) :
    Pure (wt a) (word6 f a) := by
  rw [← DoubleOctic.Normal.total a]
  exact pure_prod _ _ _ fun i => factor6_pure hf i _

theorem change6_pure {f p : Poly K} {g : Grade} (hf : Pure sextic f) (hp : Pure g p) :
    Pure g (changeBasis6 f p) := by
  rw [p.as_sum, map_sum]
  apply pure_sum
  intro a ha
  rw [change6_monomial, ← hp.of_mem ha]
  exact (word6_pure hf a).smul _

theorem word6_fermat [CharZero K] (a : Exp) : word6 (fermat6 K) a = monomial a 1 := by
  simp only [word6, factor6, fermat6_partial, ← pow_mul, ← pow_add, Nat.mod_add_div,
    monomial_eq, map_one, one_mul, Finsupp.prod_pow]

section Generic

variable [Algebra K L] [CharZero K] (t : Test K L) {f : Poly L}

omit [CharZero K] in
theorem specialize6 (h : t.Poly f (fermat6 K)) (a : Exp) :
    t.Poly (word6 f a) (word6 (fermat6 K) a) := by
  have hs (s : Finset (Fin 4)) : t.Poly (∏ i ∈ s, factor6 f i (a i))
      (∏ i ∈ s, factor6 (fermat6 K) i (a i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using t.poly_fixed (1 : Poly K)
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      apply t.poly_mul _ ih
      apply t.poly_mul _ (DoubleOctic.Normal.poly_pow t (t.poly_partial h i) _)
      apply DoubleOctic.Normal.poly_pow
      simpa using t.poly_fixed (X i)
  exact hs _

theorem independent6 (h : t.Poly f (fermat6 K)) : Function.Injective (changeBasis6 f) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have he (j : p.support) : t.Poly (word6 f j.val) (monomial j.val 1) := by
    rw [← word6_fermat]
    exact specialize6 t h _
  have hc : ∑ j : p.support, p.coeff j.val • word6 f j.val = 0 := by
    rw [Finset.sum_coe_sort p.support (fun a => p.coeff a • word6 f a)]
    simp_rw [← change6_monomial]
    rw [← map_sum, ← p.as_sum, hp]
  have hz := DoubleOctic.Coprime.distinct t (fun j : p.support => j.val) Subtype.val_injective
    (fun j => word6 f j.val) he (fun j => p.coeff j.val) hc
  ext a
  by_cases ha : a ∈ p.support
  · exact congrFun hz ⟨a, ha⟩
  · exact not_ne_iff.mp (mt mem_support_iff.mpr ha)

theorem homogeneous_preimage6 (h : t.Poly f (fermat6 K)) (hf : Pure sextic f)
    {g : Grade} {p : Poly L} (hp : Pure g p) :
    ∃ q : Poly L, Pure g q ∧ changeBasis6 f q = p := by
  let S := piece L g
  let a : S →ₗ[L] S := (changeBasis6 f).restrict (fun _ hh => change6_pure hf hh)
  have hi : Function.Injective a := fun _ _ e =>
    Subtype.ext (independent6 t h (congrArg Subtype.val e))
  obtain ⟨q, hq⟩ := LinearMap.surjective_of_injective hi (⟨p, hp⟩ : S)
  exact ⟨q.val, q.property, congrArg Subtype.val hq⟩

theorem bijective6 (h : t.Poly f (fermat6 K)) (hf : Pure sextic f) :
    Function.Bijective (changeBasis6 f) := by
  refine ⟨independent6 t h, fun p => ?_⟩
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    obtain ⟨q, _, hq⟩ := homogeneous_preimage6 t h hf (pure_monomial a c)
    exact ⟨q, hq⟩
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp; obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, map_add _ _ _⟩

private def small5 (s : List (Fin 4)) (a : Exp) : Prop := ∀ i ∈ s, a i < 5

private def powers5 (K : Type*) [Field K] (s : List (Fin 4)) : List (Poly K) :=
  s.map (fun i => X i ^ 5)

private theorem mem_powers5 (s : List (Fin 4)) (p : Poly L) :
    p ∈ Ideal.ofList (powers5 L s) ↔ ∀ a, small5 s a → p.coeff a = 0 := by
  constructor
  · induction s generalizing p with
    | nil => simp [powers5, Ideal.ofList_nil]; intro h; simp [h]
    | cons i s ih =>
      rw [powers5, List.map_cons, Ideal.ofList_cons, Submodule.mem_sup]
      rintro ⟨y, hy, z, hz, rfl⟩ a ha
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hy
      have h := ih z hz a (fun j hj => ha j (List.mem_cons_of_mem _ hj))
      have hle : ¬ Finsupp.single i 5 ≤ a := by
        rw [Finsupp.single_le_iff]; exact not_le.mpr (ha i List.mem_cons_self)
      change (X i ^ 5 * q).coeff a + z.coeff a = 0
      rw [h, add_zero, mul_comm, X_pow_eq_monomial, coeff_mul_monomial', ite_eq_right hle]
  · intro h
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro a ha
    have hn : ¬ small5 s a := fun he => mem_support_iff.mp ha (h a he)
    unfold small5 at hn; push Not at hn
    obtain ⟨i, hi, hle⟩ := hn
    have he : Finsupp.single i 5 ≤ a := Finsupp.single_le_iff.mpr hle
    have hx : X i ^ 5 ∈ Ideal.ofList (powers5 L s) :=
      Ideal.subset_span (List.mem_map.mpr ⟨i, hi, rfl⟩)
    have hm := Ideal.mul_mem_left _ (monomial (a - Finsupp.single i 5) (p.coeff a)) hx
    rwa [← monomial_add_single, tsub_add_cancel_of_le he] at hm

private theorem powers5_regular (s : List (Fin 4)) (hs : s.Nodup) :
    IsWeaklyRegular (Poly L) (powers5 L s) := by
  unfold powers5
  constructor
  intro i hi
  have hi' : i < s.length := by simpa using hi
  have hni : s[i] ∉ s.take i := by
    intro h
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
    rw [List.getElem_take] at e
    obtain rfl := hs.getElem_inj_iff.mp e
    simp at hj
  rw [← List.map_take, List.getElem_map, Ideal.smul_eq_mul, Ideal.mul_top]
  apply (isSMulRegular_on_quot_iff_lsmul_comap_le _ _).mpr
  intro z hz
  change X s[i] ^ 5 * z ∈ Ideal.ofList (powers5 L (s.take i)) at hz
  rw [mul_comm, mem_powers5] at hz
  apply (mem_powers5 _ _).mpr
  intro a ha
  have h : small5 (s.take i) (a + Finsupp.single s[i] 5) := by
    intro j hj
    have hne : j ≠ s[i] := by rintro rfl; exact hni hj
    simpa [hne] using ha j hj
  have he := hz _ h
  rwa [X_pow_eq_monomial, coeff_mul_monomial, mul_one] at he

/-- The four spatial partials of a sextic specializing to `fermat6` form a regular sequence. -/
theorem regular6 (h : t.Poly f (fermat6 K)) (hf : Pure sextic f) : RegularGradient f := by
  let e := LinearEquiv.ofBijective _ (bijective6 t h hf)
  let s : List (Fin 4) := [3, 2, 1, 0]
  change IsWeaklyRegular (Poly L) (s.map (fun i => partialD L i f))
  refine (AddEquiv.isWeaklyRegular_congr (e := e.toAddEquiv) ?_).mp
    (powers5_regular (L := L) s (by decide))
  apply List.forall₂_map_left_iff.mpr
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro i _ p
  change changeBasis6 f (X i ^ 5 * p) = partialD L i f * changeBasis6 f p
  rw [mul_comm, change6_step, mul_comm]

theorem high6 (h : t.Poly f (fermat6 K)) (hf : Pure sextic f) {g : Grade}
    (hg : 16 < g.1) {p : Poly L} (hp : Pure g p) : p ∈ gradient f := by
  obtain ⟨q, hq, rfl⟩ := homogeneous_preimage6 t h hf hp
  rw [q.as_sum, map_sum]
  apply Ideal.sum_mem
  intro a ha
  have hb : ∃ i, 5 ≤ a i := by
    by_contra! hc
    rw [← hq.of_mem ha, wt] at hg
    dsimp at hg
    have := hc 0; have := hc 1; have := hc 2; have := hc 3
    omega
  obtain ⟨i, hi⟩ := hb
  have he : Finsupp.single i 5 ≤ a := Finsupp.single_le_iff.mpr hi
  have hm := (gradient f).mul_mem_left
    (changeBasis6 f (monomial (a - Finsupp.single i 5) (q.coeff a))) (derivative_mem f i)
  rwa [← change6_step, ← monomial_add_single, tsub_add_cancel_of_le he] at hm

/-- The radical of the gradient ideal of a sextic specializing to `fermat6` is the origin. -/
theorem radical6 (h : t.Poly f (fermat6 K)) (hf : Pure sextic f) :
    (gradient f).radical = RingHom.ker (zeroEval L (Fin 4)).toRingHom := by
  apply le_antisymm
  · apply (RingHom.ker_isPrime _).isRadical.radical_le_iff.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change zeroEval L (Fin 4) (partialD L i f) = 0
    rw [DoubleOctic.Regular.at_origin]
    apply hf.partialD i
    fin_cases i <;> simp [sextic, varWt, wt]
  · intro p hp
    change zeroEval L (Fin 4) p = 0 at hp
    rw [DoubleOctic.Regular.at_origin] at hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro a ha
    refine ⟨17, high6 t h hf ?_ ((pure_monomial a (p.coeff a)).pow 17)⟩
    have hn : a ≠ 0 := by rintro rfl; exact mem_support_iff.mp ha hp
    have hpos : 0 < (wt a).1 := by
      simp only [wt]
      by_contra! hle
      apply hn; ext i; fin_cases i <;> simp <;> omega
    change 16 < (17 : ℕ) • (wt a).1
    rw [nsmul_eq_mul]
    omega

end Generic

section CubicCover

/-- Embed 4-variable spatial polynomials `(x₀, x₁, y₀, y₁)` into 5-variable `(x₀, x₁, y₀, y₁, u)`. -/
def embed4 (K : Type*) [Field K] : Poly K →ₐ[K] Poly5 K :=
  MvPolynomial.aeval (fun i : Fin 4 => X i.castSucc)

/-- Evaluate `u = 0` to project `Poly5 K → Poly K`. -/
def evalU0 (K : Type*) [Field K] : Poly5 K →ₐ[K] Poly K :=
  MvPolynomial.aeval (Fin.lastCases 0 X)

@[simp] theorem embed4_X (i : Fin 4) : embed4 K (X i) = X i.castSucc := by
  simp [embed4]

@[simp] theorem evalU0_X_castSucc (i : Fin 4) : evalU0 K (X i.castSucc) = X i := by
  simp [evalU0]

@[simp] theorem evalU0_X_last : evalU0 K (X (Fin.last 4)) = 0 := by
  rw [evalU0, aeval_X, Fin.lastCases_last]

@[simp] theorem evalU0_embed4 (p : Poly K) : evalU0 K (embed4 K p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [embed4, evalU0]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, embed4_X, evalU0_X_castSucc, hp]

theorem sub_embed4_evalU0_mem (p : Poly5 K) :
    p - embed4 K (evalU0 K p) ∈ Ideal.span ({X (Fin.last 4)} : Set (Poly5 K)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [embed4, evalU0]
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (embed4 K (evalU0 K p) + embed4 K (evalU0 K q)) =
      (p - embed4 K (evalU0 K p)) + (q - embed4 K (evalU0 K q)) by ring]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    cases i using Fin.lastCases with
    | last =>
      rw [map_mul, evalU0_X_last, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span rfl)
    | cast j =>
      rw [map_mul, evalU0_X_castSucc, map_mul, embed4_X, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp

theorem pderiv_embed4_castSucc (i : Fin 4) (p : Poly K) :
    partialD K i.castSucc (embed4 K p) = embed4 K (partialD K i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [embed4]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, embed4_X, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp, partialD_X, partialD_X]
    by_cases h : j = i
    · subst h; simp [embed4_X]
    · have h' : j.castSucc ≠ i.castSucc := fun e => h (Fin.castSucc_injective _ e)
      simp [h, h']

theorem pderiv_embed4_last (p : Poly K) :
    partialD K (Fin.last 4) (embed4 K p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [embed4]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    rw [map_mul, embed4_X, Derivation.leibniz, hp, partialD_X,
      ite_eq_right (Fin.castSucc_ne_last j), smul_zero, smul_zero, add_zero]

/-- The cubic-cover equation `u³ + f` in `Poly5 K`. -/
def cubicCover (f : Poly K) : Poly5 K :=
  X (Fin.last 4) ^ 3 + embed4 K f

/-- The ideal `J_f + (u)` in `Poly5 K`. -/
def coverIdeal (f : Poly K) : Ideal (Poly5 K) :=
  Ideal.map (embed4 K).toRingHom (gradient f) ⊔ Ideal.span ({X (Fin.last 4)} : Set (Poly5 K))

theorem partialD_cubicCover_mem (f : Poly K) (i : Fin 5) :
    partialD K i (cubicCover f) ∈ coverIdeal f := by
  unfold cubicCover coverIdeal
  rw [map_add]
  cases i using Fin.lastCases with
  | last =>
    rw [pderiv_embed4_last, add_zero]
    change pderiv (Fin.last 4) (X (Fin.last 4) ^ 3) ∈ _
    rw [pderiv_pow, pderiv_X_self, mul_one]
    apply Ideal.mem_sup_right
    rw [pow_two, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  | cast j =>
    have hu : partialD K j.castSucc (X (Fin.last 4) ^ 3) = 0 := by
      change pderiv j.castSucc (X (Fin.last 4) ^ 3) = 0
      rw [pderiv_pow, pderiv_X_of_ne (Fin.castSucc_ne_last j).symm, mul_zero]
    rw [hu, zero_add, pderiv_embed4_castSucc]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (derivative_mem f j))

theorem mem_coverIdeal_iff (f : Poly K) (p : Poly5 K) :
    p ∈ coverIdeal f ↔ evalU0 K p ∈ gradient f := by
  constructor
  · intro hp
    have hle : coverIdeal f ≤ Ideal.comap (evalU0 K).toRingHom (gradient f) := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro q hq
        change evalU0 K (embed4 K q) ∈ gradient f
        rwa [evalU0_embed4]
      · rw [Ideal.span_singleton_le_iff_mem]
        change evalU0 K (X (Fin.last 4)) ∈ gradient f
        rw [evalU0_X_last]; exact (gradient f).zero_mem
    exact hle hp
  · intro hp
    have hsub : p - embed4 K (evalU0 K p) ∈ coverIdeal f :=
      Ideal.mem_sup_right (sub_embed4_evalU0_mem p)
    have hemb : embed4 K (evalU0 K p) ∈ coverIdeal f :=
      Ideal.mem_sup_left (Ideal.mem_map_of_mem (embed4 K).toRingHom hp)
    simpa only [sub_add_cancel] using (coverIdeal f).add_mem hsub hemb

theorem coverIdeal_radical (f : Poly K)
    (h : (gradient f).radical = RingHom.ker (zeroEval K (Fin 4)).toRingHom) :
    (coverIdeal f).radical = RingHom.ker (zeroEval K (Fin 5)).toRingHom := by
  have hev (p : Poly5 K) : zeroEval K (Fin 4) (evalU0 K p) = zeroEval K (Fin 5) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [evalU0, zeroEval]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      cases i using Fin.lastCases with
      | last => rw [map_mul, map_mul, evalU0_X_last, map_zero, mul_zero]; simp [zeroEval]
      | cast j => rw [map_mul, map_mul, evalU0_X_castSucc, hp]; simp [zeroEval]
  ext p
  constructor
  · rintro ⟨n, hn⟩
    have hmem : evalU0 K p ∈ (gradient f).radical := ⟨n, by
      rw [← map_pow]; exact (mem_coverIdeal_iff f _).mp hn⟩
    rw [h] at hmem
    change zeroEval K (Fin 5) p = 0
    rw [← hev]
    exact hmem
  · intro hp
    have h0 : evalU0 K p ∈ (gradient f).radical := by
      rw [h]
      change zeroEval K (Fin 4) (evalU0 K p) = 0
      rw [hev]; exact hp
    obtain ⟨n, hn⟩ := h0
    refine ⟨n, (mem_coverIdeal_iff f _).mpr ?_⟩
    rwa [map_pow]

theorem map_embed4 [Algebra K L] (p : Poly K) :
    MvPolynomial.map (algebraMap K L) (embed4 K p) =
      embed4 L (MvPolynomial.map (algebraMap K L) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [embed4]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, embed4_X]

theorem map_evalU0 [Algebra K L] (p : Poly5 K) :
    MvPolynomial.map (algebraMap K L) (evalU0 K p) =
      evalU0 L (MvPolynomial.map (algebraMap K L) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [evalU0]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    cases i using Fin.lastCases with
    | last =>
      rw [map_mul, map_mul, map_mul, map_mul, map_X, evalU0_X_last, evalU0_X_last,
        map_zero, mul_zero, mul_zero]
    | cast j =>
      rw [map_mul, map_mul, map_mul, map_mul, map_X, evalU0_X_castSucc, evalU0_X_castSucc,
        map_X, hp]

theorem map_coverIdeal [Algebra K L] (f : Poly K) :
    Ideal.map (MvPolynomial.map (algebraMap K L)) (coverIdeal f) =
      coverIdeal (MvPolynomial.map (algebraMap K L) f) := by
  unfold coverIdeal
  rw [Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_X]
  congr 1
  rw [gradient_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro p
  exact map_embed4 p

/-- Equivalence splitting off the last coordinate of `Fin (n + 1)` as `none`. -/
def finSuccLastEquiv (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun := Fin.lastCases none some
  invFun := Option.elim' (Fin.last n) Fin.castSucc
  left_inv i := by cases i using Fin.lastCases <;> simp
  right_inv o := by cases o <;> simp

/-- Algebra equivalence `R[x₀, …, xₙ] ≃ₐ R[x₀, …, xₙ₋₁][xₙ]` peeling off the last variable. -/
def finSuccEquivLast (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (MvPolynomial.renameEquiv R (finSuccLastEquiv n)).trans (MvPolynomial.optionEquivLeft R (Fin n))

@[simp] theorem finSuccEquivLast_C {R : Type*} [CommSemiring R] (n : ℕ) (r : R) :
    finSuccEquivLast R n (C r) = Polynomial.C (C r) := by
  simp [finSuccEquivLast, MvPolynomial.optionEquivLeft_C]

@[simp] theorem finSuccEquivLast_X_last {R : Type*} [CommSemiring R] (n : ℕ) :
    finSuccEquivLast R n (X (Fin.last n)) = Polynomial.X := by
  simp [finSuccEquivLast, finSuccLastEquiv, MvPolynomial.optionEquivLeft_X_none]

@[simp] theorem finSuccEquivLast_X_castSucc {R : Type*} [CommSemiring R] (n : ℕ) (i : Fin n) :
    finSuccEquivLast R n (X i.castSucc) = Polynomial.C (X i) := by
  simp [finSuccEquivLast, finSuccLastEquiv, MvPolynomial.optionEquivLeft_X_some]

end CubicCover

end

end FptSexticNormal
