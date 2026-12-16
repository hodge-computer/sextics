import Proposal.FptNormContactData
import HodgeComputer.Constructions.DoubleOctic.Specializes
import HodgeComputer.Constructions.DoubleOctic.Coprime
import Mathlib.Tactic.LinearCombination

/-!
# Explicit 7-term norm-contact seed: surjectivity, boundary bound, and coprimality

Uses the 7-monomial rational presentation
`Q₁ = x₁², Q₂ = x₀², g₂ = y₁⁴ + x₀ x₁ y₀ y₁, A = x₀ y₀² + x₁ y₁², B = y₀³`
to prove simultaneously at the generic point:
1. the `51 → 44` differential `ncTangent` is surjective,
2. the pullback of `Boundary5` into `NCAxis` has dimension at most `6 < 7`,
3. `Q₂` and `A + B` are relatively prime in `Poly L`.
-/

set_option autoImplicit false

namespace FptNormContactSeed

open MvPolynomial Module Matrix DoubleOctic.Grading DoubleOctic.Labels DoubleOctic.Rank
  DoubleOctic.Euler DoubleOctic.Specializes DoubleOctic.Coprime
  FptSexticNormal FptNormContactData

noncomputable section

section Reduction

variable {R : Type*} [CommRing R] {x₀ x₁ y₀ y₁ : R}

private theorem pow_kill {a : R} {m n : ℕ} (h : a ^ m = 0) (hm : m ≤ n) : a ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, h, zero_mul]

/-- All 44 `σ`-even sextic monomials vanish modulo `(x₀², x₁⁴, y₀³, A, g₂)`. -/
theorem reduction (hx₀ : x₀ ^ 2 = 0) (hx₁ : x₁ ^ 4 = 0) (hy₀ : y₀ ^ 3 = 0)
    (hA : x₀ * y₀ ^ 2 + x₁ * y₁ ^ 2 = 0) (hg : y₁ ^ 4 + x₀ * x₁ * y₀ * y₁ = 0)
    (a b c d : ℕ) (ht : a + b + c + d = 6) (hp : (c + d) % 2 = 0) :
    x₀ ^ a * x₁ ^ b * y₀ ^ c * y₁ ^ d = 0 := by
  by_cases ha : 2 ≤ a
  · rw [pow_kill hx₀ ha, zero_mul, zero_mul, zero_mul]
  by_cases hb : 4 ≤ b
  · rw [pow_kill hx₁ hb, mul_zero, zero_mul, zero_mul]
  by_cases hc : 3 ≤ c
  · rw [pow_kill hy₀ hc, mul_zero, zero_mul]
  have ha' : a < 2 := by omega
  have hb' : b < 4 := by omega
  have hc' : c < 3 := by omega
  have hd : d = 6 - a - b - c := by omega
  subst hd
  interval_cases a <;> interval_cases b <;> interval_cases c <;> (try (exfalso; omega))
  · linear_combination y₁ ^ 2 * hg - x₀ * y₀ * y₁ * hA + y₀ ^ 3 * y₁ * hx₀
  · linear_combination y₀ * y₁ * hg - x₀ * y₀ ^ 2 * hA + y₀ ^ 4 * hx₀
  · linear_combination y₀ ^ 2 * hg - x₀ * x₁ * y₁ * hy₀
  · linear_combination x₁ * y₁ ^ 2 * hA - x₀ * y₀ ^ 2 * hA + y₀ ^ 4 * hx₀
  · linear_combination x₁ * y₀ * y₁ * hA - x₀ * x₁ * y₁ * hy₀
  · linear_combination x₁ * y₀ ^ 2 * hA - x₀ * x₁ * y₀ * hy₀
  · linear_combination x₀ * y₁ ^ 2 * hA - y₀ ^ 2 * y₁ ^ 2 * hx₀
  · linear_combination x₀ * y₀ * y₁ * hA - y₀ ^ 3 * y₁ * hx₀
  · linear_combination x₀ * y₀ ^ 2 * hA - y₀ ^ 4 * hx₀
  · linear_combination x₀ * x₁ ^ 2 * hA - x₁ ^ 2 * y₀ ^ 2 * hx₀
  · linear_combination x₁ ^ 2 * hg - x₁ * y₁ ^ 2 * hA + x₀ * y₀ ^ 2 * hA - y₀ ^ 4 * hx₀
  · linear_combination x₁ ^ 3 * hA - y₁ ^ 2 * hx₁

end Reduction

section SampleSurjective

variable {K L : Type*} [Field K] [Field L]

/-- The 7-term rational norm-contact seed. -/
def sample (K : Type*) [Field K] : Fin 5 → Poly K :=
  let x₀ := X (0 : Fin 4)
  let x₁ := X (1 : Fin 4)
  let y₀ := X (2 : Fin 4)
  let y₁ := X (3 : Fin 4)
  ![x₁ ^ 2, x₀ ^ 2, y₁ ^ 4 + x₀ * x₁ * y₀ * y₁, x₀ * y₀ ^ 2 + x₁ * y₁ ^ 2, y₀ ^ 3]

theorem sample_shape : NCShape (sample K) := by
  have hx₀ : Pure (1, 0) (X (0 : Fin 4) : Poly K) := by
    simpa [varWt, wt] using (pure_X (K := K) 0)
  have hx₁ : Pure (1, 0) (X (1 : Fin 4) : Poly K) := by
    simpa [varWt, wt] using (pure_X (K := K) 1)
  have hy₀ : Pure (1, 1) (X (2 : Fin 4) : Poly K) := by
    simpa [varWt, wt] using (pure_X (K := K) 2)
  have hy₁ : Pure (1, 1) (X (3 : Fin 4) : Poly K) := by
    simpa [varWt, wt] using (pure_X (K := K) 3)
  intro i
  fin_cases i
  · exact hx₁.pow 2
  · exact hx₀.pow 2
  · exact (hy₁.pow 4).add (((hx₀.mul hx₁).mul hy₀).mul hy₁)
  · exact (hx₀.mul (hy₀.pow 2)).add (hx₁.mul (hy₁.pow 2))
  · exact hy₀.pow 3

private def ncIdeal (P : Fin 5 → Poly K) : Ideal (Poly K) :=
  Ideal.span (Set.range (ncGrad P))

private theorem ncPreimage {P : Fin 5 → Poly K} (hP : NCShape P) {p : Poly K}
    (hp : Pure sextic p) (hi : p ∈ ncIdeal P) :
    ∃ v : NCAxis → K, ncLinearization P (forms ncCol v) = p := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hi
  let z := fun i => cut (ncCol i) (c i)
  have hz : NCShape z := fun i => pure_cut _ _
  refine ⟨entries ncCol z, ?_⟩
  rw [forms_entries ncCol z hz]
  change ∑ j, ncGrad P j * z j = p
  have he := congrArg (cut sextic (K := K)) hc
  rw [hp.cut_eq, map_sum] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro i _
  rw [mul_comm (c i), (hP.ncGrad_weight i).cut_mul, sub_sub_cancel]

private theorem monomial_form (a : Exp) :
    (monomial a 1 : Poly K) = X 0 ^ a 0 * X 1 ^ a 1 * X 2 ^ a 2 * X 3 ^ a 3 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_pow]
  simp [Fin.prod_univ_succ, mul_assoc]

theorem sample_onto [CharZero K] : Function.Surjective (ncTangent (sample K)) := by
  have hmem (a : Sextic) : monomial a.val 1 ∈ ncIdeal (sample K) := by
    let I := ncIdeal (sample K)
    let q := Ideal.Quotient.mk I
    have h (i : Fin 5) : q (ncGrad (sample K) i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    have hu3 : IsUnit (q (3 : Poly K)) := by
      have ht := (isUnit_iff_ne_zero.mpr (show (3 : K) ≠ 0 by norm_num)).map (q.comp MvPolynomial.C)
      simpa [map_ofNat] using ht
    have hu2 : IsUnit (q (2 : Poly K)) := by
      have ht := (isUnit_iff_ne_zero.mpr (show (2 : K) ≠ 0 by norm_num)).map (q.comp MvPolynomial.C)
      simpa [map_ofNat] using ht
    have h0 : q (X 1 ^ 4) = 0 := by
      have e := h 0
      change q (3 * (X 1 ^ 2) ^ 2) = 0 at e
      rw [map_mul, hu3.mul_right_eq_zero, ← pow_mul] at e
      exact e
    have h1 : q (X 3 ^ 4 + X 0 * X 1 * X 2 * X 3) = 0 := h 1
    have h2 : q (X 0 ^ 2) = 0 := h 2
    have h3 : q (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2) = 0 := by
      have e := h 3
      change q (2 * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2)) = 0 at e
      rw [map_mul, hu2.mul_right_eq_zero] at e
      exact e
    have h4 : q (X 2 ^ 3) = 0 := by
      have e := h 4
      change q (-(2 * X 2 ^ 3)) = 0 at e
      rw [map_neg, neg_eq_zero, map_mul, hu2.mul_right_eq_zero] at e
      exact e
    simp only [map_add, map_mul, map_pow] at h0 h1 h2 h3 h4
    have ht := congrArg Prod.fst a.property
    have hp := congrArg (fun g : Grade => g.2.val) a.property
    change (a.val 0 : ℤ) + a.val 1 + a.val 2 + a.val 3 = 6 at ht
    change ((a.val 2 : ZMod 2) + a.val 3).val = 0 at hp
    rw [← Nat.cast_add, ZMod.val_natCast] at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [monomial_form]
    change q _ = 0
    simp only [map_mul, map_pow]
    exact reduction h2 h0 h4 h3 h1 (a.val 0) (a.val 1) (a.val 2) (a.val 3) (by omega) hp
  intro v
  have hp := pure_assemble (g := sextic) v
  have hi : assemble sextic v ∈ ncIdeal (sample K) := by
    rw [(assemble sextic v).as_sum]
    apply Ideal.sum_mem
    intro a ha
    have he := Ideal.mul_mem_left _ (MvPolynomial.C ((assemble sextic v).coeff a))
      (hmem ⟨a, hp.of_mem ha⟩)
    rwa [C_mul_monomial, mul_one] at he
  obtain ⟨w, hw⟩ := ncPreimage sample_shape hp hi
  refine ⟨w, ?_⟩
  change coefficients sextic (ncLinearization (sample K) (forms ncCol w)) = v
  rw [hw]
  exact funext (coeff_assemble v)

end SampleSurjective

section BoundaryBound

/-- The four upper-triangle row-0 entries `(C₀₁, C₀₂, C₀₃, C₀₄)`. -/
def row0Col : Fin 4 → Grade := ![(0, 0), (2, 0), (1, 0), (1, 1)]

/-- The three remaining nonzero upper-triangle entries `(C₁₂, C₂₃, C₂₄)`. -/
def tailCol : Fin 3 → Grade := ![(0, 0), (1, 0), (1, 1)]

abbrev Row0Edge := Slots row0Col
abbrev TailEdge := Slots tailCol

theorem count_tailEdge : Fintype.card TailEdge = 5 := by
  rw [Fintype.card_sigma]
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, DoubleOctic.Labels.card]
  decide +kernel

/-- The exponent `(2, 0, 0, 0)` of `x₀²` in `Label (2, 0)`. -/
def x0Sq : Label (2, 0) :=
  ⟨Finsupp.single 0 2, by simp [wt]⟩

abbrev QuadRest := {a : Label (2, 0) // a ≠ x0Sq}

variable {K L : Type*} [Field K] [Field L]

/-- Linear projection `(α ⊕ β → K) →ₗ (α → K)` onto the left summand. -/
private def projInl {α β : Type*} : (α ⊕ β → K) →ₗ[K] (α → K) where
  toFun u a := u (.inl a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear projection `(α ⊕ β → K) →ₗ (β → K)` onto the right summand. -/
private def projInr {α β : Type*} : (α ⊕ β → K) →ₗ[K] (β → K) where
  toFun u b := u (.inr b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The 17-to-19 linear relation imposed by row 0 of `Boundary5`:
`c₀₁ g₂ + c₀₂ Q₂ + 2 c₀₃ A - 2 c₀₄ B - 2 Q₁ dQ₁ = 0`. -/
def row0Poly (P : Fin 5 → Poly K) :
    (Row0Edge ⊕ Label (2, 0) → K) →ₗ[K] Poly K where
  toFun u :=
    let r := forms row0Col (projInl u)
    let dq := assemble (2, 0) (projInr u)
    r 0 * P 2 + r 1 * P 1 + (2 : K) • (r 2 * P 3) - (2 : K) • (r 3 * P 4) -
      (2 : K) • (P 0 * dq)
  map_add' u v := by
    simp only [map_add, Pi.add_apply, add_mul, mul_add, smul_add]
    abel
  map_smul' c u := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub, smul_comm c (2 : K)]

def row0Map (P : Fin 5 → Poly K) :
    (Row0Edge ⊕ Label (2, 0) → K) →ₗ[K] (Label (4, 0) → K) :=
  (coefficients (4, 0)).comp (row0Poly P)

/-- Embed the 16-dimensional hyperplane `dQ₁.coeff x₀² = 0` into the 17-dimensional domain. -/
def embedRest : (Row0Edge ⊕ QuadRest → K) →ₗ[K] (Row0Edge ⊕ Label (2, 0) → K) where
  toFun v
    | .inl i => v (.inl i)
    | .inr a => if h : a = x0Sq then 0 else v (.inr ⟨a, h⟩)
  map_add' u v := by
    funext x; cases x with
    | inl i => rfl
    | inr a => by_cases h : a = x0Sq <;> simp [h]
  map_smul' c u := by
    funext x; cases x with
    | inl i => rfl
    | inr a => by_cases h : a = x0Sq <;> simp [h]

def row0MapRest (P : Fin 5 → Poly K) :
    (Row0Edge ⊕ QuadRest → K) →ₗ[K] (Label (4, 0) → K) :=
  (row0Map P).comp embedRest

theorem row0Poly_pure {P : Fin 5 → Poly K} (hP : NCShape P) (u : Row0Edge ⊕ Label (2, 0) → K) :
    Pure (4, 0) (row0Poly P u) := by
  have hr (i : Fin 4) : Pure (row0Col i) (forms row0Col (fun j => u (.inl j)) i) :=
    pure_assemble _
  have hdq : Pure (2, 0) (assemble (2, 0) (fun a => u (.inr a))) := pure_assemble _
  have h0 : Pure (4, 0) (forms row0Col (fun j => u (.inl j)) 0 * P 2) := by
    have := (hr 0).mul (hP 2); rwa [show row0Col 0 + ncCol 2 = (4, 0) by decide] at this
  have h1 : Pure (4, 0) (forms row0Col (fun j => u (.inl j)) 1 * P 1) := by
    have := (hr 1).mul (hP 1); rwa [show row0Col 1 + ncCol 1 = (4, 0) by decide] at this
  have h2 : Pure (4, 0) ((2 : K) • (forms row0Col (fun j => u (.inl j)) 2 * P 3)) := by
    have := ((hr 2).mul (hP 3)).smul (2 : K)
    rwa [show row0Col 2 + ncCol 3 = (4, 0) by decide] at this
  have h3 : Pure (4, 0) ((2 : K) • (forms row0Col (fun j => u (.inl j)) 3 * P 4)) := by
    have := ((hr 3).mul (hP 4)).smul (2 : K)
    rwa [show row0Col 3 + ncCol 4 = (4, 0) by decide] at this
  have h4 : Pure (4, 0) ((2 : K) • (P 0 * assemble (2, 0) (fun a => u (.inr a)))) := by
    have := ((hP 0).mul hdq).smul (2 : K)
    rwa [show ncCol 0 + (2, 0) = (4, 0) by decide] at this
  exact (((h0.add h1).add h2).sub h3).sub h4

/-- At the 7-term sample, the 16-to-19 restricted row-0 map is injective. -/
theorem row0MapRest_injective_sample [CharZero K] :
    Function.Injective (row0MapRest (sample K)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hpoly : row0Poly (sample K) (embedRest v) = 0 :=
    coefficients_injective (row0Poly_pure sample_shape _) pure_zero hv
  set c01 := forms row0Col (fun i => embedRest v (.inl i)) 0
  set c02 := forms row0Col (fun i => embedRest v (.inl i)) 1
  set c03 := forms row0Col (fun i => embedRest v (.inl i)) 2
  set c04 := forms row0Col (fun i => embedRest v (.inl i)) 3
  set dq  := assemble (2, 0) (fun a => embedRest v (.inr a))
  have hc01p : Pure (0, 0) c01 := pure_assemble _
  have hc02p : Pure (2, 0) c02 := pure_assemble _
  have hc03p : Pure (1, 0) c03 := pure_assemble _
  have hc04p : Pure (1, 1) c04 := pure_assemble _
  have hdqp : Pure (2, 0) dq := pure_assemble _
  have cadd (p q : Poly K) (m : Exp) : (p + q).coeff m = p.coeff m + q.coeff m := rfl
  have czero (m : Exp) : (0 : Poly K).coeff m = 0 := rfl
  -- Decompose degree-0 and degree-1 pieces explicitly
  have ec01 : c01 = C (c01.coeff 0) := by
    ext a
    by_cases ha : a = 0
    · subst ha; simp
    · rw [coeff_C, ite_eq_right (Ne.symm ha)]
      apply hc01p
      intro hw
      apply ha; ext i
      have h1 := congrArg Prod.fst hw
      change (a 0 : ℤ) + a 1 + a 2 + a 3 = 0 at h1
      fin_cases i <;> dsimp <;> omega
  have ec03 : c03 = C (c03.coeff (Finsupp.single 0 1)) * X 0 +
      C (c03.coeff (Finsupp.single 1 1)) * X 1 := by
    ext a
    simp only [cadd, coeff_C_mul, coeff_X]
    by_cases h0 : a = Finsupp.single 0 1
    · subst h0; simp [show Finsupp.single (1 : Fin 4) 1 ≠ Finsupp.single 0 1 by
        intro h; have := DFunLike.congr_fun h 1; simp at this]
    by_cases h1 : a = Finsupp.single 1 1
    · subst h1; simp [show Finsupp.single (0 : Fin 4) 1 ≠ Finsupp.single 1 1 by
        intro h; have := DFunLike.congr_fun h 0; simp at this]
    rw [ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm h1), mul_zero, mul_zero, add_zero]
    apply hc03p; intro hw
    have hd := congrArg Prod.fst hw; have hp := congrArg (fun g : Grade => g.2.val) hw
    change (a 0 : ℤ) + a 1 + a 2 + a 3 = 1 at hd
    change ((a 2 : ZMod 2) + a 3).val = 0 at hp
    rw [← Nat.cast_add, ZMod.val_natCast] at hp
    have h23 : a 2 = 0 ∧ a 3 = 0 := by omega
    have h01 : (a 0 = 1 ∧ a 1 = 0) ∨ (a 0 = 0 ∧ a 1 = 1) := by omega
    rcases h01 with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
    · apply h0; ext i; fin_cases i <;> simp [ha0, ha1, h23.1, h23.2]
    · apply h1; ext i; fin_cases i <;> simp [ha0, ha1, h23.1, h23.2]
  have ec04 : c04 = C (c04.coeff (Finsupp.single 2 1)) * X 2 +
      C (c04.coeff (Finsupp.single 3 1)) * X 3 := by
    ext a
    simp only [cadd, coeff_C_mul, coeff_X]
    by_cases h2 : a = Finsupp.single 2 1
    · subst h2; simp [show Finsupp.single (3 : Fin 4) 1 ≠ Finsupp.single 2 1 by
        intro h; have := DFunLike.congr_fun h 3; simp at this]
    by_cases h3 : a = Finsupp.single 3 1
    · subst h3; simp [show Finsupp.single (2 : Fin 4) 1 ≠ Finsupp.single 3 1 by
        intro h; have := DFunLike.congr_fun h 2; simp at this]
    rw [ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h3), mul_zero, mul_zero, add_zero]
    apply hc04p; intro hw
    have hd := congrArg Prod.fst hw; have hp := congrArg (fun g : Grade => g.2.val) hw
    change (a 0 : ℤ) + a 1 + a 2 + a 3 = 1 at hd
    change ((a 2 : ZMod 2) + a 3).val = 1 at hp
    rw [← Nat.cast_add, ZMod.val_natCast] at hp
    have h01 : a 0 = 0 ∧ a 1 = 0 := by omega
    have h23 : (a 2 = 1 ∧ a 3 = 0) ∨ (a 2 = 0 ∧ a 3 = 1) := by omega
    rcases h23 with ⟨ha2, ha3⟩ | ⟨ha2, ha3⟩
    · apply h2; ext i; fin_cases i <;> simp [h01.1, h01.2, ha2, ha3]
    · apply h3; ext i; fin_cases i <;> simp [h01.1, h01.2, ha2, ha3]
  -- Helper: any multiple of X i^2 vanishes at monomials with exponent < 2 in i
  have coeff_mul_X_sq (i : Fin 4) (p : Poly K) (e : Exp) (he : e i < 2) :
      (p * X i ^ 2).coeff e = 0 := by
    rw [X_pow_eq_monomial, coeff_mul_monomial']
    rw [ite_eq_right (by rw [Finsupp.single_le_iff]; omega)]
  have coeff_X_sq_mul (i : Fin 4) (p : Poly K) (e : Exp) (he : e i < 2) :
      (X i ^ 2 * p).coeff e = 0 := by
    rw [mul_comm]; exact coeff_mul_X_sq i p e he
  have hXmon (i : Fin 4) : (X i : Poly K) = monomial (Finsupp.single i 1) 1 := rfl
  set a0 := c01.coeff 0
  set L0 := c03.coeff (Finsupp.single 0 1)
  set L1 := c03.coeff (Finsupp.single 1 1)
  set M0 := c04.coeff (Finsupp.single 2 1)
  set M1 := c04.coeff (Finsupp.single 3 1)
  have hmain :
      C a0 * (X 3 ^ 4 + X 0 * X 1 * X 2 * X 3) + c02 * X 0 ^ 2 +
      (2 : K) • ((C L0 * X 0 + C L1 * X 1) * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2)) -
      (2 : K) • ((C M0 * X 2 + C M1 * X 3) * X 2 ^ 3) -
      (2 : K) • (X 1 ^ 2 * dq) = 0 := by
    have heq : row0Poly (sample K) (embedRest v) =
        c01 * (X 3 ^ 4 + X 0 * X 1 * X 2 * X 3) + c02 * X 0 ^ 2 +
        (2 : K) • (c03 * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2)) -
        (2 : K) • (c04 * X 2 ^ 3) - (2 : K) • (X 1 ^ 2 * dq) := rfl
    rw [heq, ec01, ec03, ec04] at hpoly
    exact hpoly
  -- Extract a0, L0, L1, M0, M1 by evaluating at 5 pure monomials with e 0 < 2 and e 1 < 2
  have eval_at (e : Exp) (he0 : e 0 < 2) (he1 : e 1 < 2) :
      a0 * ((X 3 ^ 4 + X 0 * X 1 * X 2 * X 3 : Poly K).coeff e) +
      2 * (L0 * ((X 0 * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2) : Poly K).coeff e) +
           L1 * ((X 1 * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2) : Poly K).coeff e)) -
      2 * (M0 * ((X 2 ^ 4 : Poly K).coeff e) + M1 * ((X 3 * X 2 ^ 3 : Poly K).coeff e)) = 0 := by
    have hc := congrArg (fun p : Poly K => p.coeff e) hmain
    simp only [czero, coeff_sub, cadd, coeff_smul, smul_eq_mul, coeff_C_mul,
      coeff_mul_X_sq 0 c02 e he0, coeff_X_sq_mul 1 dq e he1, mul_zero,
      sub_zero, add_zero] at hc
    have hl : (((C L0 * X 0 + C L1 * X 1) * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2)) : Poly K).coeff e =
        L0 * (X 0 * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2) : Poly K).coeff e +
        L1 * (X 1 * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2) : Poly K).coeff e := by
      rw [add_mul, mul_assoc, mul_assoc, cadd, coeff_C_mul, coeff_C_mul]
    have hm : (((C M0 * X 2 + C M1 * X 3) * X 2 ^ 3) : Poly K).coeff e =
        M0 * (X 2 ^ 4 : Poly K).coeff e + M1 * (X 3 * X 2 ^ 3 : Poly K).coeff e := by
      rw [add_mul, mul_assoc, mul_assoc, show (X (2 : Fin 4) : Poly K) * X 2 ^ 3 = X 2 ^ 4 by ring,
        cadd, coeff_C_mul, coeff_C_mul]
    rw [hl, hm] at hc
    exact hc
  have ha0 : a0 = 0 := by
    have h := eval_at (Finsupp.single 3 4) (by simp) (by simp)
    have h1 : (X 3 ^ 4 + X 0 * X 1 * X 2 * X 3 : Poly K).coeff (Finsupp.single 3 4) = 1 := by
      rw [cadd, X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl]
      have : (X 0 * X 1 * X 2 * X 3 : Poly K) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1 +
          Finsupp.single 2 1 + Finsupp.single 3 1) 1 := by
        simp [hXmon, monomial_mul_monomial]
      rw [this, coeff_monomial, ite_eq_right (by intro he; have := DFunLike.congr_fun he 0; simp at this)]
      ring
    have h2 : (X 0 * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2) : Poly K).coeff (Finsupp.single 3 4) = 0 := by
      rw [mul_add, ← mul_assoc, ← pow_two, cadd, coeff_X_sq_mul 0 _ _ (by simp), zero_add]
      have : (X 0 * (X 1 * X 3 ^ 2) : Poly K) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1 +
          Finsupp.single 3 2) 1 := by
        rw [X_pow_eq_monomial]; simp [hXmon, monomial_mul_monomial, add_assoc]
      rw [this, coeff_monomial, ite_eq_right (by intro he; have := DFunLike.congr_fun he 0; simp at this)]
    have h3 : (X 1 * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2) : Poly K).coeff (Finsupp.single 3 4) = 0 := by
      rw [mul_add, cadd, ← mul_assoc (X 1) (X 1), ← pow_two, coeff_X_sq_mul 1 _ _ (by simp),
        add_zero]
      have : (X 1 * (X 0 * X 2 ^ 2) : Poly K) = monomial (Finsupp.single 1 1 + Finsupp.single 0 1 +
          Finsupp.single 2 2) 1 := by
        rw [X_pow_eq_monomial]; simp [hXmon, monomial_mul_monomial, add_assoc]
      rw [this, coeff_monomial, ite_eq_right (by intro he; have := DFunLike.congr_fun he 0; simp at this)]
    have h4 : (X 2 ^ 4 : Poly K).coeff (Finsupp.single 3 4) = 0 := by
      rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right (by intro he; have := DFunLike.congr_fun he 2; simp at this)]
    have h5 : (X 3 * X 2 ^ 3 : Poly K).coeff (Finsupp.single 3 4) = 0 := by
      have : (X 3 * X 2 ^ 3 : Poly K) = monomial (Finsupp.single 3 1 + Finsupp.single 2 3) 1 := by
        rw [X_pow_eq_monomial]; simp [hXmon, monomial_mul_monomial]
      rw [this, coeff_monomial, ite_eq_right (by intro he; have := DFunLike.congr_fun he 2; simp at this)]
    rw [h1, h2, h3, h4, h5] at h; linear_combination h
  have hL0 : L0 = 0 := by
    let e : Exp := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 2
    have h := eval_at e (by simp [e]) (by simp [e])
    rw [ha0, zero_mul, zero_add] at h
    have h2 : (X 0 * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2) : Poly K).coeff e = 1 := by
      rw [mul_add, ← mul_assoc, ← pow_two, cadd, coeff_X_sq_mul 0 _ _ (by simp [e]), zero_add]
      have : (X 0 * (X 1 * X 3 ^ 2) : Poly K) = monomial e 1 := by
        rw [X_pow_eq_monomial]; simp [e, hXmon, monomial_mul_monomial, add_assoc]
      rw [this, coeff_monomial, ite_eq_left rfl]
    have h3 : (X 1 * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2) : Poly K).coeff e = 0 := by
      rw [mul_add, cadd, ← mul_assoc (X 1) (X 1), ← pow_two, coeff_X_sq_mul 1 _ _ (by simp [e]),
        add_zero]
      have : (X 1 * (X 0 * X 2 ^ 2) : Poly K) = monomial (Finsupp.single 1 1 + Finsupp.single 0 1 +
          Finsupp.single 2 2) 1 := by
        rw [X_pow_eq_monomial]; simp [hXmon, monomial_mul_monomial, add_assoc]
      rw [this, coeff_monomial, ite_eq_right (by intro he; have := DFunLike.congr_fun he 2; simp [e] at this)]
    have h4 : (X 2 ^ 4 : Poly K).coeff e = 0 := by
      rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right (by intro he; have := DFunLike.congr_fun he 2; simp [e] at this)]
    have h5 : (X 3 * X 2 ^ 3 : Poly K).coeff e = 0 := by
      have : (X 3 * X 2 ^ 3 : Poly K) = monomial (Finsupp.single 3 1 + Finsupp.single 2 3) 1 := by
        rw [X_pow_eq_monomial]; simp [hXmon, monomial_mul_monomial]
      rw [this, coeff_monomial, ite_eq_right (by intro he; have := DFunLike.congr_fun he 2; simp [e] at this)]
    rw [h2, h3, h4, h5] at h
    have : (2 : K) * L0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hL1 : L1 = 0 := by
    let e : Exp := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2
    have h := eval_at e (by simp [e]) (by simp [e])
    rw [ha0, hL0, zero_mul, zero_mul, zero_add, zero_add] at h
    have h3 : (X 1 * (X 0 * X 2 ^ 2 + X 1 * X 3 ^ 2) : Poly K).coeff e = 1 := by
      rw [mul_add, cadd, ← mul_assoc (X 1) (X 1), ← pow_two, coeff_X_sq_mul 1 _ _ (by simp [e]),
        add_zero]
      have : (X 1 * (X 0 * X 2 ^ 2) : Poly K) = monomial e 1 := by
        rw [X_pow_eq_monomial, hXmon 1, hXmon 0, monomial_mul_monomial, monomial_mul_monomial,
          mul_one, mul_one]
        congr 1; dsimp only [e]; ac_rfl
      rw [this, coeff_monomial, ite_eq_left rfl]
    have h4 : (X 2 ^ 4 : Poly K).coeff e = 0 := by
      rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right (by intro he; have := DFunLike.congr_fun he 0; simp [e] at this)]
    have h5 : (X 3 * X 2 ^ 3 : Poly K).coeff e = 0 := by
      have : (X 3 * X 2 ^ 3 : Poly K) = monomial (Finsupp.single 3 1 + Finsupp.single 2 3) 1 := by
        rw [X_pow_eq_monomial]; simp [hXmon, monomial_mul_monomial]
      rw [this, coeff_monomial, ite_eq_right (by intro he; have := DFunLike.congr_fun he 0; simp [e] at this)]
    rw [h3, h4, h5] at h
    have : (2 : K) * L1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hM0 : M0 = 0 := by
    have h := eval_at (Finsupp.single 2 4) (by simp) (by simp)
    rw [ha0, hL0, hL1] at h
    have h4 : (X 2 ^ 4 : Poly K).coeff (Finsupp.single 2 4) = 1 := by
      rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl]
    have h5 : (X 3 * X 2 ^ 3 : Poly K).coeff (Finsupp.single 2 4) = 0 := by
      have : (X 3 * X 2 ^ 3 : Poly K) = monomial (Finsupp.single 3 1 + Finsupp.single 2 3) 1 := by
        rw [X_pow_eq_monomial]; simp [hXmon, monomial_mul_monomial]
      rw [this, coeff_monomial, ite_eq_right (by intro he; have := DFunLike.congr_fun he 3; simp at this)]
    rw [h4, h5] at h
    have : (2 : K) * M0 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hM1 : M1 = 0 := by
    let e : Exp := Finsupp.single 3 1 + Finsupp.single 2 3
    have h := eval_at e (by simp [e]) (by simp [e])
    rw [ha0, hL0, hL1, hM0] at h
    have h5 : (X 3 * X 2 ^ 3 : Poly K).coeff e = 1 := by
      have : (X 3 * X 2 ^ 3 : Poly K) = monomial e 1 := by
        rw [X_pow_eq_monomial]; simp [e, hXmon, monomial_mul_monomial]
      rw [this, coeff_monomial, ite_eq_left rfl]
    rw [h5] at h
    have : (2 : K) * M1 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  -- Now c01 = c03 = c04 = 0, leaving c02 * X 0^2 = (2 : K) • (X 1^2 * dq)
  have hc01 : c01 = 0 := by rw [ec01, ha0, map_zero]
  have hc03 : c03 = 0 := by rw [ec03, hL0, hL1]; simp
  have hc04 : c04 = 0 := by rw [ec04, hM0, hM1]; simp
  have hrem : c02 * X 0 ^ 2 = (2 : K) • (X 1 ^ 2 * dq) := by
    rw [ha0, hL0, hL1, hM0, hM1] at hmain
    simp only [map_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero] at hmain
    exact sub_eq_zero.mp hmain
  have hdq0 : dq = 0 := by
    ext a
    by_cases hw : wt a = (2, 0)
    · let al : Label (2, 0) := ⟨a, hw⟩
      by_cases hax : al = x0Sq
      · have hval : a = x0Sq.val := congrArg Subtype.val hax
        rw [hval]
        change (assemble (2, 0) (fun b => embedRest v (.inr b))).coeff x0Sq.val = 0
        rw [coeff_assemble]
        simp [embedRest]
      · have ha0lt : a 0 < 2 := by
          have hd := congrArg Prod.fst hw
          change (a 0 : ℤ) + a 1 + a 2 + a 3 = 2 at hd
          by_contra hge
          apply hax
          apply Subtype.ext; ext i
          change a i = x0Sq.val i
          fin_cases i <;> simp [x0Sq] <;> omega
        have hc := congrArg (fun p : Poly K => p.coeff (a + Finsupp.single 1 2)) hrem
        rw [coeff_mul_X_sq 0 c02 _ (by simp [ha0lt]), coeff_smul, smul_eq_mul,
          mul_comm (X 1 ^ 2), X_pow_eq_monomial, coeff_mul_monomial, mul_one] at hc
        exact (mul_eq_zero.mp hc.symm).resolve_left (by norm_num)
    · exact hdqp a hw
  have hc02 : c02 = 0 := by
    rw [hdq0, mul_zero, smul_zero] at hrem
    exact (mul_eq_zero.mp hrem).resolve_right (pow_ne_zero 2 (X_ne_zero 0))
  -- Read off all 16 coordinates of v = 0
  funext x
  rcases x with ⟨i, a⟩ | ⟨a, ha⟩
  · have hform : embedRest v (.inl ⟨i, a⟩) = (forms row0Col (fun j => embedRest v (.inl j)) i).coeff a.val := by
      change embedRest v (.inl ⟨i, a⟩) = (assemble (row0Col i) _).coeff a.val
      rw [coeff_assemble]
    change embedRest v (.inl ⟨i, a⟩) = 0
    rw [hform]
    fin_cases i
    · change c01.coeff a.val = 0; rw [hc01, czero]
    · change c02.coeff a.val = 0; rw [hc02, czero]
    · change c03.coeff a.val = 0; rw [hc03, czero]
    · change c04.coeff a.val = 0; rw [hc04, czero]
  · have hform : embedRest v (.inr a) = dq.coeff a.val := by
      change embedRest v (.inr a) = (assemble (2, 0) _).coeff a.val
      rw [coeff_assemble]
    have hval : v (.inr ⟨a, ha⟩) = embedRest v (.inr a) := by simp [embedRest, ha]
    rw [hval, hform, hdq0, czero]; rfl

private def reconstructPoly (P : Fin 5 → Poly K) :
    ((Row0Edge ⊕ Label (2, 0)) ⊕ TailEdge → K) →ₗ[K] (Fin 5 → Poly K) where
  toFun u :=
    let r := forms row0Col (projInl (projInl u))
    let dq := assemble (2, 0) (projInr (projInl u))
    let t := forms tailCol (projInr u)
    ![dq,
      -(r 0 * ((3 / 2 : K) • P 0)) + t 0 * P 1,
      -(r 1 * ((3 / 2 : K) • P 0)) - t 0 * P 2 + (2 : K) • (t 1 * P 3) - (2 : K) • (t 2 * P 4),
      -(r 2 * ((3 / 2 : K) • P 0)) - t 1 * P 1,
      -(r 3 * ((3 / 2 : K) • P 0)) - t 2 * P 1]
  map_add' u v := by
    funext i
    match i with
    | 0 =>
      simp only [map_add, Pi.add_apply, Matrix.cons_val_zero]
    | 1 | 2 | 3 | 4 =>
      simp only [map_add, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, add_mul, smul_add]
      abel
  map_smul' c u := by
    funext i
    match i with
    | 0 =>
      simp only [map_smul, Pi.smul_apply, RingHom.id_apply, Matrix.cons_val_zero]
    | 1 | 3 | 4 =>
      simp only [map_smul, Pi.smul_apply, RingHom.id_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, smul_mul_assoc, smul_neg, smul_add, smul_sub]
    | 2 =>
      simp only [map_smul, Pi.smul_apply, RingHom.id_apply, Matrix.cons_val,
        smul_mul_assoc, smul_neg, smul_add, smul_sub, smul_comm c (2 : K)]

/-- Reconstruct a 51-coordinate velocity `(dQ₁, dQ₂, dg₂, dA, dB)` from row-0 + tail data. -/
def reconstructVel (P : Fin 5 → Poly K) :
    ((Row0Edge ⊕ Label (2, 0)) ⊕ TailEdge → K) →ₗ[K] (NCAxis → K) :=
  (entries ncCol).comp (reconstructPoly P)

/-- Subspace of `NCAxis → K` containing every velocity whose `Z₅`-lift is a `Boundary5`. -/
def boundarySubspace (P : Fin 5 → Poly K) : Submodule K (NCAxis → K) :=
  Submodule.map (reconstructVel P) (LinearMap.ker ((row0Map P).comp projInl))

private theorem pure_empty_neg {p : Poly K} {g : Grade} (hg : g.1 < 0) (hp : Pure g p) : p = 0 := by
  ext a; apply hp; intro h
  have := congrArg Prod.fst h
  change (a 0 : ℤ) + a 1 + a 2 + a 3 = g.1 at this
  omega

private theorem pure_empty_zero_odd {p : Poly K} (hp : Pure (0, 1) p) : p = 0 := by
  ext a; apply hp; intro h
  have h1 := congrArg Prod.fst h; have h2 := congrArg (fun g : Grade => g.2.val) h
  change (a 0 : ℤ) + a 1 + a 2 + a 3 = 0 at h1
  change ((a 2 : ZMod 2) + a 3).val = 1 at h2
  rw [← Nat.cast_add, ZMod.val_natCast] at h2
  omega

/-- Every `Boundary5` velocity lies in `boundarySubspace P`. -/
theorem mem_boundarySubspace {P : Fin 5 → Poly K} (z : NCAxis → K)
    (h : Boundary5 P (forms ncCol z)) : z ∈ boundarySubspace P := by
  obtain ⟨C, hd, hs, hw, hz⟩ := h
  have h13 : C 1 3 = 0 := pure_empty_neg (by decide : (z5Pair 1 3).1 < 0) (hw 1 3)
  have h14 : C 1 4 = 0 := pure_empty_neg (by decide : (z5Pair 1 4).1 < 0) (hw 1 4)
  have h34 : C 3 4 = 0 := pure_empty_zero_odd (by simpa [z5Pair, z5Col, sextic] using hw 3 4)
  let rPoly : Fin 4 → Poly K := ![C 0 1, C 0 2, C 0 3, C 0 4]
  let tPoly : Fin 3 → Poly K := ![C 1 2, C 2 3, C 2 4]
  have hrp : ∀ i, Pure (row0Col i) (rPoly i) := by
    intro i
    match i with
    | 0 => exact (by decide : z5Pair 0 1 = row0Col 0) ▸ hw 0 1
    | 1 => exact (by decide : z5Pair 0 2 = row0Col 1) ▸ hw 0 2
    | 2 => exact (by decide : z5Pair 0 3 = row0Col 2) ▸ hw 0 3
    | 3 => exact (by decide : z5Pair 0 4 = row0Col 3) ▸ hw 0 4
  have htp : ∀ i, Pure (tailCol i) (tPoly i) := by
    intro i
    match i with
    | 0 => exact (by decide : z5Pair 1 2 = tailCol 0) ▸ hw 1 2
    | 1 => exact (by decide : z5Pair 2 3 = tailCol 1) ▸ hw 2 3
    | 2 => exact (by decide : z5Pair 2 4 = tailCol 2) ▸ hw 2 4
  let u : (Row0Edge ⊕ Label (2, 0)) ⊕ TailEdge → K :=
    Sum.elim (Sum.elim (entries row0Col rPoly) (fun a => z ⟨0, a⟩)) (entries tailCol tPoly)
  have hfr : forms row0Col (fun i => u (.inl (.inl i))) = rPoly :=
    forms_entries row0Col rPoly hrp
  have hft : forms tailCol (fun i => u (.inr i)) = tPoly :=
    forms_entries tailCol tPoly htp
  have hfdq : assemble (2, 0) (fun a => u (.inl (.inr a))) = forms ncCol z 0 := rfl
  refine Submodule.mem_map.mpr ⟨u, ?_, ?_⟩
  · -- Show u ∈ ker (row0Map P ∘ fst)
    change coefficients (4, 0) (row0Poly P (fun x => u (.inl x))) = 0
    have h0 := hz 0
    simp only [z5Vel, z5Grad, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hd 0, mul_zero, zero_add] at h0
    have hr0 : row0Poly P (fun x => u (.inl x)) = 0 := by
      change forms row0Col (fun i => u (.inl (.inl i))) 0 * P 2 +
        forms row0Col (fun i => u (.inl (.inl i))) 1 * P 1 +
        (2 : K) • (forms row0Col (fun i => u (.inl (.inl i))) 2 * P 3) -
        (2 : K) • (forms row0Col (fun i => u (.inl (.inl i))) 3 * P 4) -
        (2 : K) • (P 0 * assemble (2, 0) (fun a => u (.inl (.inr a)))) = 0
      rw [hfr, hfdq]
      simp only [rPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h2smul : ∀ p : Poly K, (2 : K) • p = 2 * p := fun p => by
        rw [Algebra.smul_def, map_ofNat]
      simp only [h2smul]
      linear_combination -h0
    rw [hr0, map_zero]
  · -- Show reconstructVel P u = z
    have hrec : ∀ i : Fin 5,
        (![assemble (2, 0) (fun a => u (.inl (.inr a))),
           -(forms row0Col (fun i => u (.inl (.inl i))) 0 * ((3 / 2 : K) • P 0)) +
             forms tailCol (fun i => u (.inr i)) 0 * P 1,
           -(forms row0Col (fun i => u (.inl (.inl i))) 1 * ((3 / 2 : K) • P 0)) -
             forms tailCol (fun i => u (.inr i)) 0 * P 2 +
             (2 : K) • (forms tailCol (fun i => u (.inr i)) 1 * P 3) -
             (2 : K) • (forms tailCol (fun i => u (.inr i)) 2 * P 4),
           -(forms row0Col (fun i => u (.inl (.inl i))) 2 * ((3 / 2 : K) • P 0)) -
             forms tailCol (fun i => u (.inr i)) 1 * P 1,
           -(forms row0Col (fun i => u (.inl (.inl i))) 3 * ((3 / 2 : K) • P 0)) -
             forms tailCol (fun i => u (.inr i)) 2 * P 1] : Fin 5 → Poly K) i =
        forms ncCol z i := by
      rw [hfr, hft, hfdq]
      have h2smul : ∀ p : Poly K, (2 : K) • p = 2 * p := fun p => by
        rw [Algebra.smul_def, map_ofNat]
      intro i
      match i with
      | 0 => rfl
      | 1 =>
        have h1 := hz 1
        simp only [z5Vel, z5Grad, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hd 1, mul_zero, add_zero, h13, h14, hs 1 0] at h1
        simp only [rPoly, tPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -h1
      | 2 =>
        have h2 := hz 2
        simp only [z5Vel, z5Grad, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hd 2, mul_zero, add_zero, hs 2 0, hs 2 1] at h2
        simp only [rPoly, tPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h2smul]
        linear_combination -h2
      | 3 =>
        have h3 := hz 3
        simp only [z5Vel, z5Grad, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hd 3, mul_zero, add_zero, hs 3 0, hs 3 1, hs 3 2, h13, h34, neg_zero] at h3
        simp only [rPoly, tPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -h3
      | 4 =>
        have h4 := hz 4
        simp only [z5Vel, z5Grad, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hd 4, mul_zero, add_zero, hs 4 0, hs 4 1, hs 4 2, hs 4 3, h14, h34, neg_zero] at h4
        simp only [rPoly, tPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -h4
    change entries ncCol (reconstructPoly P u) = z
    rw [show reconstructPoly P u = forms ncCol z from funext hrec, entries_forms]

/-- If `row0MapRest P` is injective, then `boundarySubspace P` has dimension at most `6`. -/
theorem boundarySubspace_finrank_le (P : Fin 5 → Poly K)
    (hinj : Function.Injective (row0MapRest P)) :
    finrank K (boundarySubspace P) ≤ 6 := by
  -- First show finrank (ker (row0Map P)) ≤ 1
  let ev : (Row0Edge ⊕ Label (2, 0) → K) →ₗ[K] K := LinearMap.proj (.inr x0Sq)
  have hker_le : finrank K (LinearMap.ker (row0Map P)) ≤ 1 := by
    let r : LinearMap.ker (row0Map P) →ₗ[K] K := ev.comp (LinearMap.ker (row0Map P)).subtype
    have hrinj : Function.Injective r := by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨u, hu⟩ hev
      apply Subtype.ext
      let v : Row0Edge ⊕ QuadRest → K
        | .inl i => u (.inl i)
        | .inr a => u (.inr a.val)
      have huv : embedRest v = u := by
        funext x; cases x with
        | inl i => rfl
        | inr a =>
          by_cases h : a = x0Sq
          · subst h
            simp only [embedRest, LinearMap.coe_mk, AddHom.coe_mk, dite_true]
            exact hev.symm
          · simp [embedRest, h, v]
      have hv0 : v = 0 := hinj (by
        change row0Map P (embedRest v) = row0Map P (embedRest 0)
        rw [huv, map_zero, map_zero]; exact hu)
      change u = 0
      rw [← huv, hv0, map_zero]
    have hle := LinearMap.finrank_le_finrank_of_injective hrinj
    simpa [Module.finrank_self] using hle
  -- Now ker (row0Map P ∘ projInl) ≃ₗ ker (row0Map P) × (TailEdge → K), of finrank ≤ 1 + 5 = 6
  let e : LinearMap.ker ((row0Map P).comp projInl) ≃ₗ[K]
      LinearMap.ker (row0Map P) × (TailEdge → K) :=
    { toFun := fun x => (⟨projInl x.val, x.property⟩, projInr x.val)
      invFun := fun y => ⟨Sum.elim y.1.val y.2, y.1.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        apply Subtype.ext; funext s; cases s <;> rfl
      right_inv := fun y => by
        ext s <;> rfl }
  have h1 := LinearMap.finrank_range_le ((reconstructVel P).comp
    (LinearMap.ker ((row0Map P).comp projInl)).subtype)
  have hsub : boundarySubspace P = LinearMap.range ((reconstructVel P).comp
      (LinearMap.ker ((row0Map P).comp projInl)).subtype) := by
    ext x; simp [boundarySubspace]
  rw [hsub]
  refine h1.trans ?_
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, count_tailEdge]
  omega

end BoundaryBound

section GenericSpecializations

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]

omit [CharZero K] in
private theorem at_ncForms {x : NCAxis → L} (hx : AlgebraicIndependent K x)
    {P : Fin 5 → Poly K} (hP : NCShape P) (i : Fin 5) :
    (Test.atPoint hx (entries ncCol P)).Poly (forms ncCol x i) (P i) := by
  let t := Test.atPoint hx (entries ncCol P)
  have h := t.poly_sum (Finset.univ : Finset (Label (ncCol i)))
    (f := fun a => monomial a.val (x ⟨i, a⟩))
    (g := fun a => monomial a.val ((P i).coeff a.val))
    (fun a => t.poly_monomial a.val (Test.variable_at hx (entries ncCol P) ⟨i, a⟩))
  have hP' : (∑ a : Label (ncCol i), monomial a.val ((P i).coeff a.val)) = P i :=
    assemble_coeff (hP i)
  rw [hP'] at h
  exact h

/-- The `51 → 44` differential `ncTangent` is surjective at a generic norm-contact point. -/
theorem generic_onto {x : NCAxis → L} (hx : AlgebraicIndependent K x) :
    Function.Surjective (ncTangent (forms ncCol x)) := by
  let t := Test.atPoint hx (entries ncCol (sample K))
  have hf := at_ncForms hx sample_shape
  have h3 : t.Poly (3 : Poly L) (3 : Poly K) := by simpa using t.poly_fixed (3 : Poly K)
  have h2 : t.Poly (2 : Poly L) (2 : Poly K) := by simpa using t.poly_fixed (2 : Poly K)
  have hg (i : Fin 5) : t.Poly (ncGrad (forms ncCol x) i) (ncGrad (sample K) i) := by
    fin_cases i
    · change t.Poly (3 * forms ncCol x 0 ^ 2) (3 * sample K 0 ^ 2)
      rw [pow_two, pow_two]
      exact t.poly_mul h3 (t.poly_mul (hf 0) (hf 0))
    · exact hf 2
    · exact hf 1
    · exact t.poly_mul h2 (hf 3)
    · exact t.poly_neg (t.poly_mul h2 (hf 4))
  apply t.surjective (ncTangent (forms ncCol x)) (ncTangent (sample K)) _ sample_onto
  intro a b
  have hcol : t.Poly (ncLinearization (forms ncCol x) (forms ncCol (Pi.single b 1)))
      (ncLinearization (sample K) (forms ncCol (Pi.single b 1))) := by
    apply t.poly_sum
    intro i
    apply t.poly_mul (hg i)
    apply t.poly_sum
    intro c
    exact t.poly_monomial c.val (t.single b ⟨i, c⟩)
  exact hcol a.val

/-- At a generic norm-contact point, `row0MapRest` is injective and `finrank boundarySubspace ≤ 6`. -/
theorem generic_boundary_dim {x : NCAxis → L} (hx : AlgebraicIndependent K x) :
    finrank L (boundarySubspace (forms ncCol x)) ≤ 6 := by
  classical
  apply boundarySubspace_finrank_le
  let t := Test.atPoint hx (entries ncCol (sample K))
  have hf := at_ncForms hx sample_shape
  apply t.injective (row0MapRest (forms ncCol x)) (row0MapRest (sample K)) _
    row0MapRest_injective_sample
  intro a b
  have hemb (k : Row0Edge ⊕ Label (2, 0)) :
      t.rel (embedRest (Pi.single b 1 : Row0Edge ⊕ QuadRest → L) k)
            (embedRest (Pi.single b 1 : Row0Edge ⊕ QuadRest → K) k) := by
    cases k with
    | inl i => exact t.single b (.inl i)
    | inr c =>
      by_cases h : c = x0Sq
      · simp [embedRest, h, t.zeros]
      · simp only [embedRest, LinearMap.coe_mk, AddHom.coe_mk, h, dite_false]
        exact t.single b (.inr ⟨c, h⟩)
  have hr (i : Fin 4) :
      t.Poly (forms row0Col (projInl (embedRest (Pi.single b 1 : Row0Edge ⊕ QuadRest → L))) i)
             (forms row0Col (projInl (embedRest (Pi.single b 1 : Row0Edge ⊕ QuadRest → K))) i) :=
    t.poly_sum _ fun c => t.poly_monomial c.val (hemb (.inl ⟨i, c⟩))
  have hdq :
      t.Poly (assemble (2, 0) (projInr (embedRest (Pi.single b 1 : Row0Edge ⊕ QuadRest → L))))
             (assemble (2, 0) (projInr (embedRest (Pi.single b 1 : Row0Edge ⊕ QuadRest → K)))) :=
    t.poly_sum _ fun c => t.poly_monomial c.val (hemb (.inr c))
  have h2mul {p : Poly L} {q : Poly K} (h : t.Poly p q) : t.Poly ((2 : L) • p) ((2 : K) • q) := by
    have hL : (2 : L) • p = MvPolynomial.map (algebraMap K L) 2 * p := by
      rw [Algebra.smul_def, map_ofNat, map_ofNat]
    have hK : (2 : K) • q = 2 * q := by rw [Algebra.smul_def, map_ofNat]
    rw [hL, hK]
    exact t.poly_mul (t.poly_fixed 2) h
  have hsub {p r : Poly L} {q s : Poly K} (h1 : t.Poly p q) (h2 : t.Poly r s) :
      t.Poly (p - r) (q - s) := by
    simpa only [sub_eq_add_neg] using t.poly_add h1 (t.poly_neg h2)
  have hpoly : t.Poly (row0Poly (forms ncCol x) (embedRest (Pi.single b 1)))
      (row0Poly (sample K) (embedRest (Pi.single b 1))) :=
    hsub
      (hsub
        (t.poly_add (t.poly_add (t.poly_mul (hr 0) (hf 2)) (t.poly_mul (hr 1) (hf 1)))
          (h2mul (t.poly_mul (hr 2) (hf 3))))
        (h2mul (t.poly_mul (hr 3) (hf 4))))
      (h2mul (t.poly_mul (hf 0) hdq))
  exact hpoly a.val

/-- At a generic norm-contact point, there exists a kernel velocity outside `boundarySubspace`. -/
theorem generic_motion {x : NCAxis → L} (hx : AlgebraicIndependent K x) :
    ∃ z ∈ LinearMap.ker (ncTangent (forms ncCol x)), z ∉ boundarySubspace (forms ncCol x) := by
  have hker : 7 ≤ finrank L (LinearMap.ker (ncTangent (forms ncCol x))) := by
    have h := LinearMap.finrank_range_add_finrank_ker (ncTangent (forms ncCol x))
    have e := Submodule.finrank_le (LinearMap.range (ncTangent (forms ncCol x)))
    rw [finrank_pi, count_ncAxis] at h
    rw [finrank_pi, count_sextic] at e
    omega
  have hbd := generic_boundary_dim hx
  by_contra! h
  have hle := Submodule.finrank_mono (show LinearMap.ker (ncTangent (forms ncCol x)) ≤
    boundarySubspace (forms ncCol x) from fun z hz => h z hz)
  omega

/-- Coprimality seed `Q₂ = x₀², B = y₀³` (all other entries `0`). -/
private def coprimeSample (K : Type*) [Field K] : Fin 5 → Poly K :=
  ![0, X (0 : Fin 4) ^ 2, 0, 0, X (2 : Fin 4) ^ 3]

omit [CharZero K] in
private theorem coprimeSample_shape : NCShape (coprimeSample K) := by
  have hx₀ : Pure (1, 0) (X (0 : Fin 4) : Poly K) := by
    simpa [varWt, wt] using (pure_X (K := K) 0)
  have hy₀ : Pure (1, 1) (X (2 : Fin 4) : Poly K) := by
    simpa [varWt, wt] using (pure_X (K := K) 2)
  intro i
  fin_cases i
  · exact pure_zero
  · exact hx₀.pow 2
  · exact pure_zero
  · exact pure_zero
  · exact hy₀.pow 3

private theorem expand_mul (p b : Poly L) :
    (∑ a : p.support, p.coeff a.val • (monomial a.val 1 * b)) = p * b := by
  rw [Finset.sum_coe_sort p.support (fun a => p.coeff a • (monomial a 1 * b))]
  simp only [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one, ← Finset.sum_mul]
  exact congrArg (· * b) p.as_sum.symm

omit [CharZero K] in
/-- At a generic norm-contact point, `Q₂ ≠ 0` and `IsRelPrime (A + B) Q₂`. -/
theorem generic_coprime {x : NCAxis → L} (hx : AlgebraicIndependent K x) :
    forms ncCol x 1 ≠ 0 ∧
      IsRelPrime (forms ncCol x 3 + forms ncCol x 4) (forms ncCol x 1) := by
  let t := Test.atPoint hx (entries ncCol (coprimeSample K))
  have hf := at_ncForms hx coprimeSample_shape
  have hh : t.Poly (forms ncCol x 1) (X 0 ^ 2) := hf 1
  have hb : t.Poly (forms ncCol x 3 + forms ncCol x 4) (X 2 ^ 3) := by
    simpa [coprimeSample] using t.poly_add (hf 3) (hf 4)
  have hn : forms ncCol x 1 ≠ 0 := t.poly_nonzero hh (pow_ne_zero 2 (X_ne_zero _))
  have hd : (forms ncCol x 1).IsHomogeneous 2 := homogeneous (ncForms_shape x 1)
  refine ⟨hn, ?_⟩
  rintro g ⟨q, hq⟩ ⟨p, hp⟩
  have hgp : g * p ≠ 0 := hp ▸ hn
  obtain ⟨hg, hp'⟩ := mul_ne_zero_iff.mp hgp
  have he := hd.totalDegree hn
  rw [hp, totalDegree_mul_of_isDomain hg hp'] at he
  by_cases h0 : g.totalDegree = 0
  · have hg0 := totalDegree_eq_zero_iff_eq_C.mp h0
    have hcoeff : g.coeff 0 ≠ 0 := fun hz => hg (hg0.trans (by rw [hz, map_zero]))
    exact hg0.symm ▸ (isUnit_iff_ne_zero.mpr hcoeff).map C
  · -- Show p = 0 using degree < 2 against monomials x₀² and y₀³
    exfalso
    apply hp'
    classical
    have hlt : p.totalDegree < 2 := by omega
    have hrel : p * (forms ncCol x 3 + forms ncCol x 4) = q * forms ncCol x 1 := by
      rw [hp, hq]; ring
    let n : Exp := Finsupp.single (2 : Fin 4) 3
    let m : Exp := Finsupp.single (0 : Fin 4) 2
    let a : p.support ⊕ q.support → Exp :=
      Sum.elim (fun u => u.val + n) (fun v => v.val + m)
    let f : p.support ⊕ q.support → Poly L :=
      Sum.elim (fun u => monomial u.val 1 * (forms ncCol x 3 + forms ncCol x 4))
        (fun v => monomial v.val 1 * forms ncCol x 1)
    let c : p.support ⊕ q.support → L :=
      Sum.elim (fun u => p.coeff u.val) (fun v => -q.coeff v.val)
    have hdisj (u : p.support) (v : q.support) : u.val + n ≠ v.val + m := by
      intro e
      have h1 := (le_degreeOf_of_mem_support 0 u.property).trans_lt
        ((degreeOf_le_totalDegree p 0).trans_lt hlt)
      have h2 := DFunLike.congr_fun e 0
      simp [n, m] at h2
      omega
    have ha : Function.Injective a := by
      intro i j h'
      cases i <;> cases j
      · exact congrArg Sum.inl (Subtype.ext (add_right_cancel h'))
      · exact (hdisj _ _ h').elim
      · exact (hdisj _ _ h'.symm).elim
      · exact congrArg Sum.inr (Subtype.ext (add_right_cancel h'))
    have hft (i) : t.Poly (f i) (monomial (a i) 1) := by
      cases i with
      | inl u =>
        change t.Poly (monomial u.val 1 * _) (monomial (u.val + n) 1)
        rw [show n = Finsupp.single (2 : Fin 4) 3 from rfl, monomial_add_single]
        exact t.poly_mul (t.poly_monomial _ t.ones) hb
      | inr v =>
        change t.Poly (monomial v.val 1 * _) (monomial (v.val + m) 1)
        rw [show m = Finsupp.single (0 : Fin 4) 2 from rfl, monomial_add_single]
        exact t.poly_mul (t.poly_monomial _ t.ones) hh
    have hc : ∑ i, c i • f i = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [f, c, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib]
      rw [expand_mul, expand_mul, hrel, add_neg_cancel]
    have hz := distinct t a ha f hft c hc
    ext u
    by_cases hu : u ∈ p.support
    · exact congrFun hz (Sum.inl ⟨u, hu⟩)
    · exact not_ne_iff.mp (mt mem_support_iff.mpr hu)

end GenericSpecializations

end

end FptNormContactSeed
