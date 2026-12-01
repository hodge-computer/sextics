import Proposal.FptGysinAlg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Algebraic Gysin–Carlson–Griffiths Binding Identities (`FptGysinBindAlg`)

This module establishes the four commutative- and exterior-algebra identities needed to evaluate
the Carlson–Griffiths cup product
`[M'] ⌣ π₂^* ω_R` on `U₁ ×_K T_K` purely algebraically:

1. **Five-Variable Weighted Exterior Algebra & 6-Index Plücker Identity (`eps5_plucker6`):**
   - `oneForm_mul_thetaFormVal`: for any horizontal 1-form `α = ∑ u_s dz_s` (`∑ v_m u_m = 0`),
     `α ∧ Θ_{ij} = u_j Φ_i - u_i Φ_j`.
   - `G_smul_phiFormVal_eq`: when `∑ v_m G_m = 0` and `∑ G_s dz_s = 0`, `G_i Φ_j = G_j Φ_i`.
   - `oneForm_mul_omegaFormVal`: `α ∧ (-(R g_i g_j) Θ_{ij}) = (R c_i g_i - R c_j g_j) (g_r Φ_r)`.
   - `oneForm_mul_phiFormVal_eq_zero` & `twoForm_mul_thetaFormVal_eq_zero`: algebraic top-degree
     collapse (`β ∧ Φ_r = 0` and `β₁ ∧ β₂ ∧ Θ_{ij} = 0` for all horizontal 1-forms `β, β₁, β₂`).
   - `totDiff_dt_smul_gr_phiFormVal`: `d(dt ∧ f g_r Φ_r) = 0` for every weight-0 function `f`.

2. **Exact `∂_t`-Contraction of `gysinA` and `gysinB`:**
   - `gysinA_mul_omegaFormVal`: `(gysinA f i j k) ∧ ω_{ab} = dt ∧ (R c_{ijk}(a) g_a - R c_{ijk}(b) g_b) (g_r Φ_r)`.
   - `gysinA_mul_phiFormVal_eq_zero`, `gysinB_mul_thetaFormVal_eq_zero`,
     `gysinB_mul_phiFormVal_eq_zero`: exact vanishing of all non-`(4,3)` cup-product components!

3. **Ambient 3-Cocycle `lambda3` and Coboundary `mu2`:**
   - `cGysinA_cech`: `δ(cGysinA)(i, j, k, l)(s) = lambda3(i, j, k, l) * G_s`!
   - `lambda3_add_cech_mu2`: `lambda3 + δ(mu2) = (∂_t f₁) * bridge6|_{Fin 5}`!

4. **Six-Open Artinian Bridge `bridge6`:**
   - Fully alternating `Fin 6` 3-cocycle `bridge6 f q5 w_u` of homogeneous weight `-9`,
   - `bridge6_cech`: all `6/6` five-tuple Čech identities vanish identically given
     `f₂ f₃ + f₀ f₄ + f₁ f₅ = 0` and `q₅ = f₃ - f₂ w_u`,
   - `bridge6_0154`: `bridge6 f q5 w_u 0 1 5 4 = f₃ / (f₀ f₁ q₅ f₄)`!
-/

set_option autoImplicit false

noncomputable section

namespace FptGysinBindAlg

open HodgeComputer.CechDeRham FptCech

universe u v

/-! ## Part 1: Five-Variable Weighted Exterior Algebra & Plücker Identity -/

section WeightedExt5

/-- Totally antisymmetric 5-index Levi-Civita tensor `eps5 : (Fin 5 → Fin 5) → ℤ`. -/
def eps5 (y : Fin 5 → Fin 5) : ℤ :=
  if h : Function.Bijective y then (Equiv.Perm.sign (Equiv.ofBijective y h) : ℤ) else 0

lemma eps5_of_not_injective {y : Fin 5 → Fin 5} (hy : ¬ Function.Injective y) : eps5 y = 0 := by
  unfold eps5
  exact dite_eq_right_iff.mpr fun hb => (hy hb.1).elim

lemma eps5_eq_zero_of_eq {y : Fin 5 → Fin 5} {a b : Fin 5} (hab : a ≠ b) (hy : y a = y b) :
    eps5 y = 0 :=
  eps5_of_not_injective fun hinj => hab (hinj hy)

lemma eps5_comp_perm (y : Fin 5 → Fin 5) (σ : Equiv.Perm (Fin 5)) :
    eps5 (y ∘ σ) = (Equiv.Perm.sign σ : ℤ) * eps5 y := by
  unfold eps5
  by_cases h : Function.Bijective y
  · have hσ : Function.Bijective (y ∘ σ) := h.comp σ.bijective
    simp only [hσ, h, ↓reduceDIte]
    have heq : Equiv.ofBijective (y ∘ σ) hσ = (Equiv.ofBijective y h) * σ := by
      ext i; rfl
    rw [heq, map_mul, Units.val_mul, mul_comm]
  · have hσ : ¬ Function.Bijective (y ∘ σ) := fun hb => by
      have : Function.Bijective ((y ∘ σ) ∘ σ.symm) := hb.comp σ.symm.bijective
      have heq : (y ∘ σ) ∘ σ.symm = y := by funext i; simp
      rw [heq] at this
      exact h this
    simp only [hσ, h, ↓reduceDIte, mul_zero]

lemma eps5_swap (y : Fin 5 → Fin 5) {a b : Fin 5} (hab : a ≠ b) :
    eps5 (y ∘ Equiv.swap a b) = -eps5 y := by
  rw [eps5_comp_perm, Equiv.Perm.sign_swap hab]
  simp

/-- Adjacent-transposition cycle `swap a (a+1) * ... * swap (a+k-1) (a+k)` on `Fin 5`. -/
private def cycleUp (a : ℕ) : ∀ (k : ℕ), a + k < 5 → Equiv.Perm (Fin 5)
  | 0, _ => 1
  | k + 1, hk => cycleUp a k (by omega) * Equiv.swap ⟨a + k, by omega⟩ ⟨a + k + 1, hk⟩

private lemma sign_cycleUp (a : ℕ) : ∀ (k : ℕ) (hk : a + k < 5),
    (Equiv.Perm.sign (cycleUp a k hk) : ℤ) = (-1 : ℤ) ^ k
  | 0, _ => by simp [cycleUp]
  | k + 1, hk => by
    have hne : (⟨a + k, by omega⟩ : Fin 5) ≠ ⟨a + k + 1, hk⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [cycleUp, map_mul, Units.val_mul, sign_cycleUp a k (by omega),
      Equiv.Perm.sign_swap hne]
    simp [pow_succ]

private lemma cycleUp_apply (a : ℕ) : ∀ (k : ℕ) (hk : a + k < 5) (j : Fin 5),
    (cycleUp a k hk j).1 =
      if j.1 < a then j.1
      else if j.1 < a + k then j.1 + 1
      else if j.1 = a + k then a
      else j.1
  | 0, _, j => by
    simp only [cycleUp, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs <;> omega
  | k + 1, hk, j => by
    rw [cycleUp, Equiv.Perm.mul_apply, cycleUp_apply a k (by omega)]
    have hj : (Equiv.swap (⟨a + k, by omega⟩ : Fin 5) ⟨a + k + 1, hk⟩ j).1 =
        if j.1 = a + k then a + k + 1 else if j.1 = a + k + 1 then a + k else j.1 := by
      by_cases h1 : j = ⟨a + k, by omega⟩
      · subst h1; simp
      · by_cases h2 : j = ⟨a + k + 1, hk⟩
        · subst h2; simp
        · have hv1 : j.1 ≠ a + k := fun h => h1 (Fin.ext h)
          have hv2 : j.1 ≠ a + k + 1 := fun h => h2 (Fin.ext h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp [hv1, hv2]
    rw [hj]
    split_ifs <;> omega

/-- **Six-Index Plücker Identity on `Fin 5`:** for any `a : Fin 6 → Fin 5` and any
vector `u : Fin 5 → A`, the alternating sum `∑ k : Fin 6, (-1)^k • (u (a k) * eps5 (a ∘ k.succAbove))`
vanishes identically! -/
theorem eps5_plucker6 {A : Type v} [CommRing A] (u : Fin 5 → A) (a : Fin 6 → Fin 5) :
    ∑ k : Fin 6, (-1 : ℤ) ^ (k : ℕ) • (u (a k) * (eps5 (a ∘ k.succAbove) : A)) = 0 := by
  have hcard : Fintype.card (Fin 5) < Fintype.card (Fin 6) := by decide
  obtain ⟨x₀, y₀, hne₀, hxy₀⟩ := Fintype.exists_ne_map_eq_of_card_lt a hcard
  have ⟨x, y, hlt, hxy⟩ : ∃ x y : Fin 6, x < y ∧ a x = a y := by
    rcases lt_or_gt_of_ne hne₀ with h | h
    · exact ⟨x₀, y₀, h, hxy₀⟩
    · exact ⟨y₀, x₀, h, hxy₀.symm⟩
  have hzero : ∀ k : Fin 6, k ≠ x → k ≠ y → eps5 (a ∘ k.succAbove) = 0 := by
    intro k hkx hky
    obtain ⟨ix, hix⟩ : ∃ i : Fin 5, k.succAbove i = x := by
      have : x ∈ Set.range k.succAbove := by rw [Fin.range_succAbove]; exact hkx.symm
      exact this
    obtain ⟨iy, hiy⟩ : ∃ i : Fin 5, k.succAbove i = y := by
      have : y ∈ Set.range k.succAbove := by rw [Fin.range_succAbove]; exact hky.symm
      exact this
    have hi_ne : ix ≠ iy := fun h => ne_of_lt hlt (by rw [← hix, ← hiy, h])
    exact eps5_eq_zero_of_eq hi_ne (by simp [Function.comp_apply, hix, hiy, hxy])
  have hpair : ∑ k : Fin 6, (-1 : ℤ) ^ (k : ℕ) • (u (a k) * (eps5 (a ∘ k.succAbove) : A)) =
      (-1 : ℤ) ^ (x : ℕ) • (u (a x) * (eps5 (a ∘ x.succAbove) : A)) +
      (-1 : ℤ) ^ (y : ℕ) • (u (a y) * (eps5 (a ∘ y.succAbove) : A)) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Fin 6)))]
    · rw [Finset.sum_pair (ne_of_lt hlt)]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hzero k hk.1 hk.2, Int.cast_zero, mul_zero, smul_zero]
  rw [hpair, ← hxy]
  let d : ℕ := y.1 - 1 - x.1
  have hxd : x.1 + d < 5 := by omega
  let σ : Equiv.Perm (Fin 5) := cycleUp x.1 d hxd
  have hcomp : a ∘ x.succAbove = (a ∘ y.succAbove) ∘ σ := by
    funext j
    simp only [Function.comp_apply]
    have hσ := cycleUp_apply x.1 d hxd j
    change a (x.succAbove j) = a (y.succAbove (σ j))
    by_cases h1 : j.1 < x.1
    · have hσj : (σ j).1 = j.1 := by dsimp only [σ]; rw [hσ]; simp [h1]
      have hx : (x.succAbove j).1 = j.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < x from h1)]; rfl
      have hy : (y.succAbove (σ j)).1 = j.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (show (σ j).castSucc < y by
          change (σ j).1 < y.1; omega)]
        exact hσj
      exact congrArg a (Fin.ext (hx.trans hy.symm))
    · by_cases h2 : j.1 < x.1 + d
      · have hσj : (σ j).1 = j.1 + 1 := by dsimp only [σ]; rw [hσ]; simp [h1, h2]
        have hx : (x.succAbove j).1 = j.1 + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (show x ≤ j.castSucc by
            change x.1 ≤ j.1; omega)]; rfl
        have hy : (y.succAbove (σ j)).1 = j.1 + 1 := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (show (σ j).castSucc < y by
            change (σ j).1 < y.1; omega)]
          exact hσj
        exact congrArg a (Fin.ext (hx.trans hy.symm))
      · by_cases h3 : j.1 = x.1 + d
        · have hσj : (σ j).1 = x.1 := by dsimp only [σ]; rw [hσ]; simp [h3]
          have hx : x.succAbove j = y := Fin.ext (by
            rw [Fin.succAbove_of_le_castSucc _ _ (show x ≤ j.castSucc by
              change x.1 ≤ j.1; omega)]
            change j.1 + 1 = y.1; omega)
          have hy : y.succAbove (σ j) = x := Fin.ext (by
            rw [Fin.succAbove_of_castSucc_lt _ _ (show (σ j).castSucc < y by
              change (σ j).1 < y.1; omega)]
            exact hσj)
          rw [hx, hy, hxy]
        · have hσj : (σ j).1 = j.1 := by dsimp only [σ]; rw [hσ]; simp [h1, h2, h3]
          have hx : (x.succAbove j).1 = j.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (show x ≤ j.castSucc by
              change x.1 ≤ j.1; omega)]; rfl
          have hy : (y.succAbove (σ j)).1 = j.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (show y ≤ (σ j).castSucc by
              change y.1 ≤ (σ j).1; omega)]
            change (σ j).1 + 1 = j.1 + 1; omega
          exact congrArg a (Fin.ext (hx.trans hy.symm))
  rw [hcomp, eps5_comp_perm, sign_cycleUp x.1 d hxd, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  have hmul : u (a x) * ((-1 : A) ^ d * (eps5 (a ∘ y.succAbove) : A)) =
      (-1 : ℤ) ^ d • (u (a x) * (eps5 (a ∘ y.succAbove) : A)) := by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; ring
  rw [hmul, ← mul_zsmul, ← pow_add, ← add_zsmul]
  have hpow : (-1 : ℤ) ^ (x.1 + d) + (-1 : ℤ) ^ y.1 = 0 := by
    have hy1 : y.1 = (x.1 + d) + 1 := by omega
    rw [hy1, pow_succ]; ring
  rw [hpow, zero_zsmul]

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- Ordered 2-form sum `∑_{a < b} c(a,b) • (ι ω_a * ι ω_b)` in `DeRhamAlg K A`. -/
def sumPairsVal (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) : DeRhamAlg K A :=
  ∑ a : Fin 5, ∑ b : Fin 5,
    if a < b then c a b • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0

/-- Ordered 3-form sum `∑_{p < q < r} c(p,q,r) • (ι ω_p * ι ω_q * ι ω_r)` in `DeRhamAlg K A`. -/
def sumTriplesVal (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    DeRhamAlg K A :=
  ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
    if p < q ∧ q < r then
      c p q r • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r))
    else 0

/-- Ordered 4-form sum `∑_{a < b < c < d} C(a,b,c,d) • (ι ω_a * ι ω_b * ι ω_c * ι ω_d)`. -/
def sumQuadsVal (C : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    DeRhamAlg K A :=
  ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
    if a < b ∧ b < c ∧ c < d then
      C a b c d •
        (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
          ExteriorAlgebra.ι A (ω c) * ExteriorAlgebra.ι A (ω d))
    else 0

/-- Weighted horizontal 3-form `Φ_r(v, ω) ∈ DeRhamAlg K A` (matches `FptCechOmegaLift.PhiForm`). -/
def phiFormVal (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) : DeRhamAlg K A :=
  sumTriplesVal (fun p q s => ∑ m : Fin 5, v m * (eps5 ![m, r, p, q, s] : A)) ω

/-- Weighted horizontal 2-form `Θ_{ij}(v, ω) ∈ DeRhamAlg K A` (matches `FptCechOmegaLift.ThetaForm`). -/
def thetaFormVal (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    DeRhamAlg K A :=
  sumPairsVal (fun a b => ∑ m : Fin 5, v m * (eps5 ![m, i, j, a, b] : A)) ω

/-- Euler-contracted 4-form `ι_E(vol₅) = ∑_{a<b<c<d} (∑_m v_m ε(m,a,b,c,d)) ω_a ω_b ω_c ω_d`. -/
def vol4EVal (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) : DeRhamAlg K A :=
  sumQuadsVal (fun a b c d => ∑ m : Fin 5, v m * (eps5 ![m, a, b, c, d] : A)) ω

/-- Coordinate-contracted 4-form `ι_{∂_r}(vol₅) = ∑_{a<b<c<d} ε(r,a,b,c,d) ω_a ω_b ω_c ω_d`. -/
def vol4RVal (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) : DeRhamAlg K A :=
  sumQuadsVal (fun a b c d => (eps5 ![r, a, b, c, d] : A)) ω

lemma sumTriplesVal_smul (a : A) (c : Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    a • sumTriplesVal (K := K) c ω = sumTriplesVal (fun p q r => a * c p q r) ω := by
  simp only [sumTriplesVal, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [smul_smul]

lemma sumTriplesVal_sub (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriplesVal (K := K) c₁ ω - sumTriplesVal c₂ ω =
      sumTriplesVal (fun p q r => c₁ p q r - c₂ p q r) ω := by
  simp only [sumTriplesVal, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [sub_smul]

lemma sumQuadsVal_smul (a : A) (C : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    a • sumQuadsVal (K := K) C ω = sumQuadsVal (fun p q r s => a * C p q r s) ω := by
  simp only [sumQuadsVal, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [smul_smul]

lemma sumQuadsVal_sub (C₁ C₂ : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    sumQuadsVal (K := K) C₁ ω - sumQuadsVal C₂ ω =
      sumQuadsVal (fun p q r s => C₁ p q r s - C₂ p q r s) ω := by
  simp only [sumQuadsVal, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [sub_smul]

/-- Wedge of a 1-form `∑ u_s ι(ω_s)` with `sumPairsVal c ω`. -/
lemma oneForm_mul_sumPairsVal (u : Fin 5 → A) (c : Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumPairsVal (K := K) c ω =
      sumTriplesVal (fun p q r => u p * c q r - u q * c p r + u r * c p q) ω := by
  unfold sumPairsVal
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ s a b : Fin 5,
      (u s • ExteriorAlgebra.ι A (ω s)) *
        (if a < b then c a b • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0) =
      (if s < a ∧ a < b then
          (u s * c a b) • (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b))
        else 0) +
      (if a < s ∧ s < b then
          (-(u s * c a b)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω b))
        else 0) +
      (if a < b ∧ b < s then
          (u s * c a b) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω s))
        else 0) := by
    intro s a b
    by_cases hab : a < b
    · rw [ite_eq_left_iff.mpr (fun h => (h hab).elim), Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, ← mul_assoc]
      rcases lt_trichotomy s a with hsa | rfl | has
      · have h0 : s < a ∧ a < b := ⟨hsa, hab⟩
        have h1 : ¬ (a < s ∧ s < b) := fun h => lt_asymm hsa h.1
        have h2 : ¬ (a < b ∧ b < s) := fun h => lt_asymm (lt_trans hsa hab) h.2
        rw [ite_eq_left_iff.mpr (fun h => (h h0).elim),
          ite_eq_right_iff.mpr (fun h => (h1 h).elim),
          ite_eq_right_iff.mpr (fun h => (h2 h).elim), add_zero, add_zero]
      · have h0 : ¬ (s < s ∧ s < b) := fun h => lt_irrefl _ h.1
        have h2 : ¬ (s < b ∧ b < s) := fun h => lt_asymm hab h.2
        simp only [h0, h2, ↓reduceIte, add_zero, ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]
      · rcases lt_trichotomy s b with hsb | rfl | hbs
        · have h0 : ¬ (s < a ∧ a < b) := fun h => lt_asymm has h.1
          have h1 : a < s ∧ s < b := ⟨has, hsb⟩
          have h2 : ¬ (a < b ∧ b < s) := fun h => lt_asymm hsb h.2
          rw [ite_eq_right_iff.mpr (fun h => (h0 h).elim),
            ite_eq_left_iff.mpr (fun h => (h h1).elim),
            ite_eq_right_iff.mpr (fun h => (h2 h).elim), zero_add, add_zero,
            ι_anticomm (ω s) (ω a), neg_mul, smul_neg, neg_smul]
        · have h0 : ¬ (s < a ∧ a < s) := fun h => lt_asymm has h.1
          have h1 : ¬ (a < s ∧ s < s) := fun h => lt_irrefl _ h.2
          simp only [h0, h1, ↓reduceIte, add_zero,
            ι_anticomm (ω s) (ω a), neg_mul, mul_assoc, ExteriorAlgebra.ι_sq_zero,
            mul_zero, neg_zero, smul_zero]
        · have h0 : ¬ (s < a ∧ a < b) := fun h => lt_asymm has h.1
          have h1 : ¬ (a < s ∧ s < b) := fun h => lt_asymm hbs h.2
          have h2 : a < b ∧ b < s := ⟨hab, hbs⟩
          rw [ite_eq_right_iff.mpr (fun h => (h0 h).elim),
            ite_eq_right_iff.mpr (fun h => (h1 h).elim),
            ite_eq_left_iff.mpr (fun h => (h h2).elim), zero_add, zero_add,
            ι_anticomm (ω s) (ω a), neg_mul, mul_assoc, ι_anticomm (ω s) (ω b),
            mul_neg, neg_neg, ← mul_assoc]
    · have h0 : ¬ (s < a ∧ a < b) := fun h => hab h.2
      have h1 : ¬ (a < s ∧ s < b) := fun h => hab (lt_trans h.1 h.2)
      have h2 : ¬ (a < b ∧ b < s) := fun h => hab h.1
      rw [ite_eq_right_iff.mpr (fun h => (hab h).elim), mul_zero,
        ite_eq_right_iff.mpr (fun h => (h0 h).elim),
        ite_eq_right_iff.mpr (fun h => (h1 h).elim),
        ite_eq_right_iff.mpr (fun h => (h2 h).elim), add_zero, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hS2 : (∑ s : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
        if a < s ∧ s < b then
          (-(u s * c a b)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω b))
        else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < r then
          (-(u q * c p r)) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r))
        else 0 := Finset.sum_comm
  have hS3 : (∑ s : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
        if a < b ∧ b < s then
          (u s * c a b) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω s))
        else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < r then
          (u r * c p q) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r))
        else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [hS2, hS3, sumTriplesVal]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [sub_eq_add_neg, add_smul]

/-- Wedge of a 1-form `∑ u_s ι(ω_s)` with `sumTriplesVal c ω`. -/
lemma oneForm_mul_sumTriplesVal (u : Fin 5 → A) (c : Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumTriplesVal (K := K) c ω =
      sumQuadsVal (fun a b p q =>
        u a * c b p q - u b * c a p q + u p * c a b q - u q * c a b p) ω := by
  unfold sumTriplesVal
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ s p q r : Fin 5,
      (u s • ExteriorAlgebra.ι A (ω s)) *
        (if p < q ∧ q < r then
          c p q r • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r))
        else 0) =
      (if s < p ∧ p < q ∧ q < r then
          (u s * c p q r) • (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω p) *
            ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r)) else 0) +
      (if p < s ∧ s < q ∧ q < r then
          (-(u s * c p q r)) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω s) *
            ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r)) else 0) +
      (if p < q ∧ q < s ∧ s < r then
          (u s * c p q r) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) *
            ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω r)) else 0) +
      (if p < q ∧ q < r ∧ r < s then
          (-(u s * c p q r)) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) *
            ExteriorAlgebra.ι A (ω r) * ExteriorAlgebra.ι A (ω s)) else 0) := by
    intro s p q r
    by_cases hpqr : p < q ∧ q < r
    · rcases hpqr with ⟨hpq, hqr⟩
      rw [ite_eq_left_iff.mpr (fun h => (h ⟨hpq, hqr⟩).elim), Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, ← mul_assoc, ← mul_assoc]
      rcases lt_trichotomy s p with hsp | rfl | hps
      · have h0 : s < p ∧ p < q ∧ q < r := ⟨hsp, hpq, hqr⟩
        have h1 : ¬ (p < s ∧ s < q ∧ q < r) := fun h => lt_asymm hsp h.1
        have h2 : ¬ (p < q ∧ q < s ∧ s < r) := fun h => lt_asymm (lt_trans hsp hpq) h.2.1
        have h3 : ¬ (p < q ∧ q < r ∧ r < s) := fun h =>
          lt_asymm (lt_trans (lt_trans hsp hpq) hqr) h.2.2
        rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h3),
          add_zero, add_zero, add_zero]
      · have h0 : ¬ (s < s ∧ s < q ∧ q < r) := fun h => lt_irrefl _ h.1
        have h2 : ¬ (s < q ∧ q < s ∧ s < r) := fun h => lt_asymm hpq h.2.1
        have h3 : ¬ (s < q ∧ q < r ∧ r < s) := fun h => lt_asymm (lt_trans hpq hqr) h.2.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h0),
          ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h3),
          add_zero, add_zero, add_zero,
          ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul, smul_zero]
      · rcases lt_trichotomy s q with hsq | rfl | hqs
        · have h0 : ¬ (s < p ∧ p < q ∧ q < r) := fun h => lt_asymm hps h.1
          have h1 : p < s ∧ s < q ∧ q < r := ⟨hps, hsq, hqr⟩
          have h2 : ¬ (p < q ∧ q < s ∧ s < r) := fun h => lt_asymm hsq h.2.1
          have h3 : ¬ (p < q ∧ q < r ∧ r < s) := fun h => lt_asymm (lt_trans hsq hqr) h.2.2
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h3),
            zero_add, add_zero, add_zero,
            ι_anticomm (ω s) (ω p), neg_mul, neg_mul, smul_neg, neg_smul]
        · have h0 : ¬ (s < p ∧ p < s ∧ s < r) := fun h => lt_asymm hps h.1
          have h1 : ¬ (p < s ∧ s < s ∧ s < r) := fun h => lt_irrefl _ h.2.1
          have h3 : ¬ (p < s ∧ s < r ∧ r < s) := fun h => lt_asymm hqr h.2.2
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h3),
            add_zero, add_zero, add_zero,
            ι_anticomm (ω s) (ω p), neg_mul, mul_assoc (ExteriorAlgebra.ι A (ω p)),
            ExteriorAlgebra.ι_sq_zero, mul_zero, neg_zero, zero_mul, smul_zero]
        · rcases lt_trichotomy s r with hsr | rfl | hrs
          · have h0 : ¬ (s < p ∧ p < q ∧ q < r) := fun h => lt_asymm hps h.1
            have h1 : ¬ (p < s ∧ s < q ∧ q < r) := fun h => lt_asymm hqs h.2.1
            have h2 : p < q ∧ q < s ∧ s < r := ⟨hpq, hqs, hsr⟩
            have h3 : ¬ (p < q ∧ q < r ∧ r < s) := fun h => lt_asymm hsr h.2.2
            rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1),
              ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_right_of_eq_false _ _ (eq_false h3),
              zero_add, zero_add, add_zero,
              ι_anticomm (ω s) (ω p), neg_mul, mul_assoc (ExteriorAlgebra.ι A (ω p)),
              ι_anticomm (ω s) (ω q), mul_neg, neg_neg, ← mul_assoc]
          · have h0 : ¬ (s < p ∧ p < q ∧ q < s) := fun h => lt_asymm hps h.1
            have h1 : ¬ (p < s ∧ s < q ∧ q < s) := fun h => lt_asymm hqs h.2.1
            have h2 : ¬ (p < q ∧ q < s ∧ s < s) := fun h => lt_irrefl _ h.2.2
            rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1),
              ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2),
              add_zero, add_zero, add_zero,
              ι_anticomm (ω s) (ω p), neg_mul, mul_assoc (ExteriorAlgebra.ι A (ω p)),
              ι_anticomm (ω s) (ω q), mul_neg, neg_neg, ← mul_assoc,
              mul_assoc (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q)),
              ExteriorAlgebra.ι_sq_zero, mul_zero, smul_zero]
          · have h0 : ¬ (s < p ∧ p < q ∧ q < r) := fun h => lt_asymm hps h.1
            have h1 : ¬ (p < s ∧ s < q ∧ q < r) := fun h => lt_asymm hqs h.2.1
            have h2 : ¬ (p < q ∧ q < s ∧ s < r) := fun h => lt_asymm hrs h.2.2
            have h3 : p < q ∧ q < r ∧ r < s := ⟨hpq, hqr, hrs⟩
            rw [ite_eq_right_iff.mpr (fun h => (h0 h).elim),
              ite_eq_right_iff.mpr (fun h => (h1 h).elim),
              ite_eq_right_iff.mpr (fun h => (h2 h).elim),
              ite_eq_left_iff.mpr (fun h => (h h3).elim),
              zero_add, zero_add, zero_add,
              ι_anticomm (ω s) (ω p), neg_mul, mul_assoc (ExteriorAlgebra.ι A (ω p)),
              ι_anticomm (ω s) (ω q), mul_neg, neg_neg, ← mul_assoc,
              mul_assoc (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q)),
              ι_anticomm (ω s) (ω r), mul_neg, ← mul_assoc, smul_neg, neg_smul]
    · have h0 : ¬ (s < p ∧ p < q ∧ q < r) := fun h => hpqr ⟨h.2.1, h.2.2⟩
      have h1 : ¬ (p < s ∧ s < q ∧ q < r) := fun h => hpqr ⟨lt_trans h.1 h.2.1, h.2.2⟩
      have h2 : ¬ (p < q ∧ q < s ∧ s < r) := fun h => hpqr ⟨h.1, lt_trans h.2.1 h.2.2⟩
      have h3 : ¬ (p < q ∧ q < r ∧ r < s) := fun h => hpqr ⟨h.1, h.2.1⟩
      rw [ite_eq_right_iff.mpr (fun h => (hpqr h).elim), mul_zero,
        ite_eq_right_iff.mpr (fun h => (h0 h).elim),
        ite_eq_right_iff.mpr (fun h => (h1 h).elim),
        ite_eq_right_iff.mpr (fun h => (h2 h).elim),
        ite_eq_right_iff.mpr (fun h => (h3 h).elim), add_zero, add_zero, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hS2 : (∑ s : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < s ∧ s < q ∧ q < r then
          (-(u s * c p q r)) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω s) *
            ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r)) else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5,
        if a < b ∧ b < p ∧ p < q then
          (-(u b * c a p q)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
            ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q)) else 0 := Finset.sum_comm
  have hS3 : (∑ s : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < s ∧ s < r then
          (u s * c p q r) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) *
            ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω r)) else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5,
        if a < b ∧ b < p ∧ p < q then
          (u p * c a b q) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
            ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q)) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hS4 : (∑ s : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < r ∧ r < s then
          (-(u s * c p q r)) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) *
            ExteriorAlgebra.ι A (ω r) * ExteriorAlgebra.ι A (ω s)) else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5,
        if a < b ∧ b < p ∧ p < q then
          (-(u q * c a b p)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
            ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [hS2, hS3, hS4, sumQuadsVal]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp [sub_eq_add_neg, add_smul]

/-- **Core Identity 1 (`α ∧ Θ_{ij} = u_j Φ_i - u_i Φ_j`):**
For any horizontal 1-form `∑ u_s ι(ω_s)` (`∑ v_m u_m = 0`), wedging with `Θ_{ij}` yields
`u_j • Φ_i - u_i • Φ_j`! -/
theorem oneForm_mul_thetaFormVal {v u : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvu : ∑ m : Fin 5, v m * u m = 0) (i j : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j =
      u j • phiFormVal v ω i - u i • phiFormVal v ω j := by
  rw [thetaFormVal, oneForm_mul_sumPairsVal, phiFormVal, phiFormVal,
    sumTriplesVal_smul, sumTriplesVal_smul, sumTriplesVal_sub]
  congr 1; funext p q r
  have hpl : ∀ m : Fin 5,
      u m * (eps5 ![i, j, p, q, r] : A) - u i * (eps5 ![m, j, p, q, r] : A) +
      u j * (eps5 ![m, i, p, q, r] : A) - u p * (eps5 ![m, i, j, q, r] : A) +
      u q * (eps5 ![m, i, j, p, r] : A) - u r * (eps5 ![m, i, j, p, q] : A) = 0 := by
    intro m
    have h := eps5_plucker6 u ![m, i, j, p, q, r]
    rw [Fin.sum_univ_six] at h
    have h0 : ![m, i, j, p, q, r] ∘ (0 : Fin 6).succAbove = ![i, j, p, q, r] := by
      funext k; fin_cases k <;> rfl
    have h1 : ![m, i, j, p, q, r] ∘ (1 : Fin 6).succAbove = ![m, j, p, q, r] := by
      funext k; fin_cases k <;> rfl
    have h2 : ![m, i, j, p, q, r] ∘ (2 : Fin 6).succAbove = ![m, i, p, q, r] := by
      funext k; fin_cases k <;> rfl
    have h3 : ![m, i, j, p, q, r] ∘ (3 : Fin 6).succAbove = ![m, i, j, q, r] := by
      funext k; fin_cases k <;> rfl
    have h4 : ![m, i, j, p, q, r] ∘ (4 : Fin 6).succAbove = ![m, i, j, p, r] := by
      funext k; fin_cases k <;> rfl
    have h5 : ![m, i, j, p, q, r] ∘ (5 : Fin 6).succAbove = ![m, i, j, p, q] := by
      funext k; fin_cases k <;> rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).1 = 3 by rfl,
      show (4 : Fin 6).1 = 4 by rfl, show (5 : Fin 6).1 = 5 by rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h0, h1, h2, h3, h4, h5] at h
    simpa only [pow_zero, pow_one, one_zsmul, neg_smul, ← sub_eq_add_neg,
      show ((-1 : ℤ) ^ 2) = 1 by decide, show ((-1 : ℤ) ^ 3) = -1 by decide,
      show ((-1 : ℤ) ^ 4) = 1 by decide, show ((-1 : ℤ) ^ 5) = -1 by decide] using h
  have hsum : ∑ m : Fin 5, v m * (
      u m * (eps5 ![i, j, p, q, r] : A) - u i * (eps5 ![m, j, p, q, r] : A) +
      u j * (eps5 ![m, i, p, q, r] : A) - u p * (eps5 ![m, i, j, q, r] : A) +
      u q * (eps5 ![m, i, j, p, r] : A) - u r * (eps5 ![m, i, j, p, q] : A)) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [hpl m, mul_zero]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hterm0 : ∑ m : Fin 5, v m * (u m * (eps5 ![i, j, p, q, r] : A)) = 0 := by
    have : ∑ m : Fin 5, v m * (u m * (eps5 ![i, j, p, q, r] : A)) =
        (∑ m : Fin 5, v m * u m) * (eps5 ![i, j, p, q, r] : A) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [this, hvu, zero_mul]
  rw [hterm0, zero_sub] at hsum
  have hf : ∀ (c : A) (g : Fin 5 → A),
      ∑ m : Fin 5, v m * (c * g m) = c * ∑ m : Fin 5, v m * g m := fun c g => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  simp only [hf] at hsum
  linear_combination -hsum

/-- **Core Identity 2 (`G_i Φ_j = G_j Φ_i`):**
Immediate corollary of `oneForm_mul_thetaFormVal` for `u = G` when `∑ G_s ω_s = 0`. -/
theorem G_smul_phiFormVal_eq {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j : Fin 5) :
    G i • phiFormVal (K := K) v ω j = G j • phiFormVal v ω i := by
  have h1 := oneForm_mul_thetaFormVal (K := K) (ω := ω) hvG i j
  have hzero : (∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s)) = 0 := by
    have : ∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s) = ExteriorAlgebra.ι A (∑ s : Fin 5, G s • ω s) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm
    rw [this, hGω, map_zero]
  rw [hzero, zero_mul] at h1
  exact sub_eq_zero.mp h1.symm |>.symm

/-- **Core Identity 3 (`G_r • (α ∧ Θ_{ij}) = (G_i c_j - G_j c_i) • Φ_r`):** -/
theorem G_smul_oneForm_mul_thetaFormVal {v G c : Fin 5 → A}
    {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j r : Fin 5) :
    G r • ((∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j) =
      (G i * c j - G j * c i) • phiFormVal v ω r := by
  rw [oneForm_mul_thetaFormVal hvc i j, smul_sub, smul_smul, smul_smul, mul_comm (G r) (c j),
    mul_comm (G r) (c i), ← smul_smul, ← smul_smul,
    G_smul_phiFormVal_eq hvG hGω r i, G_smul_phiFormVal_eq hvG hGω r j,
    smul_smul, smul_smul, mul_comm (c j) (G i), mul_comm (c i) (G j), sub_smul]

/-- **Core Identity 4 (Exact Carlson–Griffiths Split):**
For `ω_{ij} = -(R g_i g_j) • Θ_{ij}` and any horizontal 1-form `α = ∑ c_s ι(ω_s)`:
`α * (-(R g_i g_j) • Θ_{ij}) = (R c_i g_i - R c_j g_j) • (g_r • Φ_r)`! -/
theorem oneForm_mul_omegaFormVal {v G c : Fin 5 → A}
    {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (i j r : Fin 5) (R gi gj gr : A)
    (hgi : gi * G i = 1) (hgj : gj * G j = 1) (hgr : gr * G r = 1) :
    (∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) *
        ((-(R * gi * gj)) • thetaFormVal (K := K) v ω i j) =
      (R * c i * gi - R * c j * gj) • (gr • phiFormVal v ω r) := by
  have h1 := G_smul_oneForm_mul_thetaFormVal (K := K) hvG hvc hGω i j r
  have h2 := congrArg (fun x => (-(R * gi * gj * gr)) • x) h1
  rw [smul_smul, smul_smul] at h2
  have hlhs : -(R * gi * gj * gr) * G r = -(R * gi * gj) := by
    linear_combination -(R * gi * gj) * hgr
  have hrhs : -(R * gi * gj * gr) * (G i * c j - G j * c i) =
      (R * c i * gi - R * c j * gj) * gr := by
    linear_combination -(R * c j * gj * gr) * hgi + (R * c i * gi * gr) * hgj
  rw [hlhs, hrhs, ← smul_smul] at h2
  rw [Algebra.mul_smul_comm]
  exact h2

/-- **Core Identity 5 (`(∑ u_s ι(ω_s)) * Φ_r = u_r • vol4_E - (v · u) • vol4_r`):** -/
theorem oneForm_mul_phiFormVal (v u : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * phiFormVal (K := K) v ω r =
      u r • vol4EVal v ω - (∑ m : Fin 5, v m * u m) • vol4RVal ω r := by
  rw [phiFormVal, oneForm_mul_sumTriplesVal, vol4EVal, vol4RVal,
    sumQuadsVal_smul, sumQuadsVal_smul, sumQuadsVal_sub]
  congr 1; funext a b c d
  have hpl : ∀ m : Fin 5,
      u m * (eps5 ![r, a, b, c, d] : A) - u r * (eps5 ![m, a, b, c, d] : A) +
      u a * (eps5 ![m, r, b, c, d] : A) - u b * (eps5 ![m, r, a, c, d] : A) +
      u c * (eps5 ![m, r, a, b, d] : A) - u d * (eps5 ![m, r, a, b, c] : A) = 0 := by
    intro m
    have h := eps5_plucker6 u ![m, r, a, b, c, d]
    rw [Fin.sum_univ_six] at h
    have h0 : ![m, r, a, b, c, d] ∘ (0 : Fin 6).succAbove = ![r, a, b, c, d] := by
      funext k; fin_cases k <;> rfl
    have h1 : ![m, r, a, b, c, d] ∘ (1 : Fin 6).succAbove = ![m, a, b, c, d] := by
      funext k; fin_cases k <;> rfl
    have h2 : ![m, r, a, b, c, d] ∘ (2 : Fin 6).succAbove = ![m, r, b, c, d] := by
      funext k; fin_cases k <;> rfl
    have h3 : ![m, r, a, b, c, d] ∘ (3 : Fin 6).succAbove = ![m, r, a, c, d] := by
      funext k; fin_cases k <;> rfl
    have h4 : ![m, r, a, b, c, d] ∘ (4 : Fin 6).succAbove = ![m, r, a, b, d] := by
      funext k; fin_cases k <;> rfl
    have h5 : ![m, r, a, b, c, d] ∘ (5 : Fin 6).succAbove = ![m, r, a, b, c] := by
      funext k; fin_cases k <;> rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).1 = 3 by rfl,
      show (4 : Fin 6).1 = 4 by rfl, show (5 : Fin 6).1 = 5 by rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h0, h1, h2, h3, h4, h5] at h
    simpa only [pow_zero, pow_one, one_zsmul, neg_smul, ← sub_eq_add_neg,
      show ((-1 : ℤ) ^ 2) = 1 by decide, show ((-1 : ℤ) ^ 3) = -1 by decide,
      show ((-1 : ℤ) ^ 4) = 1 by decide, show ((-1 : ℤ) ^ 5) = -1 by decide] using h
  have hsum : ∑ m : Fin 5, v m * (
      u m * (eps5 ![r, a, b, c, d] : A) - u r * (eps5 ![m, a, b, c, d] : A) +
      u a * (eps5 ![m, r, b, c, d] : A) - u b * (eps5 ![m, r, a, c, d] : A) +
      u c * (eps5 ![m, r, a, b, d] : A) - u d * (eps5 ![m, r, a, b, c] : A)) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [hpl m, mul_zero]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hf : ∀ (k : A) (g : Fin 5 → A),
      ∑ m : Fin 5, v m * (k * g m) = k * ∑ m : Fin 5, v m * g m := fun k g => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  have hf0 : ∑ m : Fin 5, v m * (u m * (eps5 ![r, a, b, c, d] : A)) =
      (∑ m : Fin 5, v m * u m) * (eps5 ![r, a, b, c, d] : A) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hf0] at hsum
  simp only [hf] at hsum
  linear_combination hsum

/-- On any chart where `G_r` is a unit, the 4-form `vol4_E` vanishes identically! -/
theorem vol4EVal_eq_zero_of_unit {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) :
    vol4EVal (K := K) v ω = 0 := by
  have h1 := oneForm_mul_phiFormVal (K := K) v G ω r
  have hzero : (∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s)) = 0 := by
    have : ∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s) = ExteriorAlgebra.ι A (∑ s : Fin 5, G s • ω s) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm
    rw [this, hGω, map_zero]
  rw [hzero, zero_mul, hvG, zero_smul, sub_zero] at h1
  have h2 := congrArg (fun x => gr • x) h1.symm
  rw [smul_smul, hgr, one_smul, smul_zero] at h2
  exact h2

/-- **Top-Degree Algebraic Collapse I:** any horizontal 1-form wedged with `Φ_s` vanishes! -/
theorem oneForm_mul_phiFormVal_eq_zero {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) (s : Fin 5) :
    (∑ m : Fin 5, c m • ExteriorAlgebra.ι A (ω m)) * phiFormVal (K := K) v ω s = 0 := by
  rw [oneForm_mul_phiFormVal, vol4EVal_eq_zero_of_unit hvG hGω r gr hgr, hvc,
    smul_zero, zero_smul, sub_zero]

/-- **Top-Degree Algebraic Collapse II:** any two horizontal 1-forms wedged with `Θ_{ij}` vanish! -/
theorem twoForm_mul_thetaFormVal_eq_zero {v G c₁ c₂ : Fin 5 → A}
    {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc₁ : ∑ m : Fin 5, v m * c₁ m = 0)
    (hvc₂ : ∑ m : Fin 5, v m * c₂ m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) (i j : Fin 5) :
    (∑ m : Fin 5, c₁ m • ExteriorAlgebra.ι A (ω m)) *
      (∑ m : Fin 5, c₂ m • ExteriorAlgebra.ι A (ω m)) *
      thetaFormVal (K := K) v ω i j = 0 := by
  rw [mul_assoc, oneForm_mul_thetaFormVal hvc₂ i j, mul_sub, Algebra.mul_smul_comm,
    Algebra.mul_smul_comm, oneForm_mul_phiFormVal_eq_zero hvG hvc₁ hGω r gr hgr i,
    oneForm_mul_phiFormVal_eq_zero hvG hvc₁ hGω r gr hgr j, smul_zero, smul_zero, sub_zero]

/-- Exterior derivative of `Φ_r(w • z, dz)` for ANY weight vector `wt : Fin 5 → ℕ`:
`d(Φ_r) = -(∑_{m ≠ r} wt m) • vol4_r`. -/
theorem totDiff_phiFormVal (wt : Fin 5 → ℕ) (z : Fin 5 → A) (r : Fin 5) :
    deRhamTotalDiff K A (phiFormVal (fun m => (wt m : A) * z m)
        (fun s => KaehlerDifferential.D K A (z s)) r) =
      -((∑ m : Fin 5, (wt m : A)) - (wt r : A)) •
        vol4RVal (fun s => KaehlerDifferential.D K A (z s)) r := by
  unfold phiFormVal sumTriplesVal
  rw [map_sum]
  have hterm : ∀ p q s : Fin 5,
      deRhamTotalDiff K A (if p < q ∧ q < s then
          (∑ m : Fin 5, (wt m : A) * z m * (eps5 ![m, r, p, q, s] : A)) •
            (dA (K := K) (z p) * dA (z q) * dA (z s)) else 0) =
      if p < q ∧ q < s then
        (∑ m : Fin 5, ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) • dA (K := K) (z m)) *
          (dA (z p) * dA (z q) * dA (z s)) else 0 := by
    intro p q s
    split_ifs with h
    · rw [deRhamTotalDiff_smul]
      have hdz : deRhamTotalDiff K A (dA (K := K) (z p) * dA (z q) * dA (z s)) = 0 := by
        rw [mul_assoc, dA, deRhamTotalDiff_ι_mul, dA, deRhamTotalDiff_ι_mul,
          ← dA, deRhamTotalDiff_dA, ← dA, deRhamTotalDiff_dA, deRhamTotalDiff_dA]
        simp
      rw [hdz, smul_zero, add_zero]
      congr 1
      have hdsum : ∀ (S : Finset (Fin 5)) (g : Fin 5 → A),
          dA (K := K) (∑ m ∈ S, g m) = ∑ m ∈ S, dA (g m) := fun S g => by
        unfold dA; rw [map_sum, map_sum]
      rw [hdsum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc : dA (K := K) ((wt m : A) * z m * (eps5 ![m, r, p, q, s] : A)) =
          ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) • dA (z m) := by
        have : (wt m : A) * z m * (eps5 ![m, r, p, q, s] : A) =
            algebraMap K A ((wt m : K) * (eps5 ![m, r, p, q, s] : K)) * z m := by
          simp only [map_mul, map_natCast, map_intCast]; ring
        rw [this, dA_mul, dA_algebraMap, smul_zero, add_zero]
        simp only [map_mul, map_natCast, map_intCast]
      exact hc
    · rw [map_zero]
  simp only [map_sum]
  have hrewrite :
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        deRhamTotalDiff K A (if p < q ∧ q < s then
          (∑ m : Fin 5, (wt m : A) * z m * (eps5 ![m, r, p, q, s] : A)) •
            (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
              ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
              ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) else 0)) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        if p < q ∧ q < s then
          (∑ m : Fin 5, ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) • dA (K := K) (z m)) *
            (dA (z p) * dA (z q) * dA (z s)) else 0 :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => hterm p q s
  rw [hrewrite]
  -- Now compare coefficient-by-coefficient on each ordered 4-tuple (a < b < c < d):
  have hcoeff : ∀ (a b c d : Fin 5), a < b → b < c → c < d →
      (wt a : A) * (eps5 ![a, r, b, c, d] : A) -
      (wt b : A) * (eps5 ![b, r, a, c, d] : A) +
      (wt c : A) * (eps5 ![c, r, a, b, d] : A) -
      (wt d : A) * (eps5 ![d, r, a, b, c] : A) =
      -((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * (eps5 ![r, a, b, c, d] : A) := by
    intro a b c d hab hbc hcd
    have h1 : eps5 ![a, r, b, c, d] = -eps5 ![r, a, b, c, d] := by
      have : ![a, r, b, c, d] = ![r, a, b, c, d] ∘ Equiv.swap 0 1 := by
        funext k; fin_cases k <;> rfl
      rw [this, eps5_swap _ (by decide)]
    have h2 : eps5 ![b, r, a, c, d] = eps5 ![r, a, b, c, d] := by
      have : ![b, r, a, c, d] = (![r, a, b, c, d] ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 2 := by
        funext k; fin_cases k <;> rfl
      rw [this, eps5_swap _ (by decide), eps5_swap _ (by decide), neg_neg]
    have h3 : eps5 ![c, r, a, b, d] = -eps5 ![r, a, b, c, d] := by
      have : ![c, r, a, b, d] =
          ((![r, a, b, c, d] ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 3 := by
        funext k; fin_cases k <;> rfl
      rw [this, eps5_swap _ (by decide), eps5_swap _ (by decide), eps5_swap _ (by decide), neg_neg]
    have h4 : eps5 ![d, r, a, b, c] = eps5 ![r, a, b, c, d] := by
      have : ![d, r, a, b, c] =
          (((![r, a, b, c, d] ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 3) ∘
            Equiv.swap 0 4 := by
        funext k; fin_cases k <;> rfl
      rw [this, eps5_swap _ (by decide), eps5_swap _ (by decide),
        eps5_swap _ (by decide), eps5_swap _ (by decide), neg_neg, neg_neg]
    rw [h1, h2, h3, h4]
    by_cases hr : r = a ∨ r = b ∨ r = c ∨ r = d
    · have hzero : eps5 ![r, a, b, c, d] = 0 := by
        rcases hr with rfl | rfl | rfl | rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) rfl
      simp [hzero]
    · push Not at hr
      rcases hr with ⟨hra, hrb, hrc, hrd⟩
      have hc_not : c ∉ ({d} : Finset (Fin 5)) := by simp [ne_of_lt hcd]
      have hb_not : b ∉ ({c, d} : Finset (Fin 5)) := by
        simp [ne_of_lt hbc, ne_of_lt (lt_trans hbc hcd)]
      have ha_not : a ∉ ({b, c, d} : Finset (Fin 5)) := by
        simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc),
          ne_of_lt (lt_trans (lt_trans hab hbc) hcd)]
      have hr_not : r ∉ ({a, b, c, d} : Finset (Fin 5)) := by simp [hra, hrb, hrc, hrd]
      have huniv : ({r, a, b, c, d} : Finset (Fin 5)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem hr_not, Finset.card_insert_of_notMem ha_not,
          Finset.card_insert_of_notMem hb_not, Finset.card_insert_of_notMem hc_not,
          Finset.card_singleton]
        decide
      have hsum_wt : ∑ m : Fin 5, (wt m : A) =
          (wt r : A) + (wt a : A) + (wt b : A) + (wt c : A) + (wt d : A) := by
        rw [← huniv, Finset.sum_insert hr_not, Finset.sum_insert ha_not,
          Finset.sum_insert hb_not, Finset.sum_insert hc_not, Finset.sum_singleton]
        ring
      rw [hsum_wt]; simp only [Int.cast_neg]; ring
  -- Expand the sum over (p,q,s) and m into the 4-tuple sum (same 4-way reindexing as oneForm_mul_sumTriplesVal):
  have hexp : ∀ p q s : Fin 5,
      (if p < q ∧ q < s then
        (∑ m : Fin 5, ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) • dA (K := K) (z m)) *
          (dA (z p) * dA (z q) * dA (z s)) else 0) =
      ∑ m : Fin 5,
        ((if m < p ∧ p < q ∧ q < s then
            ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) • (dA (K := K) (z m) * dA (z p) * dA (z q) * dA (z s)) else 0) +
        (if p < m ∧ m < q ∧ q < s then
            (-((wt m : A) * (eps5 ![m, r, p, q, s] : A))) • (dA (K := K) (z p) * dA (z m) * dA (z q) * dA (z s)) else 0) +
        (if p < q ∧ q < m ∧ m < s then
            ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) • (dA (K := K) (z p) * dA (z q) * dA (z m) * dA (z s)) else 0) +
        (if p < q ∧ q < s ∧ s < m then
            (-((wt m : A) * (eps5 ![m, r, p, q, s] : A))) • (dA (K := K) (z p) * dA (z q) * dA (z s) * dA (z m)) else 0)) := by
    intro p q s
    by_cases hpqs : p < q ∧ q < s
    · rcases hpqs with ⟨hpq, hqs⟩
      rw [ite_eq_left_iff.mpr (fun h => (h ⟨hpq, hqs⟩).elim), Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_mul_assoc, ← mul_assoc, ← mul_assoc]
      rcases lt_trichotomy m p with hmp | rfl | hpm
      · have h0 : m < p ∧ p < q ∧ q < s := ⟨hmp, hpq, hqs⟩
        have h1 : ¬ (p < m ∧ m < q ∧ q < s) := fun h => lt_asymm hmp h.1
        have h2 : ¬ (p < q ∧ q < m ∧ m < s) := fun h => lt_asymm (lt_trans hmp hpq) h.2.1
        have h3 : ¬ (p < q ∧ q < s ∧ s < m) := fun h =>
          lt_asymm (lt_trans (lt_trans hmp hpq) hqs) h.2.2
        rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h3),
          add_zero, add_zero, add_zero]
      · have h0 : ¬ (m < m ∧ m < q ∧ q < s) := fun h => lt_irrefl _ h.1
        have h2 : ¬ (m < q ∧ q < m ∧ m < s) := fun h => lt_asymm hpq h.2.1
        have h3 : ¬ (m < q ∧ q < s ∧ s < m) := fun h => lt_asymm (lt_trans hpq hqs) h.2.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h0),
          ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h3),
          add_zero, add_zero, add_zero, dA_sq, zero_mul, zero_mul, smul_zero]
      · rcases lt_trichotomy m q with hmq | rfl | hqm
        · have h0 : ¬ (m < p ∧ p < q ∧ q < s) := fun h => lt_asymm hpm h.1
          have h1 : p < m ∧ m < q ∧ q < s := ⟨hpm, hmq, hqs⟩
          have h2 : ¬ (p < q ∧ q < m ∧ m < s) := fun h => lt_asymm hmq h.2.1
          have h3 : ¬ (p < q ∧ q < s ∧ s < m) := fun h => lt_asymm (lt_trans hmq hqs) h.2.2
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h3),
            zero_add, add_zero, add_zero,
            dA_anticomm (z m) (z p), neg_mul, neg_mul, smul_neg, neg_smul]
        · have h0 : ¬ (m < p ∧ p < m ∧ m < s) := fun h => lt_asymm hpm h.1
          have h1 : ¬ (p < m ∧ m < m ∧ m < s) := fun h => lt_irrefl _ h.2.1
          have h3 : ¬ (p < m ∧ m < s ∧ s < m) := fun h => lt_asymm hqs h.2.2
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h3),
            add_zero, add_zero, add_zero,
            dA_anticomm (z m) (z p), neg_mul, mul_assoc (dA (K := K) (z p)),
            dA_sq, mul_zero, neg_zero, zero_mul, smul_zero]
        · rcases lt_trichotomy m s with hms | rfl | hsm
          · have h0 : ¬ (m < p ∧ p < q ∧ q < s) := fun h => lt_asymm hpm h.1
            have h1 : ¬ (p < m ∧ m < q ∧ q < s) := fun h => lt_asymm hqm h.2.1
            have h2 : p < q ∧ q < m ∧ m < s := ⟨hpq, hqm, hms⟩
            have h3 : ¬ (p < q ∧ q < s ∧ s < m) := fun h => lt_asymm hms h.2.2
            rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1),
              ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_right_of_eq_false _ _ (eq_false h3),
              zero_add, zero_add, add_zero,
              dA_anticomm (z m) (z p), neg_mul, mul_assoc (dA (K := K) (z p)),
              dA_anticomm (z m) (z q), mul_neg, neg_neg, ← mul_assoc]
          · have h0 : ¬ (m < p ∧ p < q ∧ q < m) := fun h => lt_asymm hpm h.1
            have h1 : ¬ (p < m ∧ m < q ∧ q < m) := fun h => lt_asymm hqm h.2.1
            have h2 : ¬ (p < q ∧ q < m ∧ m < m) := fun h => lt_irrefl _ h.2.2
            rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1),
              ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2),
              add_zero, add_zero, add_zero,
              dA_anticomm (z m) (z p), neg_mul, mul_assoc (dA (K := K) (z p)),
              dA_anticomm (z m) (z q), mul_neg, neg_neg, ← mul_assoc,
              mul_assoc (dA (K := K) (z p) * dA (z q)), dA_sq, mul_zero, smul_zero]
          · have h0 : ¬ (m < p ∧ p < q ∧ q < s) := fun h => lt_asymm hpm h.1
            have h1 : ¬ (p < m ∧ m < q ∧ q < s) := fun h => lt_asymm hqm h.2.1
            have h2 : ¬ (p < q ∧ q < m ∧ m < s) := fun h => lt_asymm hsm h.2.2
            have h3 : p < q ∧ q < s ∧ s < m := ⟨hpq, hqs, hsm⟩
            rw [ite_eq_right_iff.mpr (fun h => (h0 h).elim),
              ite_eq_right_iff.mpr (fun h => (h1 h).elim),
              ite_eq_right_iff.mpr (fun h => (h2 h).elim),
              ite_eq_left_iff.mpr (fun h => (h h3).elim),
              zero_add, zero_add, zero_add,
              dA_anticomm (z m) (z p), neg_mul, mul_assoc (dA (K := K) (z p)),
              dA_anticomm (z m) (z q), mul_neg, neg_neg, ← mul_assoc,
              mul_assoc (dA (K := K) (z p) * dA (z q)),
              dA_anticomm (z m) (z s), mul_neg, ← mul_assoc, smul_neg, neg_smul]
    · rw [ite_eq_right_iff.mpr (fun h => (hpqs h).elim)]
      symm; refine Finset.sum_eq_zero fun m _ => ?_
      have h0 : ¬ (m < p ∧ p < q ∧ q < s) := fun h => hpqs ⟨h.2.1, h.2.2⟩
      have h1 : ¬ (p < m ∧ m < q ∧ q < s) := fun h => hpqs ⟨lt_trans h.1 h.2.1, h.2.2⟩
      have h2 : ¬ (p < q ∧ q < m ∧ m < s) := fun h => hpqs ⟨h.1, lt_trans h.2.1 h.2.2⟩
      have h3 : ¬ (p < q ∧ q < s ∧ s < m) := fun h => hpqs ⟨h.1, h.2.1⟩
      simp [h0, h1, h2, h3]
  simp_rw [hexp, Finset.sum_add_distrib]
  -- Move `m` out to its sorted position in each of the 4 sums:
  have hM1 : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, ∑ m : Fin 5,
        if m < p ∧ p < q ∧ q < s then
          ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) •
            (dA (K := K) (z m) * dA (z p) * dA (z q) * dA (z s)) else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        if a < b ∧ b < c ∧ c < d then
          ((wt a : A) * (eps5 ![a, r, b, c, d] : A)) •
            (dA (K := K) (z a) * dA (z b) * dA (z c) * dA (z d)) else 0 := by
    calc _ = ∑ p : Fin 5, ∑ q : Fin 5, ∑ m : Fin 5, ∑ s : Fin 5, _ :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ p : Fin 5, ∑ m : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, _ :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hM2 : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, ∑ m : Fin 5,
        if p < m ∧ m < q ∧ q < s then
          (-((wt m : A) * (eps5 ![m, r, p, q, s] : A))) •
            (dA (K := K) (z p) * dA (z m) * dA (z q) * dA (z s)) else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        if a < b ∧ b < c ∧ c < d then
          (-((wt b : A) * (eps5 ![b, r, a, c, d] : A))) •
            (dA (K := K) (z a) * dA (z b) * dA (z c) * dA (z d)) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    calc _ = ∑ q : Fin 5, ∑ m : Fin 5, ∑ s : Fin 5, _ :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hM3 : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, ∑ m : Fin 5,
        if p < q ∧ q < m ∧ m < s then
          ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) •
            (dA (K := K) (z p) * dA (z q) * dA (z m) * dA (z s)) else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        if a < b ∧ b < c ∧ c < d then
          ((wt c : A) * (eps5 ![c, r, a, b, d] : A)) •
            (dA (K := K) (z a) * dA (z b) * dA (z c) * dA (z d)) else 0 := by
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [hM1, hM2, hM3, vol4RVal, sumQuadsVal_smul, sumQuadsVal]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs with h
  · rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
    simpa only [sub_eq_add_neg] using hcoeff a b c d h.1 h.2.1 h.2.2
  · simp

/-- **Closedness of Weight-0 Top Forms (`d(dt ∧ (f g_r) • Φ_r) = 0`):**
For ANY weight-0 function `f` (`df = ft • dt + ∑ fz_s dz_s`, `∑ wt_m z_m fz_m = 0`),
the 4-form `dt ∧ (f * g_r) • Φ_r` is strictly `deRhamTotalDiff`-closed! -/
theorem totDiff_dt_smul_gr_phiFormVal (wt : Fin 5 → ℕ) (z G dGr fz : Fin 5 → A)
    (t f ft gr : A) (r : Fin 5)
    (hvG : ∑ m : Fin 5, (wt m : A) * z m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (hgr : gr * G r = 1)
    (hDGr : KaehlerDifferential.D K A (G r) =
      ∑ s : Fin 5, dGr s • KaehlerDifferential.D K A (z s))
    (heuler_Gr : ∑ m : Fin 5, (wt m : A) * z m * dGr m =
      ((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r)
    (hDf : KaehlerDifferential.D K A f =
      ft • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz s • KaehlerDifferential.D K A (z s))
    (heuler_f : ∑ m : Fin 5, (wt m : A) * z m * fz m = 0) :
    deRhamTotalDiff K A
      (dA (K := K) t *
        ((f * gr) • phiFormVal (fun m => (wt m : A) * z m)
          (fun s => KaehlerDifferential.D K A (z s)) r)) = 0 := by
  let v : Fin 5 → A := fun m => (wt m : A) * z m
  let Dz : Fin 5 → KaehlerDifferential K A := fun s => KaehlerDifferential.D K A (z s)
  let Φ : DeRhamAlg K A := phiFormVal v Dz r
  change deRhamTotalDiff K A (dA (K := K) t * ((f * gr) • Φ)) = 0
  rw [dA, deRhamTotalDiff_ι_mul, deRhamTotalDiff_smul]
  have hdgr : dA (K := K) gr = -(gr ^ 2) • ∑ s : Fin 5, dGr s • dA (K := K) (z s) := by
    have hprod := congrArg (dA (K := K)) hgr
    rw [dA_mul, dA_one] at hprod
    have hDGrA : dA (K := K) (G r) = ∑ s : Fin 5, dGr s • dA (K := K) (z s) := by
      unfold dA; rw [hDGr, map_sum]; exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
    rw [hDGrA] at hprod
    have h1 : G r • dA (K := K) gr = -(gr • ∑ s : Fin 5, dGr s • dA (K := K) (z s)) :=
      eq_neg_of_add_eq_zero_right hprod
    have h2 := congrArg (fun x => gr • x) h1
    rw [smul_smul, hgr, one_smul, smul_neg, smul_smul, ← sq, ← neg_smul] at h2
    exact h2
  have hdfA : dA (K := K) f = ft • dA (K := K) t + ∑ s : Fin 5, fz s • dA (K := K) (z s) := by
    unfold dA; rw [hDf, map_add, map_smul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  have hvolE : vol4EVal (K := K) v Dz = 0 := vol4EVal_eq_zero_of_unit hvG hGdz r gr hgr
  have hfzΦ : (∑ s : Fin 5, fz s • dA (K := K) (z s)) * Φ = 0 := by
    change (∑ s : Fin 5, fz s • ExteriorAlgebra.ι A (Dz s)) * phiFormVal v Dz r = 0
    rw [oneForm_mul_phiFormVal, hvolE, heuler_f, smul_zero, zero_smul, sub_zero]
  have hdGrΦ : (∑ s : Fin 5, dGr s • dA (K := K) (z s)) * Φ =
      -(((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r) • vol4RVal Dz r := by
    change (∑ s : Fin 5, dGr s • ExteriorAlgebra.ι A (Dz s)) * phiFormVal v Dz r = _
    rw [oneForm_mul_phiFormVal, hvolE, smul_zero, zero_sub, heuler_Gr, neg_smul]
  have hdΦ : deRhamTotalDiff K A Φ =
      -((∑ m : Fin 5, (wt m : A)) - (wt r : A)) • vol4RVal Dz r :=
    totDiff_phiFormVal wt z r
  have hinner : dA (K := K) (f * gr) * Φ + (f * gr) • deRhamTotalDiff K A Φ =
      (gr * ft) • (dA (K := K) t * Φ) := by
    rw [dA_mul, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hdfA, add_mul,
      hfzΦ, add_zero, Algebra.smul_mul_assoc, smul_smul, hdgr, Algebra.smul_mul_assoc,
      hdGrΦ, hdΦ, smul_smul, smul_smul, smul_smul]
    have hcancel :
        (f * -(gr ^ 2) * -(((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r)) • vol4RVal Dz r +
        (f * gr * -((∑ m : Fin 5, (wt m : A)) - (wt r : A))) • vol4RVal Dz r = 0 := by
      rw [← add_smul]
      have hcoef :
          f * -(gr ^ 2) * -(((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r) +
          f * gr * -((∑ m : Fin 5, (wt m : A)) - (wt r : A)) = 0 := by
        linear_combination f * gr * ((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * hgr
      rw [hcoef, zero_smul]
    calc (f * -(gr ^ 2) * -(((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r)) • vol4RVal Dz r +
          (gr * ft) • (dA (K := K) t * Φ) +
          (f * gr * -((∑ m : Fin 5, (wt m : A)) - (wt r : A))) • vol4RVal Dz r
        = (gr * ft) • (dA (K := K) t * Φ) +
          ((f * -(gr ^ 2) * -(((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r)) • vol4RVal Dz r +
            (f * gr * -((∑ m : Fin 5, (wt m : A)) - (wt r : A))) • vol4RVal Dz r) := by abel
      _ = (gr * ft) • (dA (K := K) t * Φ) := by rw [hcancel, add_zero]
  rw [hinner, ← dA, deRhamTotalDiff_dA, zero_mul, zero_sub, Algebra.mul_smul_comm,
    ← mul_assoc, dA_sq, zero_mul, smul_zero, neg_zero]

end WeightedExt5

/-! ## Part 2: Exact `∂_t`-Contraction of `gysinA` and `gysinB` -/

section GysinContraction

open scoped Classical

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- Covariant `t`-derivative `∂_t x - (m/4) (x / f4) ∂_t f4`. -/
def covT (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x xt f4t : A) : A :=
  xt - ((m : K) / 4) • (x * u4.unit⁻¹.1 * f4t)

/-- Covariant `z_s`-derivative `∂_s x - (m/4) (x / f4) ∂_s f4`. -/
def covS (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) (xz f4z : Fin 5 → A) (s : Fin 5) : A :=
  xz s - ((m : K) / 4) • (x * u4.unit⁻¹.1 * f4z s)

/-- `dt ∧ dz_s` coefficient of `covDer f4 u4 a x * covDer f4 u4 b y`. -/
def wedgeTS (f4 : A) (u4 : IsUnit f4) (a : ℤ) (x xt : A) (xz : Fin 5 → A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A) (s : Fin 5) : A :=
  covT (K := K) f4 u4 a x xt f4t * covS (K := K) f4 u4 b y yz f4z s -
  covT (K := K) f4 u4 b y yt f4t * covS (K := K) f4 u4 a x xz f4z s

lemma covS_euler {v : Fin 5 → A} (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A)
    (xz f4z : Fin 5 → A)
    (hx : ∑ s : Fin 5, v s * xz s = (m : A) * x)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) :
    ∑ s : Fin 5, v s * covS (K := K) f4 u4 m x xz f4z s = 0 := by
  simp only [covS, mul_sub, Finset.sum_sub_distrib, hx]
  have h2 : ∑ s : Fin 5, v s * (((m : K) / 4) • (x * u4.unit⁻¹.1 * f4z s)) =
      ((m : K) / 4) • (x * u4.unit⁻¹.1 * ∑ s : Fin 5, v s * f4z s) := by
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Algebra.mul_smul_comm]; congr 1; ring
  rw [h2, hf4, Algebra.smul_def]
  have hdiv : algebraMap K A ((m : K) / 4) * (4 : A) = (m : A) := by
    have : (4 : A) = algebraMap K A 4 := (map_ofNat (algebraMap K A) 4).symm
    rw [this, ← map_mul, div_mul_cancel₀ _ (by norm_num : (4 : K) ≠ 0), map_intCast]
  calc (m : A) * x - algebraMap K A ((m : K) / 4) * (x * u4.unit⁻¹.1 * ((4 : A) * f4))
      = (m : A) * x - (algebraMap K A ((m : K) / 4) * (4 : A)) * x * (u4.unit⁻¹.1 * f4) := by ring
    _ = (m : A) * x - (m : A) * x * 1 := by rw [hdiv, isUnit_inv_mul u4]
    _ = 0 := by ring

omit [CharZero K] in
lemma covDer_eq_covT_add_covS {t : A} {z : Fin 5 → A}
    (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x xt f4t : A) (xz f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s)) :
    covDer (K := K) f4 u4 m x =
      covT (K := K) f4 u4 m x xt f4t • dA (K := K) t +
        ∑ s : Fin 5, covS (K := K) f4 u4 m x xz f4z s • dA (K := K) (z s) := by
  have hDxA : dA (K := K) x = xt • dA (K := K) t + ∑ s : Fin 5, xz s • dA (K := K) (z s) := by
    unfold dA; rw [hDx, map_add, map_smul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  have hDf4A : dA (K := K) f4 = f4t • dA (K := K) t + ∑ s : Fin 5, f4z s • dA (K := K) (z s) := by
    unfold dA; rw [hDf4, map_add, map_smul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  have hKsmul : ∀ (a : A) (y : DeRhamAlg K A),
      ((m : K) / 4) • (a • y) = (((m : K) / 4) • a) • y := fun a y => by
    rw [← algebraMap_smul A ((m : K) / 4) (a • y), smul_smul, ← Algebra.smul_def]
  rw [covDer_eq, hDxA, hDf4A, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
  simp only [covT, covS, sub_smul, Finset.sum_sub_distrib, smul_smul, hKsmul, mul_assoc]
  abel

lemma wedgeTS_euler {v : Fin 5 → A} (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A) (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (f4t : A) (f4z : Fin 5 → A)
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) :
    ∑ s : Fin 5, v s * wedgeTS (K := K) f4 u4 a x xt xz b y yt yz f4t f4z s = 0 := by
  simp only [wedgeTS, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ s : Fin 5, v s * (covT (K := K) f4 u4 a x xt f4t * covS (K := K) f4 u4 b y yz f4z s) =
      covT (K := K) f4 u4 a x xt f4t * ∑ s : Fin 5, v s * covS (K := K) f4 u4 b y yz f4z s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  have h2 : ∑ s : Fin 5, v s * (covT (K := K) f4 u4 b y yt f4t * covS (K := K) f4 u4 a x xz f4z s) =
      covT (K := K) f4 u4 b y yt f4t * ∑ s : Fin 5, v s * covS (K := K) f4 u4 a x xz f4z s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  rw [h1, h2, covS_euler f4 u4 b y yz f4z hy hf4, covS_euler f4 u4 a x xz f4z hx hf4,
    mul_zero, mul_zero, sub_zero]

/-- Product of two covariant derivatives wedged with `Θ_{ij}` collapses to `dt * (wedgeTS • Θ_{ij})`! -/
lemma covDer_mul_covDer_mul_thetaFormVal {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A) (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (f4t : A) (f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4)
    (i j : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j =
      dA (K := K) t *
        ((∑ s : Fin 5, wedgeTS (K := K) f4 u4 a x xt xz b y yt yz f4t f4z s • dA (K := K) (z s)) *
          thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j) := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  let cA := covT (K := K) f4 u4 a x xt f4t
  let cB := covT (K := K) f4 u4 b y yt f4t
  let αH : DeRhamAlg K A := ∑ s : Fin 5, covS (K := K) f4 u4 a x xz f4z s • dA (K := K) (z s)
  let βH : DeRhamAlg K A := ∑ s : Fin 5, covS (K := K) f4 u4 b y yz f4z s • dA (K := K) (z s)
  have hA := covDer_eq_covT_add_covS (K := K) f4 u4 a x xt f4t xz f4z hDx hDf4
  have hB := covDer_eq_covT_add_covS (K := K) f4 u4 b y yt f4t yz f4z hDy hDf4
  change (covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y) * thetaFormVal v Dz i j = _
  rw [hA, hB]
  have hdt_anti : ∀ s : Fin 5, dA (K := K) (z s) * dA (K := K) t = -(dA (K := K) t * dA (K := K) (z s)) :=
    fun s => dA_anticomm (z s) t
  have hαdt : αH * dA (K := K) t = -(dA (K := K) t * αH) := by
    dsimp only [αH]; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hdt_anti s, smul_neg]
  have hprod :
      (cA • dA (K := K) t + αH) * (cB • dA (K := K) t + βH) =
        dA (K := K) t * (cA • βH - cB • αH) + αH * βH := by
    rw [add_mul, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, dA_sq,
      smul_zero, smul_zero, zero_add, Algebra.mul_smul_comm, hαdt, smul_neg,
      Algebra.smul_mul_assoc, mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
    abel
  rw [hprod, add_mul]
  have hkill : αH * βH * thetaFormVal v Dz i j = 0 :=
    twoForm_mul_thetaFormVal_eq_zero hvG (covS_euler f4 u4 a x xz f4z hx hf4)
      (covS_euler f4 u4 b y yz f4z hy hf4) hGdz r gr hgr i j
  rw [hkill, add_zero, mul_assoc]
  congr 2
  dsimp only [αH, βH]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, smul_smul, ← sub_smul]; rfl

/-- Product of two covariant derivatives wedged with `Φ_s` vanishes identically! -/
lemma covDer_mul_covDer_mul_phiFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A) (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (f4t : A) (f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4)
    (q : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y *
        phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  let cA := covT (K := K) f4 u4 a x xt f4t
  let cB := covT (K := K) f4 u4 b y yt f4t
  let αH : DeRhamAlg K A := ∑ s : Fin 5, covS (K := K) f4 u4 a x xz f4z s • dA (K := K) (z s)
  let βH : DeRhamAlg K A := ∑ s : Fin 5, covS (K := K) f4 u4 b y yz f4z s • dA (K := K) (z s)
  have hA := covDer_eq_covT_add_covS (K := K) f4 u4 a x xt f4t xz f4z hDx hDf4
  have hB := covDer_eq_covT_add_covS (K := K) f4 u4 b y yt f4t yz f4z hDy hDf4
  rw [hA, hB]
  have hαΦ : αH * phiFormVal v Dz q = 0 :=
    oneForm_mul_phiFormVal_eq_zero hvG (covS_euler f4 u4 a x xz f4z hx hf4) hGdz r gr hgr q
  have hβΦ : βH * phiFormVal v Dz q = 0 :=
    oneForm_mul_phiFormVal_eq_zero hvG (covS_euler f4 u4 b y yz f4z hy hf4) hGdz r gr hgr q
  have hαdt : αH * dA (K := K) t = -(dA (K := K) t * αH) := by
    dsimp only [αH]; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, dA_anticomm, smul_neg]
  rw [add_mul, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, dA_sq,
    smul_zero, smul_zero, zero_add, Algebra.mul_smul_comm, hαdt, smul_neg,
    add_mul, add_mul, mul_assoc αH, hβΦ, mul_zero, add_zero,
    Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_assoc (dA (K := K) t), hβΦ, mul_zero,
    smul_zero, zero_add, neg_mul, Algebra.smul_mul_assoc, mul_assoc (dA (K := K) t), hαΦ,
    mul_zero, smul_zero, neg_zero]

/-- Product of THREE covariant derivatives wedged with `Θ_{ij}` vanishes identically! -/
lemma covDer_mul3_mul_thetaFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (c : ℤ) (w wt : A) (wz : Fin 5 → A)
    (f4t : A) (f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDw : KaehlerDifferential.D K A w =
      wt • KaehlerDifferential.D K A t + ∑ s : Fin 5, wz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hw : ∑ s : Fin 5, v s * wz s = (c : A) * w)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4)
    (i j : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c w *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j = 0 := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  rw [mul_assoc (covDer (K := K) f4 u4 a x),
    mul_assoc (covDer (K := K) f4 u4 a x),
    covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr f4 u4 b y yt yz c w wt wz f4t f4z
      hDy hDw hDf4 hy hw hf4 i j,
    covDer_eq_covT_add_covS (K := K) f4 u4 a x xt f4t xz f4z hDx hDf4, add_mul]
  have h1 : (covT (K := K) f4 u4 a x xt f4t • dA (K := K) t) *
      (dA (K := K) t * ((∑ s : Fin 5, wedgeTS (K := K) f4 u4 b y yt yz c w wt wz f4t f4z s •
        dA (K := K) (z s)) * thetaFormVal v Dz i j)) = 0 := by
    rw [Algebra.smul_mul_assoc, ← mul_assoc, dA_sq, zero_mul, smul_zero]
  have h2 : (∑ s : Fin 5, covS (K := K) f4 u4 a x xz f4z s • dA (K := K) (z s)) *
      (dA (K := K) t * ((∑ s : Fin 5, wedgeTS (K := K) f4 u4 b y yt yz c w wt wz f4t f4z s •
        dA (K := K) (z s)) * thetaFormVal v Dz i j)) = 0 := by
    have hcomm : (∑ s : Fin 5, covS (K := K) f4 u4 a x xz f4z s • dA (K := K) (z s)) * dA (K := K) t =
        -(dA (K := K) t * (∑ s : Fin 5, covS (K := K) f4 u4 a x xz f4z s • dA (K := K) (z s))) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, dA_anticomm, smul_neg]
    have hkill : (∑ s : Fin 5, covS (K := K) f4 u4 a x xz f4z s • dA (K := K) (z s)) *
        (∑ s : Fin 5, wedgeTS (K := K) f4 u4 b y yt yz c w wt wz f4t f4z s • dA (K := K) (z s)) *
        thetaFormVal v Dz i j = 0 :=
      twoForm_mul_thetaFormVal_eq_zero hvG (covS_euler f4 u4 a x xz f4z hx hf4)
        (wedgeTS_euler f4 u4 b y yt yz c w wt wz f4t f4z hy hw hf4) hGdz r gr hgr i j
    rw [← mul_assoc, hcomm, neg_mul, mul_assoc (dA (K := K) t), ← mul_assoc _ _ (thetaFormVal v Dz i j),
      hkill, mul_zero, neg_zero]
  rw [h1, h2, add_zero]

/-- Product of THREE covariant derivatives wedged with `Φ_q` vanishes identically! -/
lemma covDer_mul3_mul_phiFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x : A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (c : ℤ) (w wt : A) (wz : Fin 5 → A)
    (f4t : A) (f4z : Fin 5 → A)
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDw : KaehlerDifferential.D K A w =
      wt • KaehlerDifferential.D K A t + ∑ s : Fin 5, wz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hw : ∑ s : Fin 5, v s * wz s = (c : A) * w)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4)
    (q : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c w *
        phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 := by
  rw [mul_assoc (covDer (K := K) f4 u4 a x), mul_assoc (covDer (K := K) f4 u4 a x),
    covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr f4 u4 b y yt yz c w wt wz f4t f4z
      hDy hDw hDf4 hy hw hf4 q, mul_zero]

/-! ### Explicit `dt ∧ dz_s` Contraction Coefficients `cGysinA` -/

def rawCA013 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (s : Fin 5) : A :=
  u0.unit⁻¹.1 * u1.unit⁻¹.1 *
    wedgeTS (K := K) (f 3) u3 2 (f 0) (ft 0) (fz 0) 3 (f 1) (ft 1) (fz 1) (ft 3) (fz 3) s

def rawCA023 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (s : Fin 5) : A :=
  -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) *
    wedgeTS (K := K) (f 3) u3 2 (f 0) (ft 0) (fz 0) 3 (f 1) (ft 1) (fz 1) (ft 3) (fz 3) s

def rawCA123 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (s : Fin 5) : A :=
  (f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) *
    wedgeTS (K := K) (f 3) u3 2 (f 0) (ft 0) (fz 0) 3 (f 1) (ft 1) (fz 1) (ft 3) (fz 3) s

def rawCA124 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) (s : Fin 5) : A :=
  -rawCA013 (K := K) (swapF f) (swapF ft) (swapF fz) u2 u1 u4 s

def rawCA024 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) (s : Fin 5) : A :=
  -rawCA023 (K := K) (swapF f) (swapF ft) (swapF fz) u2 u0 u4 s

def rawCA014 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) (s : Fin 5) : A :=
  -rawCA123 (K := K) (swapF f) (swapF ft) (swapF fz) u1 u0 u4 s

def rawCA134 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) (s : Fin 5) : A :=
  (-(1 / 2 : K)) • (u1.unit⁻¹.1 * u3.unit⁻¹.1 *
    wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s)

def rawCA034 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u0 : IsUnit (f 0)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) (s : Fin 5) : A :=
  (3 / 4 : K) • (u0.unit⁻¹.1 * u3.unit⁻¹.1 *
      wedgeTS (K := K) (f 4) u4 2 (f 0) (ft 0) (fz 0) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s) +
  (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) *
      wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s -
  (u0.unit⁻¹.1 * u4.unit⁻¹.1) *
      wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 3 (f 5) (ft 5) (fz 5) (ft 4) (fz 4) s

def rawCA234 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) (s : Fin 5) : A :=
  -rawCA034 (K := K) (swapF f) (swapF ft) (swapF fz) u2 u4 u3 s

/-- Ordered `dt ∧ dz_s` contraction of `gysinAOrd`. -/
def cGysinAOrd (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k : Fin 5) (s : Fin 5) : A :=
  match i.1, j.1, k.1 with
  | 0, 1, 3 => if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 3) then
      rawCA013 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 0, 2, 3 => if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) then
      rawCA023 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 1, 2, 3 => if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3) then
      rawCA123 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 1, 2, 4 => if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 4) then
      rawCA124 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 0, 1, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) then
      rawCA014 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 0, 2, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4) then
      rawCA024 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 1, 3, 4 => if h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      rawCA134 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 0, 3, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      rawCA034 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 2, 3, 4 => if h : IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      rawCA234 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | _, _, _ => 0

/-- Fully alternating `dt ∧ dz_s` contraction of `gysinA`. -/
def cGysinA (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k : Fin 5) (s : Fin 5) : A :=
  if i < j ∧ j < k then cGysinAOrd (K := K) f ft fz i j k s
  else if i < k ∧ k < j then -cGysinAOrd (K := K) f ft fz i k j s
  else if j < i ∧ i < k then -cGysinAOrd (K := K) f ft fz j i k s
  else if j < k ∧ k < i then cGysinAOrd (K := K) f ft fz j k i s
  else if k < i ∧ i < j then cGysinAOrd (K := K) f ft fz k i j s
  else if k < j ∧ j < i then -cGysinAOrd (K := K) f ft fz k j i s
  else 0

private lemma alt3_of_ord_swap01 {M : Type*} [AddCommGroup M] (g : Fin 5 → Fin 5 → Fin 5 → M)
    (i j k : Fin 5) :
    (if i < j ∧ j < k then g i j k else if i < k ∧ k < j then -g i k j
     else if j < i ∧ i < k then -g j i k else if j < k ∧ k < i then g j k i
     else if k < i ∧ i < j then g k i j else if k < j ∧ j < i then -g k j i else 0) =
    -(if j < i ∧ i < k then g j i k else if j < k ∧ k < i then -g j k i
     else if i < j ∧ j < k then -g i j k else if i < k ∧ k < j then g i k j
     else if k < j ∧ j < i then g k j i else if k < i ∧ i < j then -g k i j else 0) := by
  have htri : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) ∨
      i = j ∨ j = k ∨ i = k := by
    simp only [Fin.lt_def, Fin.ext_iff]; omega
  rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have hlt : ¬ (i < k ∧ k < i) := fun h => lt_asymm h.1 h.2; simp [hlt]
  · have hlt : ¬ (j < i ∧ i < j) := fun h => lt_asymm h.1 h.2; simp [hlt]
  · have hlt : ¬ (i < j ∧ j < i) := fun h => lt_asymm h.1 h.2; simp [hlt]

private lemma alt3_of_ord_swap12 {M : Type*} [AddCommGroup M] (g : Fin 5 → Fin 5 → Fin 5 → M)
    (i j k : Fin 5) :
    (if i < j ∧ j < k then g i j k else if i < k ∧ k < j then -g i k j
     else if j < i ∧ i < k then -g j i k else if j < k ∧ k < i then g j k i
     else if k < i ∧ i < j then g k i j else if k < j ∧ j < i then -g k j i else 0) =
    -(if i < k ∧ k < j then g i k j else if i < j ∧ j < k then -g i j k
     else if k < i ∧ i < j then -g k i j else if k < j ∧ j < i then g k j i
     else if j < i ∧ i < k then g j i k else if j < k ∧ k < i then -g j k i else 0) := by
  have htri : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) ∨
      i = j ∨ j = k ∨ i = k := by
    simp only [Fin.lt_def, Fin.ext_iff]; omega
  rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl
  · simp [h1, h2, lt_asymm h2]
  · simp [h1, h2, lt_asymm h2]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have hlt : ¬ (i < k ∧ k < i) := fun h => lt_asymm h.1 h.2; simp [hlt]
  · have hlt : ¬ (j < i ∧ i < j) := fun h => lt_asymm h.1 h.2; simp [hlt]
  · have hlt : ¬ (i < j ∧ j < i) := fun h => lt_asymm h.1 h.2; simp [hlt]

omit [CharZero K] in
lemma cGysinA_swap01 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := K) f ft fz i j k s = -cGysinA (K := K) f ft fz j i k s :=
  alt3_of_ord_swap01 (fun a b c => cGysinAOrd (K := K) f ft fz a b c s) i j k

omit [CharZero K] in
lemma cGysinA_swap12 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := K) f ft fz i j k s = -cGysinA (K := K) f ft fz i k j s :=
  alt3_of_ord_swap12 (fun a b c => cGysinAOrd (K := K) f ft fz a b c s) i j k

omit [CharZero K] in
lemma cGysinA_diag01 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i k s : Fin 5) :
    cGysinA (K := K) f ft fz i i k s = 0 := by
  unfold cGysinA
  have hlt : ¬ (i < k ∧ k < i) := fun h => lt_asymm h.1 h.2
  simp only [lt_irrefl, hlt, false_and, and_false, ↓reduceIte]

/-- Helper: `cGysinA` is horizontal (`∑ v_s * cGysinA(s) = 0`) whenever `fz` satisfies Euler weights. -/
lemma cGysinA_euler {v : Fin 5 → A} (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j k : Fin 5) :
    ∑ s : Fin 5, v s * cGysinA (K := K) f ft fz i j k s = 0 := by
  have heul_swap : ∀ k : Fin 6, ∑ s : Fin 5, v s * swapF fz k s = (gysinWt k : A) * swapF f k := by
    intro k; fin_cases k
    · exact heuler 2
    · exact heuler 1
    · exact heuler 0
    · exact heuler 4
    · exact heuler 3
    · exact heuler 5
  have hord : ∀ a b c : Fin 5, ∑ s : Fin 5, v s * cGysinAOrd (K := K) f ft fz a b c s = 0 := by
    intro a b c
    have hmul : ∀ (κ : A) (g : Fin 5 → A), (∑ s : Fin 5, v s * g s = 0) →
        ∑ s : Fin 5, v s * (κ * g s) = 0 := fun κ g hg => by
      have : ∑ s : Fin 5, v s * (κ * g s) = κ * ∑ s : Fin 5, v s * g s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [this, hg, mul_zero]
    have hsmul : ∀ (κ : K) (g : Fin 5 → A), (∑ s : Fin 5, v s * g s = 0) →
        ∑ s : Fin 5, v s * (κ • g s) = 0 := fun κ g hg => by
      have : ∑ s : Fin 5, v s * (κ • g s) = κ • ∑ s : Fin 5, v s * g s := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ => by
          rw [Algebra.mul_smul_comm]
      rw [this, hg, smul_zero]
    have hneg : ∀ (g : Fin 5 → A), (∑ s : Fin 5, v s * g s = 0) →
        ∑ s : Fin 5, v s * (-g s) = 0 := fun g hg => by
      simp only [mul_neg, Finset.sum_neg_distrib, hg, neg_zero]
    have h013 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
        (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
        ∀ u0 u1 u3, ∑ s : Fin 5, v s * rawCA013 (K := K) f' ft' fz' u0 u1 u3 s = 0 := by
      intro f' ft' fz' he' u0 u1 u3
      exact hmul _ _ (wedgeTS_euler _ _ 2 _ _ _ 3 _ _ _ _ _
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3))
    have h023 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
        (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
        ∀ u0 u2 u3, ∑ s : Fin 5, v s * rawCA023 (K := K) f' ft' fz' u0 u2 u3 s = 0 := by
      intro f' ft' fz' he' u0 u2 u3
      exact hmul _ _ (wedgeTS_euler _ _ 2 _ _ _ 3 _ _ _ _ _
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3))
    have h123 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
        (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
        ∀ u1 u2 u3, ∑ s : Fin 5, v s * rawCA123 (K := K) f' ft' fz' u1 u2 u3 s = 0 := by
      intro f' ft' fz' he' u1 u2 u3
      exact hmul _ _ (wedgeTS_euler _ _ 2 _ _ _ 3 _ _ _ _ _
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3))
    have h034 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
        (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
        ∀ u0 u3 u4, ∑ s : Fin 5, v s * rawCA034 (K := K) f' ft' fz' u0 u3 u4 s = 0 := by
      intro f' ft' fz' he' u0 u3 u4
      simp only [rawCA034, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsmul _ _ (hmul _ _ (wedgeTS_euler _ _ 2 _ _ _ 4 _ _ _ _ _
            (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 3)
            (by simpa [gysinWt] using he' 4))),
          hmul _ _ (wedgeTS_euler _ _ 3 _ _ _ 4 _ _ _ _ _
            (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3)
            (by simpa [gysinWt] using he' 4)),
          hmul _ _ (wedgeTS_euler _ _ 3 _ _ _ 3 _ _ _ _ _
            (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 5)
            (by simpa [gysinWt] using he' 4)), add_zero, sub_zero]
    unfold cGysinAOrd
    split
    · split_ifs with h
      · exact h013 f ft fz heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · exact h023 f ft fz heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · exact h123 f ft fz heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · exact hneg _ (h013 _ _ _ heul_swap h.2.1 h.1 h.2.2)
      · simp
    · split_ifs with h
      · exact hneg _ (h123 _ _ _ heul_swap h.2.1 h.1 h.2.2)
      · simp
    · split_ifs with h
      · exact hneg _ (h023 _ _ _ heul_swap h.2.1 h.1 h.2.2)
      · simp
    · split_ifs with h
      · exact hsmul _ _ (hmul _ _ (wedgeTS_euler _ _ 3 _ _ _ 4 _ _ _ _ _
          (by simpa [gysinWt] using heuler 1) (by simpa [gysinWt] using heuler 3)
          (by simpa [gysinWt] using heuler 4)))
      · simp
    · split_ifs with h
      · exact h034 f ft fz heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · exact hneg _ (h034 _ _ _ heul_swap h.1 h.2.2 h.2.1)
      · simp
    · simp
  unfold cGysinA
  split_ifs
  · exact hord i j k
  · simp only [mul_neg, Finset.sum_neg_distrib, hord, neg_zero]
  · simp only [mul_neg, Finset.sum_neg_distrib, hord, neg_zero]
  · exact hord j k i
  · exact hord k i j
  · simp only [mul_neg, Finset.sum_neg_distrib, hord, neg_zero]
  · simp

/-- **Master Wedge Theorem I (`gysinA ∧ Θ_{ab} = dt ∧ (cGysinA • Θ_{ab})`):** -/
theorem gysinA_mul_thetaFormVal {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j k a b : Fin 5) :
    (gysinA (K := K) f i j k).1 *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b =
      dA (K := K) t *
        ((∑ s : Fin 5, cGysinA (K := K) f ft fz i j k s • dA (K := K) (z s)) *
          thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b) := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  let Θ := thetaFormVal v Dz a b
  have hDf_swap : ∀ m : Fin 6, KaehlerDifferential.D K A (swapF f m) =
      swapF ft m • KaehlerDifferential.D K A t +
        ∑ s : Fin 5, swapF fz m s • KaehlerDifferential.D K A (z s) := by
    intro m; fin_cases m <;> exact hDf _
  have heul_swap : ∀ m : Fin 6, ∑ s : Fin 5, v s * swapF fz m s = (gysinWt m : A) * swapF f m := by
    intro m; fin_cases m
    · exact heuler 2
    · exact heuler 1
    · exact heuler 0
    · exact heuler 4
    · exact heuler 3
    · exact heuler 5
  have hsmul_sum : ∀ (κ : A) (g : Fin 5 → A),
      κ • (dA (K := K) t * ((∑ s : Fin 5, g s • dA (K := K) (z s)) * Θ)) =
        dA (K := K) t * ((∑ s : Fin 5, (κ * g s) • dA (K := K) (z s)) * Θ) := fun κ g => by
    rw [← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, Finset.smul_sum]
    congr 2; refine Finset.sum_congr rfl fun s _ => by rw [smul_smul]
  have hKsmul_sum : ∀ (c : K) (g : Fin 5 → A),
      c • (dA (K := K) t * ((∑ s : Fin 5, g s • dA (K := K) (z s)) * Θ)) =
        dA (K := K) t * ((∑ s : Fin 5, (c • g s) • dA (K := K) (z s)) * Θ) := fun c g => by
    rw [← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, Finset.smul_sum]
    congr 2; refine Finset.sum_congr rfl fun s _ => by
      rw [← algebraMap_smul A c (g s • dA (K := K) (z s)), smul_smul, ← Algebra.smul_def]
  have hraw013 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u0 u1 u3, rawA013 (K := K) f' u0 u1 u3 * Θ =
        dA (K := K) t * ((∑ s : Fin 5, rawCA013 (K := K) f' ft' fz' u0 u1 u3 s • dA (K := K) (z s)) * Θ) := by
    intro f' ft' fz' hD' he' u0 u1 u3
    rw [rawA013, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0)
        3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3) a b, hsmul_sum]; rfl
  have hraw023 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u0 u2 u3, rawA023 (K := K) f' u0 u2 u3 * Θ =
        dA (K := K) t * ((∑ s : Fin 5, rawCA023 (K := K) f' ft' fz' u0 u2 u3 s • dA (K := K) (z s)) * Θ) := by
    intro f' ft' fz' hD' he' u0 u2 u3
    rw [rawA023, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0)
        3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3) a b, hsmul_sum]; rfl
  have hraw123 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u1 u2 u3, rawA123 (K := K) f' u1 u2 u3 * Θ =
        dA (K := K) t * ((∑ s : Fin 5, rawCA123 (K := K) f' ft' fz' u1 u2 u3 s • dA (K := K) (z s)) * Θ) := by
    intro f' ft' fz' hD' he' u1 u2 u3
    rw [rawA123, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0)
        3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3) a b, hsmul_sum]; rfl
  have hraw034 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u0 u3 u4, rawA034 (K := K) f' u0 u3 u4 * Θ =
        dA (K := K) t * ((∑ s : Fin 5, rawCA034 (K := K) f' ft' fz' u0 u3 u4 s • dA (K := K) (z s)) * Θ) := by
    intro f' ft' fz' hD' he' u0 u3 u4
    unfold rawA034 rawCA034
    simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sub_mul, add_mul, mul_sub, mul_add]
    congr 1
    · congr 1
      · rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
          covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f' 4) u4 2 (f' 0) (ft' 0) (fz' 0)
            4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) (hD' 0) (hD' 3) (hD' 4)
            (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 3)
            (by simpa [gysinWt] using he' 4) a b, hsmul_sum, hKsmul_sum]
      · rw [Algebra.smul_mul_assoc,
          covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1)
            4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) (hD' 1) (hD' 3) (hD' 4)
            (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3)
            (by simpa [gysinWt] using he' 4) a b, hsmul_sum]
    · rw [Algebra.smul_mul_assoc,
        covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1)
          3 (f' 5) (ft' 5) (fz' 5) (ft' 4) (fz' 4) (hD' 1) (hD' 5) (hD' 4)
          (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 5)
          (by simpa [gysinWt] using he' 4) a b, hsmul_sum]
  have hord : ∀ p q w : Fin 5, (gysinAOrd (K := K) f p q w).1 * Θ =
      dA (K := K) t * ((∑ s : Fin 5, cGysinAOrd (K := K) f ft fz p q w s • dA (K := K) (z s)) * Θ) := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ ⟨w, hw⟩
    unfold gysinAOrd cGysinAOrd
    dsimp only
    split
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 3)
      · simp only [dite_eq_left h]; exact hraw013 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · simp only [dite_eq_left h]; exact hraw023 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · simp only [dite_eq_left h]; exact hraw123 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 4)
      · simp only [h, and_self, ↓reduceDIte, rawA124, rawCA124, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
        exact congrArg Neg.neg (hraw013 _ _ _ hDf_swap heul_swap h.2.1 h.1 h.2.2)
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4)
      · simp only [h, and_self, ↓reduceDIte, rawA014, rawCA014, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
        exact congrArg Neg.neg (hraw123 _ _ _ hDf_swap heul_swap h.2.1 h.1 h.2.2)
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4)
      · simp only [h, and_self, ↓reduceDIte, rawA024, rawCA024, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
        exact congrArg Neg.neg (hraw023 _ _ _ hDf_swap heul_swap h.2.1 h.1 h.2.2)
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · simp only [dite_eq_left h]
        change rawA134 (K := K) f h.1 h.2.1 h.2.2 * Θ = _
        rw [rawA134, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
          covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f 4) h.2.2
            3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4)
            (hDf 1) (hDf 3) (hDf 4)
            (by simpa [gysinWt] using heuler 1) (by simpa [gysinWt] using heuler 3)
            (by simpa [gysinWt] using heuler 4) a b, hsmul_sum, hKsmul_sum]; rfl
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · simp only [dite_eq_left h]; exact hraw034 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · simp only [h, and_self, ↓reduceDIte, rawA234, rawCA234, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
        exact congrArg Neg.neg (hraw034 _ _ _ hDf_swap heul_swap h.1 h.2.2 h.2.1)
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · simp only [Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
  unfold gysinA cGysinA
  split_ifs
  · exact hord i j k
  · simp only [Submodule.coe_neg, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
    exact congrArg Neg.neg (hord i k j)
  · simp only [Submodule.coe_neg, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
    exact congrArg Neg.neg (hord j i k)
  · exact hord j k i
  · exact hord k i j
  · simp only [Submodule.coe_neg, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
    exact congrArg Neg.neg (hord k j i)
  · simp

/-- **Master Wedge Theorem II (`gysinA ∧ ω_{ab} = dt ∧ (R c_a g_a - R c_b g_b) (g_r Φ_r)`):** -/
theorem gysinA_mul_omegaFormVal {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j k a b r : Fin 5) (R ga gb gr : A)
    (hga : ga * G a = 1) (hgb : gb * G b = 1) (hgr : gr * G r = 1) :
    (gysinA (K := K) f i j k).1 *
        ((-(R * ga * gb)) • thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b) =
      dA (K := K) t *
        ((R * cGysinA (K := K) f ft fz i j k a * ga -
          R * cGysinA (K := K) f ft fz i j k b * gb) •
          (gr • phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) r)) := by
  rw [Algebra.mul_smul_comm, gysinA_mul_thetaFormVal hvG hGdz r gr hgr f ft fz hDf heuler i j k a b,
    ← Algebra.mul_smul_comm, ← Algebra.mul_smul_comm]
  congr 1
  exact oneForm_mul_omegaFormVal hvG (cGysinA_euler f ft fz heuler i j k) hGdz a b r R ga gb gr
    hga hgb hgr

/-- **Master Vanishing Theorem I (`gysinA ∧ Φ_q = 0`):** -/
theorem gysinA_mul_phiFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j k q : Fin 5) :
    (gysinA (K := K) f i j k).1 *
        phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  let Φ := phiFormVal v Dz q
  have hDf_swap : ∀ m : Fin 6, KaehlerDifferential.D K A (swapF f m) =
      swapF ft m • KaehlerDifferential.D K A t +
        ∑ s : Fin 5, swapF fz m s • KaehlerDifferential.D K A (z s) := by
    intro m; fin_cases m <;> exact hDf _
  have heul_swap : ∀ m : Fin 6, ∑ s : Fin 5, v s * swapF fz m s = (gysinWt m : A) * swapF f m := by
    intro m; fin_cases m
    · exact heuler 2
    · exact heuler 1
    · exact heuler 0
    · exact heuler 4
    · exact heuler 3
    · exact heuler 5
  have h013 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u0 u1 u3, rawA013 (K := K) f' u0 u1 u3 * Φ = 0 := by
    intro f' ft' fz' hD' he' u0 u1 u3
    rw [rawA013, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0)
        3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3) q, smul_zero]
  have h023 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u0 u2 u3, rawA023 (K := K) f' u0 u2 u3 * Φ = 0 := by
    intro f' ft' fz' hD' he' u0 u2 u3
    rw [rawA023, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0)
        3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3) q, smul_zero]
  have h123 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u1 u2 u3, rawA123 (K := K) f' u1 u2 u3 * Φ = 0 := by
    intro f' ft' fz' hD' he' u1 u2 u3
    rw [rawA123, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0)
        3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3) q, smul_zero]
  have h034 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u0 u3 u4, rawA034 (K := K) f' u0 u3 u4 * Φ = 0 := by
    intro f' ft' fz' hD' he' u0 u3 u4
    rw [rawA034, sub_mul, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 4) u4 2 (f' 0) (ft' 0) (fz' 0)
        4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) (hD' 0) (hD' 3) (hD' 4)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 3)
        (by simpa [gysinWt] using he' 4) q,
      covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1)
        4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) (hD' 1) (hD' 3) (hD' 4)
        (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3)
        (by simpa [gysinWt] using he' 4) q,
      covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1)
        3 (f' 5) (ft' 5) (fz' 5) (ft' 4) (fz' 4) (hD' 1) (hD' 5) (hD' 4)
        (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 5)
        (by simpa [gysinWt] using he' 4) q]
    simp
  have hord : ∀ p w m : Fin 5, (gysinAOrd (K := K) f p w m).1 * Φ = 0 := by
    intro p w m
    unfold gysinAOrd
    split
    · split_ifs with h
      · exact h013 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · exact h023 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · exact h123 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · change rawA124 (K := K) f h.1 h.2.1 h.2.2 * Φ = 0
        rw [rawA124, neg_mul, h013 _ _ _ hDf_swap heul_swap h.2.1 h.1 h.2.2, neg_zero]
      · simp
    · split_ifs with h
      · change rawA014 (K := K) f h.1 h.2.1 h.2.2 * Φ = 0
        rw [rawA014, neg_mul, h123 _ _ _ hDf_swap heul_swap h.2.1 h.1 h.2.2, neg_zero]
      · simp
    · split_ifs with h
      · change rawA024 (K := K) f h.1 h.2.1 h.2.2 * Φ = 0
        rw [rawA024, neg_mul, h023 _ _ _ hDf_swap heul_swap h.2.1 h.1 h.2.2, neg_zero]
      · simp
    · split_ifs with h
      · change rawA134 (K := K) f h.1 h.2.1 h.2.2 * Φ = 0
        rw [rawA134, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
          covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f 4) h.2.2
            3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4)
            (hDf 1) (hDf 3) (hDf 4)
            (by simpa [gysinWt] using heuler 1) (by simpa [gysinWt] using heuler 3)
            (by simpa [gysinWt] using heuler 4) q, smul_zero, smul_zero]
      · simp
    · split_ifs with h
      · exact h034 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · change rawA234 (K := K) f h.1 h.2.1 h.2.2 * Φ = 0
        rw [rawA234, neg_mul, h034 _ _ _ hDf_swap heul_swap h.1 h.2.2 h.2.1, neg_zero]
      · simp
    · simp
  unfold gysinA
  split_ifs
  · exact hord i j k
  · rw [Submodule.coe_neg, neg_mul, hord i k j, neg_zero]
  · rw [Submodule.coe_neg, neg_mul, hord j i k, neg_zero]
  · exact hord j k i
  · exact hord k i j
  · rw [Submodule.coe_neg, neg_mul, hord k j i, neg_zero]
  · simp

/-- **Master Vanishing Theorem II (`gysinB ∧ Θ_{ab} = 0`):** -/
theorem gysinB_mul_thetaFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j a b : Fin 5) :
    (gysinB (K := K) f i j).1 *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b = 0 := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  let Θ := thetaFormVal v Dz a b
  have hDf_swap : ∀ m : Fin 6, KaehlerDifferential.D K A (swapF f m) =
      swapF ft m • KaehlerDifferential.D K A t +
        ∑ s : Fin 5, swapF fz m s • KaehlerDifferential.D K A (z s) := by
    intro m; fin_cases m <;> exact hDf _
  have heul_swap : ∀ m : Fin 6, ∑ s : Fin 5, v s * swapF fz m s = (gysinWt m : A) * swapF f m := by
    intro m; fin_cases m
    · exact heuler 2
    · exact heuler 1
    · exact heuler 0
    · exact heuler 4
    · exact heuler 3
    · exact heuler 5
  have hB23 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u2 u3, rawB23 (K := K) f' u2 u3 * Θ = 0 := by
    intro f' ft' fz' hD' he' u2 u3
    rw [rawB23, Algebra.smul_mul_assoc, sub_mul, sub_mul, sub_mul,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      covDer_mul3_mul_thetaFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3
        3 (f' 5) (ft' 5) (fz' 5) 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3)
        (hD' 5) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 5) (by simpa [gysinWt] using he' 0)
        (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3) a b,
      covDer_mul3_mul_thetaFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3
        4 (f' 4) (ft' 4) (fz' 4) 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3)
        (hD' 4) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 4) (by simpa [gysinWt] using he' 0)
        (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3) a b]
    simp
  unfold gysinB
  split
  · split_ifs with h
    · exact hB23 f ft fz hDf heuler h.1 h.2
    · simp
  · split_ifs with h
    · change -(rawB23 (K := K) f h.1 h.2) * Θ = 0
      rw [neg_mul, hB23 f ft fz hDf heuler h.1 h.2, neg_zero]
    · simp
  · split_ifs with h
    · change rawB04 (K := K) f h.1 h.2 * Θ = 0
      rw [rawB04]; exact hB23 _ _ _ hDf_swap heul_swap h.1 h.2
    · simp
  · split_ifs with h
    · change -(rawB04 (K := K) f h.1 h.2) * Θ = 0
      rw [rawB04, neg_mul, hB23 _ _ _ hDf_swap heul_swap h.1 h.2, neg_zero]
    · simp
  · simp

/-- **Master Vanishing Theorem III (`gysinB ∧ Φ_q = 0`):** -/
theorem gysinB_mul_phiFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j q : Fin 5) :
    (gysinB (K := K) f i j).1 *
        phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  let Φ := phiFormVal v Dz q
  have hDf_swap : ∀ m : Fin 6, KaehlerDifferential.D K A (swapF f m) =
      swapF ft m • KaehlerDifferential.D K A t +
        ∑ s : Fin 5, swapF fz m s • KaehlerDifferential.D K A (z s) := by
    intro m; fin_cases m <;> exact hDf _
  have heul_swap : ∀ m : Fin 6, ∑ s : Fin 5, v s * swapF fz m s = (gysinWt m : A) * swapF f m := by
    intro m; fin_cases m
    · exact heuler 2
    · exact heuler 1
    · exact heuler 0
    · exact heuler 4
    · exact heuler 3
    · exact heuler 5
  have hB23 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u2 u3, rawB23 (K := K) f' u2 u3 * Φ = 0 := by
    intro f' ft' fz' hD' he' u2 u3
    rw [rawB23, Algebra.smul_mul_assoc, sub_mul, sub_mul, sub_mul,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      covDer_mul3_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3
        3 (f' 5) 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3)
        (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0)
        (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3) q,
      covDer_mul3_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3
        4 (f' 4) 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3)
        (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0)
        (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3) q]
    simp
  unfold gysinB
  split
  · split_ifs with h
    · exact hB23 f ft fz hDf heuler h.1 h.2
    · simp
  · split_ifs with h
    · change -(rawB23 (K := K) f h.1 h.2) * Φ = 0
      rw [neg_mul, hB23 f ft fz hDf heuler h.1 h.2, neg_zero]
    · simp
  · split_ifs with h
    · change rawB04 (K := K) f h.1 h.2 * Φ = 0
      rw [rawB04]; exact hB23 _ _ _ hDf_swap heul_swap h.1 h.2
    · simp
  · split_ifs with h
    · change -(rawB04 (K := K) f h.1 h.2) * Φ = 0
      rw [rawB04, neg_mul, hB23 _ _ _ hDf_swap heul_swap h.1 h.2, neg_zero]
    · simp
  · simp

end GysinContraction

/-! ## Part 3: Ambient 3-Cocycle `lambda3`, Coboundary `mu2`, and 6-Open Bridge `bridge6` -/

section AmbientCocycleAndBridge

open scoped Classical

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- Generic antisymmetrization of an ordered 4-argument function on `Fin n` (for `n = 5` or `6`). -/
def alt4 {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) : M :=
  ∑ σ : Equiv.Perm (Fin 4),
    let t := ![i, j, k, l] ∘ σ
    if t 0 < t 1 ∧ t 1 < t 2 ∧ t 2 < t 3 then
      (Equiv.Perm.sign σ : ℤ) • F (t 0) (t 1) (t 2) (t 3)
    else 0

lemma alt4_of_lt {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    alt4 F i j k l = F i j k l := by
  unfold alt4
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 4))]
  · simp [hij, hjk, hkl]
  · intro σ _ hσ
    have hnot : ¬ ((![i, j, k, l] ∘ σ) 0 < (![i, j, k, l] ∘ σ) 1 ∧
        (![i, j, k, l] ∘ σ) 1 < (![i, j, k, l] ∘ σ) 2 ∧
        (![i, j, k, l] ∘ σ) 2 < (![i, j, k, l] ∘ σ) 3) := by
      intro ⟨h01, h12, h23⟩
      have hmono : StrictMono (![i, j, k, l]) := by
        intro a b hab
        have hik := lt_trans hij hjk
        have hjl := lt_trans hjk hkl
        have hil := lt_trans hik hkl
        fin_cases a <;> fin_cases b <;> simp_all
      have hσmono : StrictMono σ := by
        intro a b hab
        have h02 := lt_trans h01 h12
        have h13 := lt_trans h12 h23
        have h03 := lt_trans h02 h23
        have hcomp : (![i, j, k, l]) (σ a) < (![i, j, k, l]) (σ b) := by
          fin_cases a <;> fin_cases b <;> simp_all [Function.comp_apply]
        exact hmono.lt_iff_lt.mp hcomp
      have hσ1 : σ = 1 := by
        ext a
        have hle : ∀ x : Fin 4, x ≤ σ x := fun x => by
          induction x using Fin.induction with
          | zero => exact Fin.zero_le _
          | succ x ih =>
            have hlt : σ x.castSucc < σ x.succ := hσmono (Fin.castSucc_lt_succ)
            have : x.1 < (σ x.succ).1 := lt_of_le_of_lt ih hlt
            exact Nat.succ_le_of_lt this
        have hge : ∀ x : Fin 4, σ x ≤ x := fun x => by
          by_contra hlt
          push Not at hlt
          have hsum_eq : ∑ y : Fin 4, (σ y).1 = ∑ y : Fin 4, y.1 :=
            Equiv.sum_comp σ (fun y : Fin 4 => y.1)
          have hsum_gt : ∑ y : Fin 4, y.1 < ∑ y : Fin 4, (σ y).1 :=
            Finset.sum_lt_sum (fun y _ => hle y) ⟨x, Finset.mem_univ x, hlt⟩
          omega
        exact le_antisymm (hge a) (hle a)
      exact hσ hσ1
    exact ite_eq_right_iff.mpr (fun h => (hnot h).elim)
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma alt4_perm {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) (τ : Equiv.Perm (Fin 4)) :
    let v := ![i, j, k, l] ∘ τ
    alt4 F (v 0) (v 1) (v 2) (v 3) = (Equiv.Perm.sign τ : ℤ) • alt4 F i j k l := by
  intro v
  unfold alt4
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  have hv : ![v 0, v 1, v 2, v 3] ∘ σ = ![i, j, k, l] ∘ (τ * σ) := by
    funext a
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    generalize σ a = b
    fin_cases b <;> rfl
  change (if (![v 0, v 1, v 2, v 3] ∘ σ) 0 < (![v 0, v 1, v 2, v 3] ∘ σ) 1 ∧
        (![v 0, v 1, v 2, v 3] ∘ σ) 1 < (![v 0, v 1, v 2, v 3] ∘ σ) 2 ∧
        (![v 0, v 1, v 2, v 3] ∘ σ) 2 < (![v 0, v 1, v 2, v 3] ∘ σ) 3 then
      (Equiv.Perm.sign σ : ℤ) • F ((![v 0, v 1, v 2, v 3] ∘ σ) 0) ((![v 0, v 1, v 2, v 3] ∘ σ) 1)
        ((![v 0, v 1, v 2, v 3] ∘ σ) 2) ((![v 0, v 1, v 2, v 3] ∘ σ) 3)
      else 0) =
    (Equiv.Perm.sign τ : ℤ) •
      (if (![i, j, k, l] ∘ (τ * σ)) 0 < (![i, j, k, l] ∘ (τ * σ)) 1 ∧
        (![i, j, k, l] ∘ (τ * σ)) 1 < (![i, j, k, l] ∘ (τ * σ)) 2 ∧
        (![i, j, k, l] ∘ (τ * σ)) 2 < (![i, j, k, l] ∘ (τ * σ)) 3 then
      (Equiv.Perm.sign (τ * σ) : ℤ) • F ((![i, j, k, l] ∘ (τ * σ)) 0) ((![i, j, k, l] ∘ (τ * σ)) 1)
        ((![i, j, k, l] ∘ (τ * σ)) 2) ((![i, j, k, l] ∘ (τ * σ)) 3)
      else 0)
  rw [hv]
  split_ifs
  · rw [map_mul, Units.val_mul, ← mul_zsmul]
    have hsq : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [← mul_assoc, hsq, one_mul]
  · rw [smul_zero]

lemma alt4_swap01 {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F j i k l = -alt4 F i j k l := by
  have h := alt4_perm F i j k l (Equiv.swap 0 1)
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) : ℤ) = -1 := by decide
  have h0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
  have h1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  simpa only [Function.comp_apply, h0, h1, h2, h3, hsign, neg_smul, one_zsmul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h

lemma alt4_swap12 {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F i k j l = -alt4 F i j k l := by
  have h := alt4_perm F i j k l (Equiv.swap 1 2)
  have hsign : (Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 2) : ℤ) = -1 := by decide
  have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have h2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  simpa only [Function.comp_apply, h0, h1, h2, h3, hsign, neg_smul, one_zsmul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h

lemma alt4_swap23 {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F i j l k = -alt4 F i j k l := by
  have h := alt4_perm F i j k l (Equiv.swap 2 3)
  have hsign : (Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) : ℤ) = -1 := by decide
  have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have h2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have h3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  simpa only [Function.comp_apply, h0, h1, h2, h3, hsign, neg_smul, one_zsmul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h

lemma alt4_eq_zero_of_eq {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n}
    (h : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) :
    alt4 F i j k l = 0 := by
  unfold alt4
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hnot : ¬ ((![i, j, k, l] ∘ σ) 0 < (![i, j, k, l] ∘ σ) 1 ∧
      (![i, j, k, l] ∘ σ) 1 < (![i, j, k, l] ∘ σ) 2 ∧
      (![i, j, k, l] ∘ σ) 2 < (![i, j, k, l] ∘ σ) 3) := by
    intro ⟨h01, h12, h23⟩
    have hinj : Function.Injective (![i, j, k, l] ∘ σ) := by
      have hmono : StrictMono (![i, j, k, l] ∘ σ) := by
        intro a b hab
        have h02 := lt_trans h01 h12
        have h13 := lt_trans h12 h23
        have h03 := lt_trans h02 h23
        fin_cases a <;> fin_cases b <;> simp_all
      exact hmono.injective
    have hinj0 : Function.Injective (![i, j, k, l]) := by
      have : ![i, j, k, l] = (![i, j, k, l] ∘ σ) ∘ σ.symm := by funext x; simp
      rw [this]; exact hinj.comp σ.symm.injective
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : (0 : Fin 4) ≠ 1) (hinj0 rfl)
    · exact (by decide : (0 : Fin 4) ≠ 2) (hinj0 rfl)
    · exact (by decide : (0 : Fin 4) ≠ 3) (hinj0 rfl)
    · exact (by decide : (1 : Fin 4) ≠ 2) (hinj0 rfl)
    · exact (by decide : (1 : Fin 4) ≠ 3) (hinj0 rfl)
    · exact (by decide : (2 : Fin 4) ≠ 3) (hinj0 rfl)
  exact ite_eq_right_iff.mpr (fun hm => (hnot hm).elim)

lemma alt4_map {n : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    φ (alt4 F i j k l) = alt4 (fun a b c d => φ (F a b c d)) i j k l := by
  unfold alt4; rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  split_ifs
  · exact map_zsmul φ _ _
  · exact map_zero φ

/-- General alternating Čech-equality reduction on `Fin 5`:
if `α` is an alternating 3-cochain and `β` is an alternating 4-cochain on `Fin 5`, then
`δ α (i,j,k,l) = β (i,j,k,l)` for all `i j k l : Fin 5` once it holds on the 5 strictly
increasing 4-tuples `(0,1,2,3), (0,1,2,4), (0,1,3,4), (1,2,3,4), (0,2,3,4)`! -/
lemma alt3_cech_eq_alt4 {M : Type*} [AddCommGroup M]
    (α : Fin 5 → Fin 5 → Fin 5 → M) (β : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M)
    (hα01 : ∀ i j k, α i j k = -α j i k)
    (hα12 : ∀ i j k, α i j k = -α i k j)
    (hαd01 : ∀ i k, α i i k = 0)
    (hβ01 : ∀ i j k l, β j i k l = -β i j k l)
    (hβ12 : ∀ i j k l, β i k j l = -β i j k l)
    (hβ23 : ∀ i j k l, β i j l k = -β i j k l)
    (hβeq : ∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → β i j k l = 0)
    (P : Fin 5 → Prop)
    (h0123 : P 0 → P 1 → P 2 → P 3 → α 1 2 3 - α 0 2 3 + α 0 1 3 - α 0 1 2 = β 0 1 2 3)
    (h0124 : P 0 → P 1 → P 2 → P 4 → α 1 2 4 - α 0 2 4 + α 0 1 4 - α 0 1 2 = β 0 1 2 4)
    (h0134 : P 0 → P 1 → P 3 → P 4 → α 1 3 4 - α 0 3 4 + α 0 1 4 - α 0 1 3 = β 0 1 3 4)
    (h1234 : P 1 → P 2 → P 3 → P 4 → α 2 3 4 - α 1 3 4 + α 1 2 4 - α 1 2 3 = β 1 2 3 4)
    (h0234 : P 0 → P 2 → P 3 → P 4 → α 2 3 4 - α 0 3 4 + α 0 2 4 - α 0 2 3 = β 0 2 3 4)
    {i j k l : Fin 5} (hi : P i) (hj : P j) (hk : P k) (hl : P l) :
    α j k l - α i k l + α i j l - α i j k = β i j k l := by
  let D : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M := fun a b c d =>
    (α b c d - α a c d + α a b d - α a b c) - β a b c d
  suffices hD : D i j k l = 0 from sub_eq_zero.mp hD
  have hαd12 : ∀ a b, α a b b = 0 := fun a b => by
    rw [hα01, hα12, hαd01, neg_zero, neg_zero]
  have hαd02 : ∀ a b, α a b a = 0 := fun a b => by
    rw [hα12 a b a, hαd01, neg_zero]
  have hD01 : ∀ a b c d, D b a c d = -D a b c d := fun a b c d => by
    dsimp only [D]; rw [hα01 b a d, hα01 b a c, hβ01]; abel
  have hD12 : ∀ a b c d, D a c b d = -D a b c d := fun a b c d => by
    dsimp only [D]; rw [hα01 c b d, hα12 a c b, hβ12]; abel
  have hD23 : ∀ a b c d, D a b d c = -D a b c d := fun a b c d => by
    dsimp only [D]; rw [hα12 b d c, hα12 a d c, hβ23]; abel
  have hDdiag01 : ∀ a c d, D a a c d = 0 := fun a c d => by
    dsimp only [D]; rw [hαd01 a d, hαd01 a c, hβeq a a c d (Or.inl rfl)]; abel
  have hDdiag12 : ∀ a b d, D a b b d = 0 := fun a b d => by
    dsimp only [D]; rw [hαd01 b d, hαd12 a b, hβeq a b b d (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
    abel
  have hDdiag23 : ∀ a b c, D a b c c = 0 := fun a b c => by
    dsimp only [D]; rw [hαd12 b c, hαd12 a c, hβeq a b c c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
    abel
  have hord : ∀ a b c d : Fin 5, a < b → b < c → c < d → P a → P b → P c → P d → D a b c d = 0 := by
    intro a b c d hab hbc hcd ha hb hc hd
    dsimp only [D]
    have hcases : (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨
        (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4) ∨
        (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 4) ∨
        (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4) ∨
        (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4) := by
      rcases a with ⟨a, ha'⟩; rcases b with ⟨b, hb'⟩; rcases c with ⟨c, hc'⟩; rcases d with ⟨d, hd'⟩
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl]
      change a < b at hab; change b < c at hbc; change c < d at hcd
      omega
    rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [h0123 ha hb hc hd, sub_self]
    · rw [h0124 ha hb hc hd, sub_self]
    · rw [h0134 ha hb hc hd, sub_self]
    · rw [h0234 ha hb hc hd, sub_self]
    · rw [h1234 ha hb hc hd, sub_self]
  -- Sort `(i, j, k, l)` via adjacent swaps (bubble sort on 4 elements):
  have hsort3 : ∀ a b c d : Fin 5, a < b → b < c → P a → P b → P c → P d → D a b c d = 0 := by
    intro a b c d hab hbc ha hb hc hd
    rcases lt_trichotomy c d with hcd | rfl | hdc
    · exact hord a b c d hab hbc hcd ha hb hc hd
    · exact hDdiag23 a b c
    · rw [← neg_eq_zero, ← hD23]
      rcases lt_trichotomy b d with hbd | rfl | hdb
      · exact hord a b d c hab hbd hdc ha hb hd hc
      · exact hDdiag12 a b c
      · rw [← neg_eq_zero, ← hD12]
        rcases lt_trichotomy a d with had | rfl | hda
        · exact hord a d b c had hdb hbc ha hd hb hc
        · exact hDdiag01 a b c
        · rw [← neg_eq_zero, ← hD01]
          exact hord d a b c hda hab hbc hd ha hb hc
  have hsort2 : ∀ a b c d : Fin 5, a < b → P a → P b → P c → P d → D a b c d = 0 := by
    intro a b c d hab ha hb hc hd
    rcases lt_trichotomy b c with hbc | rfl | hcb
    · exact hsort3 a b c d hab hbc ha hb hc hd
    · exact hDdiag12 a b d
    · rw [← neg_eq_zero, ← hD12]
      rcases lt_trichotomy a c with hac | rfl | hca
      · exact hsort3 a c b d hac hcb ha hc hb hd
      · exact hDdiag01 a b d
      · rw [← neg_eq_zero, ← hD01]
        exact hsort3 c a b d hca hab hc ha hb hd
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hsort2 i j k l hij hi hj hk hl
  · exact hDdiag01 i k l
  · rw [← neg_eq_zero, ← hD01]
    exact hsort2 j i k l hji hj hi hk hl

/-- General alternating Čech-vanishing reduction on `Fin 6`:
an alternating 4-cochain `C` on `Fin 6` satisfies `δ C = 0` on all 5-tuples once it vanishes on
the 6 strictly increasing 5-tuples! -/
lemma alt4_cech_eq_zero_fin6 {M : Type*} [AddCommGroup M]
    (C : Fin 6 → Fin 6 → Fin 6 → Fin 6 → M)
    (h01 : ∀ i j k l, C j i k l = -C i j k l)
    (h12 : ∀ i j k l, C i k j l = -C i j k l)
    (h23 : ∀ i j k l, C i j l k = -C i j k l)
    (heq : ∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → C i j k l = 0)
    (P : Fin 6 → Prop)
    (hord : ∀ a b c d e : Fin 6, a < b → b < c → c < d → d < e →
      P a → P b → P c → P d → P e →
      C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0)
    {a b c d e : Fin 6} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) :
    C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0 := by
  let D : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → M := fun p q r s t =>
    C q r s t - C p r s t + C p q s t - C p q r t + C p q r s
  suffices D a b c d e = 0 from this
  have hD01 : ∀ p q r s t, D q p r s t = -D p q r s t := fun p q r s t => by
    dsimp only [D]; rw [h01 q p s t, h01 q p r t, h01 q p r s]; abel
  have hD12 : ∀ p q r s t, D p r q s t = -D p q r s t := fun p q r s t => by
    dsimp only [D]; rw [h01 r q s t, h12 p r q t, h12 p r q s]; abel
  have hD23 : ∀ p q r s t, D p q s r t = -D p q r s t := fun p q r s t => by
    dsimp only [D]; rw [h12 q s r t, h12 p s r t, h23 p q s r]; abel
  have hD34 : ∀ p q r s t, D p q r t s = -D p q r s t := fun p q r s t => by
    dsimp only [D]; rw [h23 q r t s, h23 p r t s, h23 p q t s]; abel
  have hDd01 : ∀ p r s t, D p p r s t = 0 := fun p r s t => by
    dsimp only [D]; rw [heq p p s t (Or.inl rfl), heq p p r t (Or.inl rfl),
      heq p p r s (Or.inl rfl)]; abel
  have hDd12 : ∀ p q s t, D p q q s t = 0 := fun p q s t => by
    dsimp only [D]; rw [heq q q s t (Or.inl rfl),
      heq p q q t (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      heq p q q s (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; abel
  have hDd23 : ∀ p q r t, D p q r r t = 0 := fun p q r t => by
    dsimp only [D]; rw [heq q r r t (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      heq p r r t (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      heq p q r r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]; abel
  have hDd34 : ∀ p q r s, D p q r s s = 0 := fun p q r s => by
    dsimp only [D]
    rw [heq q r s s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
      heq p r s s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
      heq p q s s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
    abel
  -- Insertion sort on 5 elements:
  have hs4 : ∀ p q r s t : Fin 6, p < q → q < r → r < s → P p → P q → P r → P s → P t →
      D p q r s t = 0 := by
    intro p q r s t hpq hqr hrs hp hq hr hs ht
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact hord p q r s t hpq hqr hrs hst hp hq hr hs ht
    · exact hDd34 p q r s
    · rw [← neg_eq_zero, ← hD34]
      rcases lt_trichotomy r t with hrt | rfl | htr
      · exact hord p q r t s hpq hqr hrt hts hp hq hr ht hs
      · exact hDd23 p q r s
      · rw [← neg_eq_zero, ← hD23]
        rcases lt_trichotomy q t with hqt | rfl | htq
        · exact hord p q t r s hpq hqt htr hrs hp hq ht hr hs
        · exact hDd12 p q r s
        · rw [← neg_eq_zero, ← hD12]
          rcases lt_trichotomy p t with hpt | rfl | htp
          · exact hord p t q r s hpt htq hqr hrs hp ht hq hr hs
          · exact hDd01 p q r s
          · rw [← neg_eq_zero, ← hD01]
            exact hord t p q r s htp hpq hqr hrs ht hp hq hr hs
  have hs3 : ∀ p q r s t : Fin 6, p < q → q < r → P p → P q → P r → P s → P t →
      D p q r s t = 0 := by
    intro p q r s t hpq hqr hp hq hr hs ht
    rcases lt_trichotomy r s with hrs | rfl | hsr
    · exact hs4 p q r s t hpq hqr hrs hp hq hr hs ht
    · exact hDd23 p q r t
    · rw [← neg_eq_zero, ← hD23]
      rcases lt_trichotomy q s with hqs | rfl | hsq
      · exact hs4 p q s r t hpq hqs hsr hp hq hs hr ht
      · exact hDd12 p q r t
      · rw [← neg_eq_zero, ← hD12]
        rcases lt_trichotomy p s with hps | rfl | hsp
        · exact hs4 p s q r t hps hsq hqr hp hs hq hr ht
        · exact hDd01 p q r t
        · rw [← neg_eq_zero, ← hD01]
          exact hs4 s p q r t hsp hpq hqr hs hp hq hr ht
  have hs2 : ∀ p q r s t : Fin 6, p < q → P p → P q → P r → P s → P t → D p q r s t = 0 := by
    intro p q r s t hpq hp hq hr hs ht
    rcases lt_trichotomy q r with hqr | rfl | hrq
    · exact hs3 p q r s t hpq hqr hp hq hr hs ht
    · exact hDd12 p q s t
    · rw [← neg_eq_zero, ← hD12]
      rcases lt_trichotomy p r with hpr | rfl | hrp
      · exact hs3 p r q s t hpr hrq hp hr hq hs ht
      · exact hDd01 p q s t
      · rw [← neg_eq_zero, ← hD01]
        exact hs3 r p q s t hrp hpq hr hp hq hs ht
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hs2 a b c d e hab ha hb hc hd he
  · exact hDd01 a c d e
  · rw [← neg_eq_zero, ← hD01]
    exact hs2 b a c d e hba hb ha hc hd he

/-! ### Exact Ambient 3-Cocycle `lambda3` and Coboundary `mu2` -/

/-- Ordered 3-cocycle `λ_{ijkl}` on `Fin 5` (`0` on `(0,1,2,3)` and `(0,1,2,4)`). -/
def lambda3Ord (f ft : Fin 6 → A) (i j k l : Fin 5) : A :=
  match i.1, j.1, k.1, l.1 with
  | 0, 1, 3, 4 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) then
      ft 1 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 -
      (3 / 4 : K) • (ft 4 * h.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 ^ 2)
    else 0
  | 1, 2, 3, 4 =>
    if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3) then
      ft 1 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 -
      (3 / 4 : K) • (ft 3 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 ^ 2)
    else 0
  | 0, 2, 3, 4 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      (-(ft 1 * f 5)) * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 -
      (3 / 4 : K) • (ft 4 * h.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 ^ 2) -
      (3 / 4 : K) • (ft 3 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 ^ 2)
    else 0
  | _, _, _, _ => 0

/-- Fully alternating ambient 3-cocycle `lambda3` on `Fin 5`. -/
def lambda3 (f ft : Fin 6 → A) (i j k l : Fin 5) : A :=
  alt4 (lambda3Ord (K := K) f ft) i j k l

/-- Ordered 2-cochain `μ_{ijk}` on `Fin 5` canceling all `∂_t f₃, ∂_t f₄` terms in `lambda3`. -/
def mu2Ord (f ft : Fin 6 → A) (i j k : Fin 5) : A :=
  match i.1, j.1, k.1 with
  | 0, 3, 4 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 4) then
      -(3 / 4 : K) • (ft 4 * h.1.unit⁻¹.1 * h.2.unit⁻¹.1 ^ 2)
    else 0
  | 2, 3, 4 =>
    if h : IsUnit (f 2) ∧ IsUnit (f 3) then
      (3 / 4 : K) • (ft 3 * h.1.unit⁻¹.1 * h.2.unit⁻¹.1 ^ 2)
    else 0
  | _, _, _ => 0

/-- Fully alternating 2-cochain `mu2` on `Fin 5`. -/
def mu2 (f ft : Fin 6 → A) (i j k : Fin 5) : A :=
  if i < j ∧ j < k then mu2Ord (K := K) f ft i j k
  else if i < k ∧ k < j then -mu2Ord (K := K) f ft i k j
  else if j < i ∧ i < k then -mu2Ord (K := K) f ft j i k
  else if j < k ∧ k < i then mu2Ord (K := K) f ft j k i
  else if k < i ∧ i < j then mu2Ord (K := K) f ft k i j
  else if k < j ∧ j < i then -mu2Ord (K := K) f ft k j i
  else 0

omit [CharZero K] in
lemma mu2_swap01 (f ft : Fin 6 → A) (i j k : Fin 5) :
    mu2 (K := K) f ft i j k = -mu2 (K := K) f ft j i k :=
  alt3_of_ord_swap01 (mu2Ord (K := K) f ft) i j k

omit [CharZero K] in
lemma mu2_swap12 (f ft : Fin 6 → A) (i j k : Fin 5) :
    mu2 (K := K) f ft i j k = -mu2 (K := K) f ft i k j :=
  alt3_of_ord_swap12 (mu2Ord (K := K) f ft) i j k

omit [CharZero K] in
lemma mu2_diag01 (f ft : Fin 6 → A) (i k : Fin 5) :
    mu2 (K := K) f ft i i k = 0 := by
  unfold mu2
  have hlt : ¬ (i < k ∧ k < i) := fun h => lt_asymm h.1 h.2
  simp only [lt_irrefl, hlt, false_and, and_false, ↓reduceIte]

/-! ### Proofs of the 5 Ordered Ambient Čech Identities `δ(cGysinA) = lambda3 * G_s` -/

private lemma clear_unit {a u : A} (hu : IsUnit u) (h : u * a = 0) : a = 0 := by
  calc a = (hu.unit⁻¹.1 * u) * a := by rw [isUnit_inv_mul hu, one_mul]
    _ = hu.unit⁻¹.1 * (u * a) := by ring
    _ = 0 := by rw [h, mul_zero]

omit [CharZero K] in
private lemma cech_cA_0123 {f ft : Fin 6 → A} {fz : Fin 6 → Fin 5 → A}
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (s : Fin 5) :
    rawCA123 (K := K) f ft fz u1 u2 u3 s - rawCA023 (K := K) f ft fz u0 u2 u3 s +
      rawCA013 (K := K) f ft fz u0 u1 u3 s = 0 := by
  unfold rawCA123 rawCA023 rawCA013
  set W := wedgeTS (K := K) (f 3) u3 2 (f 0) (ft 0) (fz 0) 3 (f 1) (ft 1) (fz 1) (ft 3) (fz 3) s
  have h0 := isUnit_mul_inv u0
  have h1 := isUnit_mul_inv u1
  have h2 := isUnit_mul_inv u2
  have h3 := isUnit_mul_inv u3
  have hcoef' :
      f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 -
      -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) +
      u0.unit⁻¹.1 * u1.unit⁻¹.1 = 0 := by
    calc f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 -
            -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) + u0.unit⁻¹.1 * u1.unit⁻¹.1
        = (f 0 * f 4 + f 1 * f 5 + f 2 * f 3) *
            (u0.unit⁻¹.1 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) := by
          linear_combination
            -(f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * h0 -
            (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * h1 -
            (u0.unit⁻¹.1 * u1.unit⁻¹.1 * u3.unit⁻¹.1 * f 3) * h2 -
            (u0.unit⁻¹.1 * u1.unit⁻¹.1) * h3
      _ = 0 := by
          have : f 0 * f 4 + f 1 * f 5 + f 2 * f 3 = 0 := by linear_combination hrel
          rw [this, zero_mul]
  calc f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * W -
        -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * W + u0.unit⁻¹.1 * u1.unit⁻¹.1 * W
      = (f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 -
          -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) + u0.unit⁻¹.1 * u1.unit⁻¹.1) * W := by
        ring
    _ = 0 := by rw [hcoef', zero_mul]

/-- Cleared-denominator polynomial form of `16 * f4^2 * wedgeTS`: zero inverses! -/
private def clearedW (f4 f4t f4s : A) (da : ℤ) (x xt xs : A) (db : ℤ) (y yt ys : A) : A :=
  (4 * f4 * xt - (da : A) * x * f4t) * (4 * f4 * ys - (db : A) * y * f4s) -
  (4 * f4 * yt - (db : A) * y * f4t) * (4 * f4 * xs - (da : A) * x * f4s)

private lemma mul_wedgeTS_eq_clearedW (f4 : A) (u4 : IsUnit f4) (da : ℤ) (x xt : A) (xz : Fin 5 → A)
    (db : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A) (s : Fin 5) :
    16 * f4 ^ 2 * wedgeTS (K := K) f4 u4 da x xt xz db y yt yz f4t f4z s =
      clearedW f4 f4t (f4z s) da x xt (xz s) db y yt (yz s) := by
  have hT : ∀ (d : ℤ) (w wt : A),
      4 * f4 * covT (K := K) f4 u4 d w wt f4t = 4 * f4 * wt - (d : A) * w * f4t := by
    intro d w wt
    unfold covT
    rw [Algebra.smul_def, mul_sub]
    have h4 : (4 : A) * algebraMap K A ((d : K) / 4) = (d : A) := by
      have : (4 : A) = algebraMap K A 4 := (map_ofNat (algebraMap K A) 4).symm
      rw [this, ← map_mul, mul_div_cancel₀ _ (by norm_num : (4 : K) ≠ 0), map_intCast]
    have hu := isUnit_mul_inv u4
    calc 4 * f4 * wt - 4 * f4 * (algebraMap K A ((d : K) / 4) * (w * u4.unit⁻¹.1 * f4t))
        = 4 * f4 * wt - ((4 : A) * algebraMap K A ((d : K) / 4)) * (f4 * u4.unit⁻¹.1) * w * f4t := by
          ring
      _ = 4 * f4 * wt - (d : A) * w * f4t := by rw [h4, hu, mul_one]
  have hS : ∀ (d : ℤ) (w : A) (wz : Fin 5 → A),
      4 * f4 * covS (K := K) f4 u4 d w wz f4z s = 4 * f4 * wz s - (d : A) * w * f4z s := by
    intro d w wz
    unfold covS
    rw [Algebra.smul_def, mul_sub]
    have h4 : (4 : A) * algebraMap K A ((d : K) / 4) = (d : A) := by
      have : (4 : A) = algebraMap K A 4 := (map_ofNat (algebraMap K A) 4).symm
      rw [this, ← map_mul, mul_div_cancel₀ _ (by norm_num : (4 : K) ≠ 0), map_intCast]
    have hu := isUnit_mul_inv u4
    calc 4 * f4 * wz s - 4 * f4 * (algebraMap K A ((d : K) / 4) * (w * u4.unit⁻¹.1 * f4z s))
        = 4 * f4 * wz s - ((4 : A) * algebraMap K A ((d : K) / 4)) * (f4 * u4.unit⁻¹.1) * w * f4z s := by
          ring
      _ = 4 * f4 * wz s - (d : A) * w * f4z s := by rw [h4, hu, mul_one]
  unfold wedgeTS clearedW
  calc 16 * f4 ^ 2 *
        (covT (K := K) f4 u4 da x xt f4t * covS (K := K) f4 u4 db y yz f4z s -
          covT (K := K) f4 u4 db y yt f4t * covS (K := K) f4 u4 da x xz f4z s)
      = (4 * f4 * covT (K := K) f4 u4 da x xt f4t) * (4 * f4 * covS (K := K) f4 u4 db y yz f4z s) -
        (4 * f4 * covT (K := K) f4 u4 db y yt f4t) * (4 * f4 * covS (K := K) f4 u4 da x xz f4z s) := by
          ring
    _ = _ := by rw [hT, hS, hT, hS]

private lemma cech_cA_0134 {f ft : Fin 6 → A} {fz : Fin 6 → Fin 5 → A} {Gs : A} (s : Fin 5)
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (hdt : ft 2 * f 3 + f 2 * ft 3 + ft 0 * f 4 + f 0 * ft 4 + ft 1 * f 5 + f 1 * ft 5 = 0)
    (hds : fz 2 s * f 3 + f 2 * fz 3 s + fz 0 s * f 4 + f 0 * fz 4 s + fz 1 s * f 5 + f 1 * fz 5 s = Gs)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    rawCA134 (K := K) f ft fz u1 u3 u4 s - rawCA034 (K := K) f ft fz u0 u3 u4 s +
      rawCA014 (K := K) f ft fz u0 u1 u4 s - rawCA013 (K := K) f ft fz u0 u1 u3 s =
    (ft 1 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 -
      (3 / 4 : K) • (ft 4 * u0.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2)) * Gs := by
  have h64unit : IsUnit (64 : A) := by
    have : IsUnit (64 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using this.map (algebraMap K A)
  apply sub_eq_zero.mp
  apply clear_unit h64unit
  apply clear_unit (u0.mul (u1.mul ((u3.pow 2).mul (u4.pow 3))))
  have h0 := isUnit_mul_inv u0
  have h1 := isUnit_mul_inv u1
  have h3 := isUnit_mul_inv u3
  have h4 := isUnit_mul_inv u4
  have hKhalf : (4 : A) * algebraMap K A (-(1 / 2 : K)) = -2 := by
    rw [(map_ofNat (algebraMap K A) 4).symm, ← map_mul,
      show (4 : K) * -(1 / 2 : K) = -2 by norm_num, map_neg, map_ofNat]
  have hK34 : (4 : A) * algebraMap K A (3 / 4 : K) = 3 := by
    rw [(map_ofNat (algebraMap K A) 4).symm, ← map_mul,
      show (4 : K) * (3 / 4 : K) = 3 by norm_num, map_ofNat]
  have hK48 : (64 : A) * algebraMap K A (3 / 4 : K) = 48 := by
    rw [(map_ofNat (algebraMap K A) 64).symm, ← map_mul,
      show (64 : K) * (3 / 4 : K) = 48 by norm_num, map_ofNat]
  have ht134 : 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * rawCA134 (K := K) f ft fz u1 u3 u4 s =
      -2 * f 0 * f 3 * f 4 *
        clearedW (f 4) (ft 4) (fz 4 s) 3 (f 1) (ft 1) (fz 1 s) 4 (f 3) (ft 3) (fz 3 s) := by
    unfold rawCA134
    rw [Algebra.smul_def, ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4]
    set W := wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s
    calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) *
          (algebraMap K A (-(1 / 2 : K)) * (u1.unit⁻¹.1 * u3.unit⁻¹.1 * W))
        = ((4 : A) * algebraMap K A (-(1 / 2 : K))) * f 0 * (f 1 * u1.unit⁻¹.1) *
            (f 3 * u3.unit⁻¹.1) * f 3 * f 4 * (16 * f 4 ^ 2 * W) := by ring
      _ = _ := by rw [hKhalf, h1, h3]; ring
  have ht034 : 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * rawCA034 (K := K) f ft fz u0 u3 u4 s =
      3 * f 1 * f 3 * f 4 *
        clearedW (f 4) (ft 4) (fz 4 s) 2 (f 0) (ft 0) (fz 0 s) 4 (f 3) (ft 3) (fz 3 s) +
      4 * f 1 * f 3 * f 5 *
        clearedW (f 4) (ft 4) (fz 4 s) 3 (f 1) (ft 1) (fz 1 s) 4 (f 3) (ft 3) (fz 3 s) -
      4 * f 1 * f 3 ^ 2 *
        clearedW (f 4) (ft 4) (fz 4 s) 3 (f 1) (ft 1) (fz 1 s) 3 (f 5) (ft 5) (fz 5 s) := by
    unfold rawCA034
    rw [Algebra.smul_def, mul_sub, mul_add,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4 2,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 3]
    set W1 := wedgeTS (K := K) (f 4) u4 2 (f 0) (ft 0) (fz 0) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s
    set W2 := wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s
    set W3 := wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 3 (f 5) (ft 5) (fz 5) (ft 4) (fz 4) s
    congr 1
    · congr 1
      · calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) *
              (algebraMap K A (3 / 4 : K) * (u0.unit⁻¹.1 * u3.unit⁻¹.1 * W1))
            = ((4 : A) * algebraMap K A (3 / 4 : K)) * (f 0 * u0.unit⁻¹.1) * f 1 *
                (f 3 * u3.unit⁻¹.1) * f 3 * f 4 * (16 * f 4 ^ 2 * W1) := by ring
          _ = _ := by rw [hK34, h0, h3]; ring
      · calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) *
              (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 * W2)
            = 4 * (f 0 * u0.unit⁻¹.1) * f 1 * (f 3 * u3.unit⁻¹.1) * f 3 * (f 4 * u4.unit⁻¹.1) *
                f 5 * (16 * f 4 ^ 2 * W2) := by ring
          _ = _ := by rw [h0, h3, h4]; ring
    · calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * (u0.unit⁻¹.1 * u4.unit⁻¹.1 * W3)
          = 4 * (f 0 * u0.unit⁻¹.1) * f 1 * f 3 ^ 2 * (f 4 * u4.unit⁻¹.1) * (16 * f 4 ^ 2 * W3) := by
            ring
        _ = _ := by rw [h0, h4]; ring
  have ht014 : 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * rawCA014 (K := K) f ft fz u0 u1 u4 s =
      -4 * f 3 ^ 3 *
        clearedW (f 4) (ft 4) (fz 4 s) 2 (f 2) (ft 2) (fz 2 s) 3 (f 1) (ft 1) (fz 1 s) := by
    unfold rawCA014 rawCA123
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4]
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set W := wedgeTS (K := K) (f 4) u4 2 (f 2) (ft 2) (fz 2) 3 (f 1) (ft 1) (fz 1) (ft 4) (fz 4) s
    calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) *
          (-(f 3 * u1.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1 * W))
        = -4 * (f 0 * u0.unit⁻¹.1) * (f 1 * u1.unit⁻¹.1) * f 3 ^ 3 * (f 4 * u4.unit⁻¹.1) *
            (16 * f 4 ^ 2 * W) := by ring
      _ = _ := by rw [h0, h1, h4]; ring
  have ht013 : 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * rawCA013 (K := K) f ft fz u0 u1 u3 s =
      4 * f 4 ^ 3 *
        clearedW (f 3) (ft 3) (fz 3 s) 2 (f 0) (ft 0) (fz 0 s) 3 (f 1) (ft 1) (fz 1 s) := by
    unfold rawCA013
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 3) u3]
    set W := wedgeTS (K := K) (f 3) u3 2 (f 0) (ft 0) (fz 0) 3 (f 1) (ft 1) (fz 1) (ft 3) (fz 3) s
    calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * (u0.unit⁻¹.1 * u1.unit⁻¹.1 * W)
        = 4 * (f 0 * u0.unit⁻¹.1) * (f 1 * u1.unit⁻¹.1) * f 4 ^ 3 * (16 * f 3 ^ 2 * W) := by ring
      _ = _ := by rw [h0, h1]; ring
  have htrhs : 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) *
        ((ft 1 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 -
          (3 / 4 : K) • (ft 4 * u0.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2)) * Gs) =
      (64 * f 3 ^ 2 * f 4 ^ 2 * ft 1 - 48 * f 1 * f 3 ^ 2 * f 4 * ft 4) * Gs := by
    rw [Algebra.smul_def]
    calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) *
          ((ft 1 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 -
            algebraMap K A (3 / 4 : K) * (ft 4 * u0.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2)) * Gs)
        = (64 * (f 0 * u0.unit⁻¹.1) * (f 1 * u1.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) * f 3 ^ 2 * f 4 ^ 2 * ft 1 -
            ((64 : A) * algebraMap K A (3 / 4 : K)) * (f 0 * u0.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) ^ 2 *
              f 1 * f 3 ^ 2 * f 4 * ft 4) * Gs := by ring
      _ = _ := by rw [hK48, h0, h1, h4]; ring
  have hre : ∀ x : A, (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * (64 * x) =
      64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * x := fun x => by ring
  rw [hre, mul_sub, mul_sub, mul_add, mul_sub, ht134, ht034, ht014, ht013, htrhs, ← hds]
  unfold clearedW
  simp only [Int.cast_ofNat]
  linear_combination
    (16 * f 3 ^ 2 * f 4 * (3 * f 1 * fz 4 s - 4 * f 4 * fz 1 s)) * hdt +
    (16 * f 3 * f 4 * (3 * f 1 * fz 3 s * ft 4 - 3 * f 1 * fz 4 s * ft 3 +
      2 * f 3 * fz 1 s * ft 4 - 2 * f 3 * fz 4 s * ft 1 +
      4 * f 4 * fz 1 s * ft 3 - 4 * f 4 * fz 3 s * ft 1)) * hrel

private lemma cech_cA_0234 {f ft : Fin 6 → A} {fz : Fin 6 → Fin 5 → A} {Gs : A} (s : Fin 5)
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (hdt : ft 2 * f 3 + f 2 * ft 3 + ft 0 * f 4 + f 0 * ft 4 + ft 1 * f 5 + f 1 * ft 5 = 0)
    (hds : fz 2 s * f 3 + f 2 * fz 3 s + fz 0 s * f 4 + f 0 * fz 4 s + fz 1 s * f 5 + f 1 * fz 5 s = Gs)
    (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    rawCA234 (K := K) f ft fz u2 u3 u4 s - rawCA034 (K := K) f ft fz u0 u3 u4 s +
      rawCA024 (K := K) f ft fz u0 u2 u4 s - rawCA023 (K := K) f ft fz u0 u2 u3 s =
    ((-(ft 1 * f 5)) * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 -
      (3 / 4 : K) • (ft 4 * u0.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2) -
      (3 / 4 : K) • (ft 3 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2)) * Gs := by
  have h64unit : IsUnit (64 : A) := by
    have : IsUnit (64 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using this.map (algebraMap K A)
  apply sub_eq_zero.mp
  apply clear_unit h64unit
  apply clear_unit (u0.mul (u2.mul ((u3.pow 3).mul (u4.pow 3))))
  have h0 := isUnit_mul_inv u0
  have h2 := isUnit_mul_inv u2
  have h3 := isUnit_mul_inv u3
  have h4 := isUnit_mul_inv u4
  have hK34 : (4 : A) * algebraMap K A (3 / 4 : K) = 3 := by
    rw [(map_ofNat (algebraMap K A) 4).symm, ← map_mul,
      show (4 : K) * (3 / 4 : K) = 3 by norm_num, map_ofNat]
  have hK48 : (64 : A) * algebraMap K A (3 / 4 : K) = 48 := by
    rw [(map_ofNat (algebraMap K A) 64).symm, ← map_mul,
      show (64 : K) * (3 / 4 : K) = 48 by norm_num, map_ofNat]
  have ht234 : 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * rawCA234 (K := K) f ft fz u2 u3 u4 s =
      -(3 * f 0 * f 3 * f 4 ^ 2 *
          clearedW (f 3) (ft 3) (fz 3 s) 2 (f 2) (ft 2) (fz 2 s) 4 (f 4) (ft 4) (fz 4 s) +
        4 * f 0 * f 5 * f 4 ^ 2 *
          clearedW (f 3) (ft 3) (fz 3 s) 3 (f 1) (ft 1) (fz 1 s) 4 (f 4) (ft 4) (fz 4 s) -
        4 * f 0 * f 4 ^ 3 *
          clearedW (f 3) (ft 3) (fz 3 s) 3 (f 1) (ft 1) (fz 1 s) 3 (f 5) (ft 5) (fz 5 s)) := by
    unfold rawCA234 rawCA034
    rw [Algebra.smul_def, mul_neg, mul_sub, mul_add]
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 3) u3 2,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 3) u3 3 (f 1) (ft 1) (fz 1) 4,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 3) u3 3 (f 1) (ft 1) (fz 1) 3]
    set W1 := wedgeTS (K := K) (f 3) u3 2 (f 2) (ft 2) (fz 2) 4 (f 4) (ft 4) (fz 4) (ft 3) (fz 3) s
    set W2 := wedgeTS (K := K) (f 3) u3 3 (f 1) (ft 1) (fz 1) 4 (f 4) (ft 4) (fz 4) (ft 3) (fz 3) s
    set W3 := wedgeTS (K := K) (f 3) u3 3 (f 1) (ft 1) (fz 1) 3 (f 5) (ft 5) (fz 5) (ft 3) (fz 3) s
    congr 1; congr 1
    · congr 1
      · calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
              (algebraMap K A (3 / 4 : K) * (u2.unit⁻¹.1 * u4.unit⁻¹.1 * W1))
            = ((4 : A) * algebraMap K A (3 / 4 : K)) * f 0 * (f 2 * u2.unit⁻¹.1) *
                (f 4 * u4.unit⁻¹.1) * f 3 * f 4 ^ 2 * (16 * f 3 ^ 2 * W1) := by ring
          _ = _ := by rw [hK34, h2, h4]; ring
      · calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
              (f 5 * u2.unit⁻¹.1 * u4.unit⁻¹.1 * u3.unit⁻¹.1 * W2)
            = 4 * f 0 * (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) *
                f 5 * f 4 ^ 2 * (16 * f 3 ^ 2 * W2) := by ring
          _ = _ := by rw [h2, h3, h4]; ring
    · calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * (u2.unit⁻¹.1 * u3.unit⁻¹.1 * W3)
          = 4 * f 0 * (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * f 4 ^ 3 * (16 * f 3 ^ 2 * W3) := by
            ring
        _ = _ := by rw [h2, h3]; ring
  have ht034 : 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * rawCA034 (K := K) f ft fz u0 u3 u4 s =
      3 * f 2 * f 3 ^ 2 * f 4 *
        clearedW (f 4) (ft 4) (fz 4 s) 2 (f 0) (ft 0) (fz 0 s) 4 (f 3) (ft 3) (fz 3 s) +
      4 * f 2 * f 5 * f 3 ^ 2 *
        clearedW (f 4) (ft 4) (fz 4 s) 3 (f 1) (ft 1) (fz 1 s) 4 (f 3) (ft 3) (fz 3 s) -
      4 * f 2 * f 3 ^ 3 *
        clearedW (f 4) (ft 4) (fz 4 s) 3 (f 1) (ft 1) (fz 1 s) 3 (f 5) (ft 5) (fz 5 s) := by
    unfold rawCA034
    rw [Algebra.smul_def, mul_sub, mul_add,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4 2,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 3]
    set W1 := wedgeTS (K := K) (f 4) u4 2 (f 0) (ft 0) (fz 0) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s
    set W2 := wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s
    set W3 := wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 3 (f 5) (ft 5) (fz 5) (ft 4) (fz 4) s
    congr 1
    · congr 1
      · calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
              (algebraMap K A (3 / 4 : K) * (u0.unit⁻¹.1 * u3.unit⁻¹.1 * W1))
            = ((4 : A) * algebraMap K A (3 / 4 : K)) * (f 0 * u0.unit⁻¹.1) * f 2 *
                (f 3 * u3.unit⁻¹.1) * f 3 ^ 2 * f 4 * (16 * f 4 ^ 2 * W1) := by ring
          _ = _ := by rw [hK34, h0, h3]; ring
      · calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
              (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 * W2)
            = 4 * (f 0 * u0.unit⁻¹.1) * f 2 * (f 3 * u3.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) *
                f 5 * f 3 ^ 2 * (16 * f 4 ^ 2 * W2) := by ring
          _ = _ := by rw [h0, h3, h4]; ring
    · calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * (u0.unit⁻¹.1 * u4.unit⁻¹.1 * W3)
          = 4 * (f 0 * u0.unit⁻¹.1) * f 2 * f 3 ^ 3 * (f 4 * u4.unit⁻¹.1) * (16 * f 4 ^ 2 * W3) := by
            ring
        _ = _ := by rw [h0, h4]; ring
  have ht024 : 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * rawCA024 (K := K) f ft fz u0 u2 u4 s =
      4 * f 5 * f 3 ^ 3 *
        clearedW (f 4) (ft 4) (fz 4 s) 2 (f 2) (ft 2) (fz 2 s) 3 (f 1) (ft 1) (fz 1 s) := by
    unfold rawCA024 rawCA023
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4]
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_mul, neg_neg]
    set W := wedgeTS (K := K) (f 4) u4 2 (f 2) (ft 2) (fz 2) 3 (f 1) (ft 1) (fz 1) (ft 4) (fz 4) s
    calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
          (f 5 * u2.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1 * W)
        = 4 * (f 0 * u0.unit⁻¹.1) * (f 2 * u2.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) *
            f 5 * f 3 ^ 3 * (16 * f 4 ^ 2 * W) := by ring
      _ = _ := by rw [h0, h2, h4]; ring
  have ht023 : 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * rawCA023 (K := K) f ft fz u0 u2 u3 s =
      -(4 * f 5 * f 4 ^ 3 *
        clearedW (f 3) (ft 3) (fz 3 s) 2 (f 0) (ft 0) (fz 0 s) 3 (f 1) (ft 1) (fz 1 s)) := by
    unfold rawCA023
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 3) u3]
    set W := wedgeTS (K := K) (f 3) u3 2 (f 0) (ft 0) (fz 0) 3 (f 1) (ft 1) (fz 1) (ft 3) (fz 3) s
    calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
          (-(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * W)
        = -(4 * (f 0 * u0.unit⁻¹.1) * (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) *
            f 5 * f 4 ^ 3 * (16 * f 3 ^ 2 * W)) := by ring
      _ = _ := by rw [h0, h2, h3]; ring
  have htrhs : 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
        (((-(ft 1 * f 5)) * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 -
          (3 / 4 : K) • (ft 4 * u0.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2) -
          (3 / 4 : K) • (ft 3 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2)) * Gs) =
      (-64 * ft 1 * f 5 * f 3 ^ 2 * f 4 ^ 2 - 48 * ft 4 * f 2 * f 3 ^ 3 * f 4 -
        48 * ft 3 * f 0 * f 3 * f 4 ^ 3) * Gs := by
    rw [Algebra.smul_def, Algebra.smul_def]
    calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
          (((-(ft 1 * f 5)) * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 -
            algebraMap K A (3 / 4 : K) * (ft 4 * u0.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2) -
            algebraMap K A (3 / 4 : K) * (ft 3 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2)) * Gs)
        = (-64 * (f 0 * u0.unit⁻¹.1) * (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) *
              (f 4 * u4.unit⁻¹.1) * ft 1 * f 5 * f 3 ^ 2 * f 4 ^ 2 -
            ((64 : A) * algebraMap K A (3 / 4 : K)) * (f 0 * u0.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) ^ 2 *
              ft 4 * f 2 * f 3 ^ 3 * f 4 -
            ((64 : A) * algebraMap K A (3 / 4 : K)) * (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) ^ 2 *
              ft 3 * f 0 * f 3 * f 4 ^ 3) * Gs := by ring
      _ = _ := by rw [hK48, h0, h2, h3, h4]; ring
  have hre : ∀ x : A, (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * (64 * x) =
      64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * x := fun x => by ring
  rw [hre, mul_sub, mul_sub, mul_add, mul_sub, ht234, ht034, ht024, ht023, htrhs, ← hds]
  unfold clearedW
  simp only [Int.cast_ofNat]
  linear_combination
    (-16 * f 3 * f 4 * (3 * f 1 * f 4 * f 5 * fz 3 s - 3 * f 2 * f 3 ^ 2 * fz 4 s +
      3 * f 2 * f 3 * f 4 * fz 3 s - 4 * f 3 * f 4 * f 5 * fz 1 s)) * hdt +
    (16 * f 3 * f 4 * (3 * f 0 * f 4 * fz 4 s * ft 3 + 3 * f 1 * f 4 * fz 3 s * ft 5 +
      3 * f 2 * f 3 * fz 3 s * ft 4 - 3 * f 2 * f 3 * fz 4 s * ft 3 +
      3 * f 2 * f 4 * fz 3 s * ft 3 + 3 * f 3 ^ 2 * fz 2 s * ft 4 -
      3 * f 3 ^ 2 * fz 4 s * ft 2 - 4 * f 3 * f 4 * fz 1 s * ft 5 +
      3 * f 3 * f 4 * fz 3 s * ft 2 + 4 * f 3 * f 4 * fz 5 s * ft 1 +
      3 * f 4 ^ 2 * fz 0 s * ft 3 + 3 * f 4 * f 5 * fz 3 s * ft 1)) * hrel

private lemma rawCA134_swap {f ft : Fin 6 → A} {fz : Fin 6 → Fin 5 → A}
    (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) (s : Fin 5) :
    rawCA134 (K := K) (swapF f) (swapF ft) (swapF fz) u1 u4 u3 s =
      -rawCA134 (K := K) f ft fz u1 u3 u4 s := by
  have h16 : IsUnit (16 : A) := by
    have : IsUnit (16 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using this.map (algebraMap K A)
  apply sub_eq_zero.mp
  apply clear_unit h16
  apply clear_unit (u1.mul ((u3.pow 2).mul (u4.pow 2)))
  have h1 := isUnit_mul_inv u1
  have h3 := isUnit_mul_inv u3
  have h4 := isUnit_mul_inv u4
  rw [sub_neg_eq_add, mul_add, mul_add]
  unfold rawCA134
  simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def]
  have hL : f 1 * (f 3 ^ 2 * f 4 ^ 2) * (16 * (algebraMap K A (-(1 / 2 : K)) *
        (u1.unit⁻¹.1 * u4.unit⁻¹.1 *
          wedgeTS (K := K) (f 3) u3 3 (f 1) (ft 1) (fz 1) 4 (f 4) (ft 4) (fz 4) (ft 3) (fz 3) s))) =
      algebraMap K A (-(1 / 2 : K)) * f 4 *
        clearedW (f 3) (ft 3) (fz 3 s) 3 (f 1) (ft 1) (fz 1 s) 4 (f 4) (ft 4) (fz 4 s) := by
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 3) u3]
    set W := wedgeTS (K := K) (f 3) u3 3 (f 1) (ft 1) (fz 1) 4 (f 4) (ft 4) (fz 4) (ft 3) (fz 3) s
    calc f 1 * (f 3 ^ 2 * f 4 ^ 2) * (16 * (algebraMap K A (-(1 / 2 : K)) * (u1.unit⁻¹.1 * u4.unit⁻¹.1 * W)))
        = algebraMap K A (-(1 / 2 : K)) * (f 1 * u1.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) * f 4 *
            (16 * f 3 ^ 2 * W) := by ring
      _ = _ := by rw [h1, h4]; ring
  have hR : f 1 * (f 3 ^ 2 * f 4 ^ 2) * (16 * (algebraMap K A (-(1 / 2 : K)) *
        (u1.unit⁻¹.1 * u3.unit⁻¹.1 *
          wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s))) =
      algebraMap K A (-(1 / 2 : K)) * f 3 *
        clearedW (f 4) (ft 4) (fz 4 s) 3 (f 1) (ft 1) (fz 1 s) 4 (f 3) (ft 3) (fz 3 s) := by
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4]
    set W := wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s
    calc f 1 * (f 3 ^ 2 * f 4 ^ 2) * (16 * (algebraMap K A (-(1 / 2 : K)) * (u1.unit⁻¹.1 * u3.unit⁻¹.1 * W)))
        = algebraMap K A (-(1 / 2 : K)) * (f 1 * u1.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * f 3 *
            (16 * f 4 ^ 2 * W) := by ring
      _ = _ := by rw [h1, h3]; ring
  rw [hL, hR]
  unfold clearedW
  simp only [Int.cast_ofNat]
  ring

/-- **Master Ambient Čech Identity (`δ(cGysinA)(i,j,k,l)(s) = lambda3(i,j,k,l) * G_s`):**
Holds for ALL `i j k l : Fin 5` (on the intersection where `f i, f j, f k, f l` are units) and
ALL `s : Fin 5`! -/
theorem cGysinA_cech {f ft : Fin 6 → A} {fz : Fin 6 → Fin 5 → A} {G : Fin 5 → A}
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (hdt : ft 2 * f 3 + f 2 * ft 3 + ft 0 * f 4 + f 0 * ft 4 + ft 1 * f 5 + f 1 * ft 5 = 0)
    (hds : ∀ s : Fin 5,
      fz 2 s * f 3 + f 2 * fz 3 s + fz 0 s * f 4 + f 0 * fz 4 s + fz 1 s * f 5 + f 1 * fz 5 s = G s)
    {i j k l : Fin 5}
    (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc))
    (uk : IsUnit (f k.castSucc)) (ul : IsUnit (f l.castSucc)) (s : Fin 5) :
    cGysinA (K := K) f ft fz j k l s - cGysinA (K := K) f ft fz i k l s +
      cGysinA (K := K) f ft fz i j l s - cGysinA (K := K) f ft fz i j k s =
    lambda3 (K := K) f ft i j k l * G s := by
  have hrel_swap : swapF f 2 * swapF f 3 + swapF f 0 * swapF f 4 + swapF f 1 * swapF f 5 = 0 := by
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hrel
  have hdt_swap : swapF ft 2 * swapF f 3 + swapF f 2 * swapF ft 3 + swapF ft 0 * swapF f 4 +
      swapF f 0 * swapF ft 4 + swapF ft 1 * swapF f 5 + swapF f 1 * swapF ft 5 = 0 := by
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hdt
  have hds_swap : swapF fz 2 s * swapF f 3 + swapF f 2 * swapF fz 3 s + swapF fz 0 s * swapF f 4 +
      swapF f 0 * swapF fz 4 s + swapF fz 1 s * swapF f 5 + swapF f 1 * swapF fz 5 s = G s := by
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hds s
  refine alt3_cech_eq_alt4
    (fun a b c => cGysinA (K := K) f ft fz a b c s)
    (fun a b c d => lambda3 (K := K) f ft a b c d * G s)
    (fun a b c => cGysinA_swap01 f ft fz a b c s)
    (fun a b c => cGysinA_swap12 f ft fz a b c s)
    (fun a c => cGysinA_diag01 f ft fz a c s)
    (fun a b c d => by rw [lambda3, alt4_swap01, neg_mul]; rfl)
    (fun a b c d => by rw [lambda3, alt4_swap12, neg_mul]; rfl)
    (fun a b c d => by rw [lambda3, alt4_swap23, neg_mul]; rfl)
    (fun a b c d h => by rw [lambda3, alt4_eq_zero_of_eq _ h, zero_mul])
    (fun a : Fin 5 => IsUnit (f a.castSucc)) ?_ ?_ ?_ ?_ ?_ ui uj uk ul
  · intro u0 u1 u2 u3
    have hlam : lambda3 (K := K) f ft 0 1 2 3 = 0 := by
      rw [lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]; rfl
    rw [hlam, zero_mul]
    simp only [cGysinA, show (1 : Fin 5) < 2 by decide, show (2 : Fin 5) < 3 by decide,
      show (0 : Fin 5) < 2 by decide, show (0 : Fin 5) < 1 by decide, show (1 : Fin 5) < 3 by decide,
      and_self, ↓reduceIte, cGysinAOrd, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).1 = 3 by rfl]
    have h0 : IsUnit (f 0) := u0; have h1 : IsUnit (f 1) := u1
    have h2 : IsUnit (f 2) := u2; have h3 : IsUnit (f 3) := u3
    simp only [h0, h1, h2, h3, and_self, ↓reduceDIte, sub_zero]
    exact cech_cA_0123 hrel h0 h1 h2 h3 s
  · intro u0 u1 u2 u4
    have hlam : lambda3 (K := K) f ft 0 1 2 4 = 0 := by
      rw [lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]; rfl
    rw [hlam, zero_mul]
    simp only [cGysinA, show (1 : Fin 5) < 2 by decide, show (2 : Fin 5) < 4 by decide,
      show (0 : Fin 5) < 2 by decide, show (0 : Fin 5) < 1 by decide, show (1 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, cGysinAOrd, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (4 : Fin 5).1 = 4 by rfl]
    have h0 : IsUnit (f 0) := u0; have h1 : IsUnit (f 1) := u1
    have h2 : IsUnit (f 2) := u2; have h4 : IsUnit (f 4) := u4
    simp only [h0, h1, h2, h4, and_self, ↓reduceDIte, sub_zero]
    unfold rawCA124 rawCA024 rawCA014
    have hsw := cech_cA_0123 (K := K) (ft := swapF ft) (fz := swapF fz) hrel_swap h2 h1 h0 h4 s
    linear_combination -hsw
  · intro u0 u1 u3 u4
    have h0 : IsUnit (f 0) := u0; have h1 : IsUnit (f 1) := u1
    have h3 : IsUnit (f 3) := u3; have h4 : IsUnit (f 4) := u4
    rw [lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [cGysinA, show (1 : Fin 5) < 3 by decide, show (3 : Fin 5) < 4 by decide,
      show (0 : Fin 5) < 3 by decide, show (0 : Fin 5) < 1 by decide, show (1 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, cGysinAOrd, lambda3Ord, Fin.val_zero, Fin.val_one,
      show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
      h0, h1, h3, h4, and_self, ↓reduceDIte]
    exact cech_cA_0134 s hrel hdt (hds s) h0 h1 h3 h4
  · intro u1 u2 u3 u4
    have h1 : IsUnit (f 1) := u1; have h2 : IsUnit (f 2) := u2
    have h3 : IsUnit (f 3) := u3; have h4 : IsUnit (f 4) := u4
    rw [lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [cGysinA, show (2 : Fin 5) < 3 by decide, show (3 : Fin 5) < 4 by decide,
      show (1 : Fin 5) < 3 by decide, show (1 : Fin 5) < 2 by decide, show (2 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, cGysinAOrd, lambda3Ord, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
      h1, h2, h3, h4, and_self, ↓reduceDIte]
    have hsw := cech_cA_0134 (K := K) s hrel_swap hdt_swap hds_swap h2 h1 h4 h3
    have h134 := rawCA134_swap (K := K) (f := f) (ft := ft) (fz := fz) h1 h3 h4 s
    have h034 : rawCA034 (K := K) (swapF f) (swapF ft) (swapF fz) h2 h4 h3 s =
        -rawCA234 (K := K) f ft fz h2 h3 h4 s := by unfold rawCA234; rw [neg_neg]
    have h014 : rawCA014 (K := K) (swapF f) (swapF ft) (swapF fz) h2 h1 h3 s =
        -rawCA123 (K := K) f ft fz h1 h2 h3 s := by
      unfold rawCA014 rawCA123
      simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h013 : rawCA013 (K := K) (swapF f) (swapF ft) (swapF fz) h2 h1 h4 s =
        -rawCA124 (K := K) f ft fz h1 h2 h4 s := by unfold rawCA124; rw [neg_neg]
    rw [h134, h034, h014, h013] at hsw
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsw
    linear_combination hsw
  · intro u0 u2 u3 u4
    have h0 : IsUnit (f 0) := u0; have h2 : IsUnit (f 2) := u2
    have h3 : IsUnit (f 3) := u3; have h4 : IsUnit (f 4) := u4
    rw [lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [cGysinA, show (2 : Fin 5) < 3 by decide, show (3 : Fin 5) < 4 by decide,
      show (0 : Fin 5) < 3 by decide, show (0 : Fin 5) < 2 by decide, show (2 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, cGysinAOrd, lambda3Ord, Fin.val_zero, Fin.val_two,
      show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
      h0, h2, h3, h4, and_self, ↓reduceDIte]
    exact cech_cA_0234 s hrel hdt (hds s) h0 h2 h3 h4

/-! ### Part 4: Exact Six-Open Artinian Bridge `bridge6` -/

/-- The 6 open-cover generators `![f 0, f 1, f 2, f 3, f 4, q5]` (`q5 = 3 Q₁²`). -/
def cov6Gen (f : Fin 6 → A) (q5 : A) : Fin 6 → A :=
  ![f 0, f 1, f 2, f 3, f 4, q5]

/-- Ordered 6-open Artinian bridge `C_{ijkl}` (8 nonzero entries, homogeneous weight `-9`). -/
def bridge6Ord (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) : A :=
  match i.1, j.1, k.1, l.1 with
  | 0, 1, 3, 4 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) then
      h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1
    else 0
  | 1, 2, 3, 4 =>
    if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3) then
      h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1
    else 0
  | 0, 2, 3, 4 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      (-f 5) * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1
    else 0
  | 1, 2, 4, 5 =>
    if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit q5 then
      -(h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1)
    else 0
  | 1, 3, 4, 5 =>
    if h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit q5 then
      -(w_u * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1)
    else 0
  | 0, 2, 4, 5 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4) ∧ IsUnit q5 then
      f 5 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1
    else 0
  | 0, 3, 4, 5 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4) ∧ IsUnit q5 then
      w_u * f 5 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1
    else 0
  | 0, 1, 4, 5 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) ∧ IsUnit q5 then
      -(f 3 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1)
    else 0
  | _, _, _, _ => 0

/-- Fully alternating 6-open Artinian bridge `bridge6` on `Fin 6`. -/
def bridge6 (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) : A :=
  alt4 (bridge6Ord f q5 w_u) i j k l

lemma bridge6_swap01 (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) :
    bridge6 f q5 w_u j i k l = -bridge6 f q5 w_u i j k l :=
  alt4_swap01 _ i j k l

lemma bridge6_swap12 (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) :
    bridge6 f q5 w_u i k j l = -bridge6 f q5 w_u i j k l :=
  alt4_swap12 _ i j k l

lemma bridge6_swap23 (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) :
    bridge6 f q5 w_u i j l k = -bridge6 f q5 w_u i j k l :=
  alt4_swap23 _ i j k l

/-- Exact Artinian top entry `bridge6(0, 1, 5, 4) = +f₃ / (f₀ f₁ q₅ f₄)`! -/
theorem bridge6_0154 (f : Fin 6 → A) (q5 w_u : A)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) (u5 : IsUnit q5) :
    bridge6 f q5 w_u 0 1 5 4 =
      f 3 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1 := by
  rw [bridge6_swap23, bridge6, alt4_of_lt _ (by decide) (by decide) (by decide), bridge6Ord]
  simp only [Fin.val_zero, Fin.val_one, show (4 : Fin 6).1 = 4 by rfl, show (5 : Fin 6).1 = 5 by rfl,
    u0, u1, u4, u5, and_self, ↓reduceDIte, neg_neg]

omit [CharZero K] in
/-- **Exact Coboundary Reduction (`lambda3 + δ(mu2) = ft 1 * bridge6|_{Fin 5}`):**
Adding `δ(mu2)` cancels every `∂_t f₃` and `∂_t f₄` term in `lambda3`, leaving `ft 1 * bridge6`! -/
theorem lambda3_add_cech_mu2 (f ft : Fin 6 → A) (q5 w_u : A)
    {i j k l : Fin 5}
    (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc))
    (uk : IsUnit (f k.castSucc)) (ul : IsUnit (f l.castSucc)) :
    lambda3 (K := K) f ft i j k l +
      (mu2 (K := K) f ft j k l - mu2 (K := K) f ft i k l +
        mu2 (K := K) f ft i j l - mu2 (K := K) f ft i j k) =
    ft 1 * bridge6 f q5 w_u i.castSucc j.castSucc k.castSucc l.castSucc := by
  have hre : ∀ x y z : A, x + y = z ↔ y = z - x := fun x y z =>
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [hre]
  refine alt3_cech_eq_alt4
    (mu2 (K := K) f ft)
    (fun a b c d =>
      ft 1 * bridge6 f q5 w_u a.castSucc b.castSucc c.castSucc d.castSucc -
      lambda3 (K := K) f ft a b c d)
    (mu2_swap01 f ft) (mu2_swap12 f ft) (mu2_diag01 f ft)
    (fun a b c d => by rw [bridge6_swap01, lambda3, lambda3, alt4_swap01]; ring)
    (fun a b c d => by rw [bridge6_swap12, lambda3, lambda3, alt4_swap12]; ring)
    (fun a b c d => by rw [bridge6_swap23, lambda3, lambda3, alt4_swap23]; ring)
    (fun a b c d h => by
      have h' : a.castSucc = b.castSucc ∨ a.castSucc = c.castSucc ∨ a.castSucc = d.castSucc ∨
          b.castSucc = c.castSucc ∨ b.castSucc = d.castSucc ∨ c.castSucc = d.castSucc := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [bridge6, alt4_eq_zero_of_eq _ h', lambda3, alt4_eq_zero_of_eq _ h, mul_zero, sub_zero])
    (fun a : Fin 5 => IsUnit (f a.castSucc)) ?_ ?_ ?_ ?_ ?_ ui uj uk ul
  · intro _ _ _ _
    rw [bridge6, alt4_of_lt _ (by decide) (by decide) (by decide),
      lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp [mu2, mu2Ord, bridge6Ord, lambda3Ord]
  · intro _ _ _ _
    rw [bridge6, alt4_of_lt _ (by decide) (by decide) (by decide),
      lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp [mu2, mu2Ord, bridge6Ord, lambda3Ord]
  · intro u0 u1 u3 u4
    have h0 : IsUnit (f 0) := u0; have h1 : IsUnit (f 1) := u1
    have h4 : IsUnit (f 4) := u4
    rw [bridge6, alt4_of_lt _ (by decide) (by decide) (by decide),
      lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [mu2, show (1 : Fin 5) < 3 by decide, show (3 : Fin 5) < 4 by decide,
      show (0 : Fin 5) < 3 by decide, show (0 : Fin 5) < 1 by decide, show (1 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, mu2Ord, bridge6Ord, lambda3Ord, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.val_zero, Fin.val_one, show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
      show ((3 : Fin 5).castSucc : Fin 6).1 = 3 by rfl,
      show ((4 : Fin 5).castSucc : Fin 6).1 = 4 by rfl,
      h0, h1, h4, and_self, ↓reduceDIte, Algebra.smul_def, map_neg]
    ring
  · intro u1 u2 u3 u4
    have h1 : IsUnit (f 1) := u1; have h2 : IsUnit (f 2) := u2
    have h3 : IsUnit (f 3) := u3
    rw [bridge6, alt4_of_lt _ (by decide) (by decide) (by decide),
      lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [mu2, show (2 : Fin 5) < 3 by decide, show (3 : Fin 5) < 4 by decide,
      show (1 : Fin 5) < 3 by decide, show (1 : Fin 5) < 2 by decide, show (2 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, mu2Ord, bridge6Ord, lambda3Ord, Fin.castSucc_one,
      Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
      show ((2 : Fin 5).castSucc : Fin 6).1 = 2 by rfl,
      show ((3 : Fin 5).castSucc : Fin 6).1 = 3 by rfl,
      show ((4 : Fin 5).castSucc : Fin 6).1 = 4 by rfl,
      h1, h2, h3, and_self, ↓reduceDIte, Algebra.smul_def]
    ring
  · intro u0 u2 u3 u4
    have h0 : IsUnit (f 0) := u0; have h2 : IsUnit (f 2) := u2
    have h3 : IsUnit (f 3) := u3; have h4 : IsUnit (f 4) := u4
    rw [bridge6, alt4_of_lt _ (by decide) (by decide) (by decide),
      lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [mu2, show (2 : Fin 5) < 3 by decide, show (3 : Fin 5) < 4 by decide,
      show (0 : Fin 5) < 3 by decide, show (0 : Fin 5) < 2 by decide, show (2 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, mu2Ord, bridge6Ord, lambda3Ord, Fin.castSucc_zero,
      Fin.val_zero, Fin.val_two, show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
      show ((2 : Fin 5).castSucc : Fin 6).1 = 2 by rfl,
      show ((3 : Fin 5).castSucc : Fin 6).1 = 3 by rfl,
      show ((4 : Fin 5).castSucc : Fin 6).1 = 4 by rfl,
      h0, h2, h3, h4, and_self, ↓reduceDIte, Algebra.smul_def, map_neg]
    ring

/-- **Master Six-Open Cocycle Theorem (`δ(bridge6) = 0` on ALL 5-tuples in `Fin 6`):**
Requires ONLY the two algebraic equations `f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0` and
`q5 = f 3 - f 2 * w_u`! -/
theorem bridge6_cech {f : Fin 6 → A} {q5 w_u : A}
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (hq5 : q5 = f 3 - f 2 * w_u)
    {a b c d e : Fin 6}
    (ua : IsUnit (cov6Gen f q5 a)) (ub : IsUnit (cov6Gen f q5 b))
    (uc : IsUnit (cov6Gen f q5 c)) (ud : IsUnit (cov6Gen f q5 d)) (ue : IsUnit (cov6Gen f q5 e)) :
    bridge6 f q5 w_u b c d e - bridge6 f q5 w_u a c d e + bridge6 f q5 w_u a b d e -
      bridge6 f q5 w_u a b c e + bridge6 f q5 w_u a b c d = 0 := by
  refine alt4_cech_eq_zero_fin6 (bridge6 f q5 w_u)
    (bridge6_swap01 f q5 w_u) (bridge6_swap12 f q5 w_u) (bridge6_swap23 f q5 w_u)
    (fun i j k l h => alt4_eq_zero_of_eq _ h) (fun i => IsUnit (cov6Gen f q5 i))
    ?_ ua ub uc ud ue
  intro p q r s t hpq hqr hrs hst up uq ur us ut
  have hcases : (p = 0 ∧ q = 1 ∧ r = 2 ∧ s = 3 ∧ t = 4) ∨
      (p = 0 ∧ q = 1 ∧ r = 2 ∧ s = 3 ∧ t = 5) ∨
      (p = 0 ∧ q = 1 ∧ r = 2 ∧ s = 4 ∧ t = 5) ∨
      (p = 0 ∧ q = 1 ∧ r = 3 ∧ s = 4 ∧ t = 5) ∨
      (p = 0 ∧ q = 2 ∧ r = 3 ∧ s = 4 ∧ t = 5) ∨
      (p = 1 ∧ q = 2 ∧ r = 3 ∧ s = 4 ∧ t = 5) := by
    rcases p with ⟨p, hp'⟩; rcases q with ⟨q, hq'⟩; rcases r with ⟨r, hr'⟩
    rcases s with ⟨s, hs'⟩; rcases t with ⟨t, ht'⟩
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 by rfl, show (4 : Fin 6).1 = 4 by rfl,
      show (5 : Fin 6).1 = 5 by rfl]
    change p < q at hpq; change q < r at hqr; change r < s at hrs; change s < t at hst
    omega
  rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    rw [bridge6, bridge6, bridge6, bridge6, bridge6,
      alt4_of_lt _ (by decide) (by decide) (by decide),
      alt4_of_lt _ (by decide) (by decide) (by decide),
      alt4_of_lt _ (by decide) (by decide) (by decide),
      alt4_of_lt _ (by decide) (by decide) (by decide),
      alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [bridge6Ord, cov6Gen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 by rfl, show (4 : Fin 6).1 = 4 by rfl,
      show (5 : Fin 6).1 = 5 by rfl] at up uq ur us ut ⊢
    try simp only [up, uq, ur, us, ut, and_self, ↓reduceDIte]
  -- 6 ordered 5-tuples: (0,1,2,3,4), (0,1,2,3,5), (0,1,2,4,5), (0,1,3,4,5), (0,2,3,4,5), (1,2,3,4,5)!
  · -- (0,1,2,3,4):
    have h0 := isUnit_mul_inv up; have h1 := isUnit_mul_inv uq
    have h2 := isUnit_mul_inv ur; have h3 := isUnit_mul_inv us; have h4 := isUnit_mul_inv ut
    apply clear_unit (up.mul (uq.mul (ur.mul (us.mul ut))))
    calc f 0 * (f 1 * (f 2 * (f 3 * f 4))) *
          (uq.unit⁻¹.1 * ur.unit⁻¹.1 * us.unit⁻¹.1 -
            (-f 5 * up.unit⁻¹.1 * ur.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1) +
            up.unit⁻¹.1 * uq.unit⁻¹.1 * ut.unit⁻¹.1 - 0 + 0)
        = (f 1 * uq.unit⁻¹.1) * (f 2 * ur.unit⁻¹.1) * (f 3 * us.unit⁻¹.1) * f 0 * f 4 +
          (f 0 * up.unit⁻¹.1) * (f 2 * ur.unit⁻¹.1) * (f 3 * us.unit⁻¹.1) * (f 4 * ut.unit⁻¹.1) * f 1 * f 5 +
          (f 0 * up.unit⁻¹.1) * (f 1 * uq.unit⁻¹.1) * (f 4 * ut.unit⁻¹.1) * f 2 * f 3 := by ring
      _ = f 2 * f 3 + f 0 * f 4 + f 1 * f 5 := by rw [h0, h1, h2, h3, h4]; ring
      _ = 0 := hrel
  · -- (0,1,2,3,5): all 5 terms are 0!
    ring
  · -- (0,1,2,4,5):
    have h0 := isUnit_mul_inv up; have h1 := isUnit_mul_inv uq
    have h2 := isUnit_mul_inv ur; have h4 := isUnit_mul_inv us; have h5 := isUnit_mul_inv ut
    apply clear_unit (up.mul (uq.mul (ur.mul (us.mul ut))))
    calc f 0 * (f 1 * (f 2 * (f 4 * q5))) *
          (-(uq.unit⁻¹.1 * ur.unit⁻¹.1 * ut.unit⁻¹.1) -
            f 5 * up.unit⁻¹.1 * ur.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1 +
            -(f 3 * up.unit⁻¹.1 * uq.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1) - 0 + 0)
        = -((f 1 * uq.unit⁻¹.1) * (f 2 * ur.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * f 0 * f 4 +
            (f 0 * up.unit⁻¹.1) * (f 2 * ur.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * f 1 * f 5 +
            (f 0 * up.unit⁻¹.1) * (f 1 * uq.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * f 2 * f 3) := by
          ring
      _ = -(f 2 * f 3 + f 0 * f 4 + f 1 * f 5) := by rw [h0, h1, h2, h4, h5]; ring
      _ = 0 := by rw [hrel, neg_zero]
  · -- (0,1,3,4,5):
    have h0 := isUnit_mul_inv up; have h1 := isUnit_mul_inv uq
    have h3 := isUnit_mul_inv ur; have h4 := isUnit_mul_inv us; have h5 := isUnit_mul_inv ut
    apply clear_unit (up.mul (uq.mul (ur.mul (us.mul ut))))
    calc f 0 * (f 1 * (f 3 * (f 4 * q5))) *
          (-(w_u * uq.unit⁻¹.1 * ur.unit⁻¹.1 * ut.unit⁻¹.1) -
            w_u * f 5 * up.unit⁻¹.1 * ur.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1 +
            -(f 3 * up.unit⁻¹.1 * uq.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1) - 0 +
            up.unit⁻¹.1 * uq.unit⁻¹.1 * us.unit⁻¹.1)
        = -((f 1 * uq.unit⁻¹.1) * (f 3 * ur.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * w_u * f 0 * f 4) -
          (f 0 * up.unit⁻¹.1) * (f 3 * ur.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * w_u * f 1 * f 5 -
          (f 0 * up.unit⁻¹.1) * (f 1 * uq.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * f 3 ^ 2 +
          (f 0 * up.unit⁻¹.1) * (f 1 * uq.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * f 3 * q5 := by ring
      _ = -w_u * (f 2 * f 3 + f 0 * f 4 + f 1 * f 5) + f 3 * (q5 - (f 3 - f 2 * w_u)) := by
          rw [h0, h1, h3, h4, h5]; ring
      _ = 0 := by rw [hrel, hq5]; ring
  · -- (0,2,3,4,5):
    have h0 := isUnit_mul_inv up; have h2 := isUnit_mul_inv uq
    have h3 := isUnit_mul_inv ur; have h4 := isUnit_mul_inv us; have h5 := isUnit_mul_inv ut
    apply clear_unit (up.mul (uq.mul (ur.mul (us.mul ut))))
    calc f 0 * (f 2 * (f 3 * (f 4 * q5))) *
          (0 - w_u * f 5 * up.unit⁻¹.1 * ur.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1 +
            f 5 * up.unit⁻¹.1 * uq.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1 - 0 +
            (-f 5 * up.unit⁻¹.1 * uq.unit⁻¹.1 * ur.unit⁻¹.1 * us.unit⁻¹.1))
        = -((f 0 * up.unit⁻¹.1) * (f 3 * ur.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * w_u * f 2 * f 5) +
          (f 0 * up.unit⁻¹.1) * (f 2 * uq.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * f 3 * f 5 -
          (f 0 * up.unit⁻¹.1) * (f 2 * uq.unit⁻¹.1) * (f 3 * ur.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * q5 * f 5 := by
          ring
      _ = -f 5 * (q5 - (f 3 - f 2 * w_u)) := by rw [h0, h2, h3, h4, h5]; ring
      _ = 0 := by rw [hq5]; ring
  · -- (1,2,3,4,5):
    have h1 := isUnit_mul_inv up; have h2 := isUnit_mul_inv uq
    have h3 := isUnit_mul_inv ur; have h5 := isUnit_mul_inv ut
    apply clear_unit (up.mul (uq.mul (ur.mul ut)))
    calc f 1 * (f 2 * (f 3 * q5)) *
          (0 - -(w_u * up.unit⁻¹.1 * ur.unit⁻¹.1 * ut.unit⁻¹.1) +
            -(up.unit⁻¹.1 * uq.unit⁻¹.1 * ut.unit⁻¹.1) - 0 +
            up.unit⁻¹.1 * uq.unit⁻¹.1 * ur.unit⁻¹.1)
        = (f 1 * up.unit⁻¹.1) * (f 3 * ur.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * w_u * f 2 -
          (f 1 * up.unit⁻¹.1) * (f 2 * uq.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * f 3 +
          (f 1 * up.unit⁻¹.1) * (f 2 * uq.unit⁻¹.1) * (f 3 * ur.unit⁻¹.1) * q5 := by ring
      _ = q5 - (f 3 - f 2 * w_u) := by rw [h1, h2, h3, h5]; ring
      _ = 0 := by rw [hq5]; ring

/-! ### Part 5: Functoriality & Homogeneous Scaling of `cGysinA`, `lambda3`, `mu2`, `bridge6` -/

section MapAndScale

variable {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)

omit [CharZero K] in
private lemma wedgeTS_map (f4 : A) (u4 : IsUnit f4) (da : ℤ) (x xt : A) (xz : Fin 5 → A)
    (db : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A) (s : Fin 5) :
    φ (wedgeTS (K := K) f4 u4 da x xt xz db y yt yz f4t f4z s) =
      wedgeTS (K := K) (φ f4) (u4.map φ.toRingHom) da (φ x) (φ xt) (φ ∘ xz)
        db (φ y) (φ yt) (φ ∘ yz) (φ f4t) (φ ∘ f4z) s := by
  simp only [wedgeTS, covT, covS, map_sub, map_mul, map_smul, isUnit_algMap_inv φ, Function.comp_apply]

omit [CharZero K] in
lemma cGysinA_map (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (i j k : Fin 5) (hi : IsUnit (f i.castSucc)) (hj : IsUnit (f j.castSucc))
    (hk : IsUnit (f k.castSucc)) (s : Fin 5) :
    φ (cGysinA (K := K) f ft fz i j k s) =
      cGysinA (K := K) (φ ∘ f) (φ ∘ ft) (fun m r => φ (fz m r)) i j k s := by
  have hraw013 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A) (u0 u1 u3),
      φ (rawCA013 (K := K) f' ft' fz' u0 u1 u3 s) =
        rawCA013 (K := K) (φ ∘ f') (φ ∘ ft') (fun m r => φ (fz' m r))
          (u0.map φ.toRingHom) (u1.map φ.toRingHom) (u3.map φ.toRingHom) s := fun _ _ _ _ _ _ => by
    simp only [rawCA013, map_mul, isUnit_algMap_inv φ, wedgeTS_map, Function.comp_apply]; rfl
  have hraw023 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A) (u0 u2 u3),
      φ (rawCA023 (K := K) f' ft' fz' u0 u2 u3 s) =
        rawCA023 (K := K) (φ ∘ f') (φ ∘ ft') (fun m r => φ (fz' m r))
          (u0.map φ.toRingHom) (u2.map φ.toRingHom) (u3.map φ.toRingHom) s := fun _ _ _ _ _ _ => by
    simp only [rawCA023, map_mul, map_neg, isUnit_algMap_inv φ, wedgeTS_map, Function.comp_apply]; rfl
  have hraw123 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A) (u1 u2 u3),
      φ (rawCA123 (K := K) f' ft' fz' u1 u2 u3 s) =
        rawCA123 (K := K) (φ ∘ f') (φ ∘ ft') (fun m r => φ (fz' m r))
          (u1.map φ.toRingHom) (u2.map φ.toRingHom) (u3.map φ.toRingHom) s := fun _ _ _ _ _ _ => by
    simp only [rawCA123, map_mul, isUnit_algMap_inv φ, wedgeTS_map, Function.comp_apply]; rfl
  have hraw034 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A) (u0 u3 u4),
      φ (rawCA034 (K := K) f' ft' fz' u0 u3 u4 s) =
        rawCA034 (K := K) (φ ∘ f') (φ ∘ ft') (fun m r => φ (fz' m r))
          (u0.map φ.toRingHom) (u3.map φ.toRingHom) (u4.map φ.toRingHom) s := fun _ _ _ _ _ _ => by
    simp only [rawCA034, map_sub, map_add, map_smul, map_mul, isUnit_algMap_inv φ, wedgeTS_map,
      Function.comp_apply]; rfl
  have hord : ∀ (a b c : Fin 5), IsUnit (f a.castSucc) → IsUnit (f b.castSucc) →
      IsUnit (f c.castSucc) →
      φ (cGysinAOrd (K := K) f ft fz a b c s) =
        cGysinAOrd (K := K) (φ ∘ f) (φ ∘ ft) (fun m r => φ (fz m r)) a b c s := by
    intro a b c ua ub uc
    unfold cGysinAOrd
    split
    · next ha hb hc =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      simp only [Function.comp_apply, u0, u1, u3, u0', u1', u3', and_self, ↓reduceDIte]
      exact hraw013 f ft fz u0 u1 u3
    · next ha hb hc =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      simp only [Function.comp_apply, u0, u2, u3, u0', u2', u3', and_self, ↓reduceDIte]
      exact hraw023 f ft fz u0 u2 u3
    · next ha hb hc =>
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      simp only [Function.comp_apply, u1, u2, u3, u1', u2', u3', and_self, ↓reduceDIte]
      exact hraw123 f ft fz u1 u2 u3
    · next ha hb hc =>
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u1, u2, u4, u1', u2', u4', and_self, ↓reduceDIte]
      unfold rawCA124 rawCA013
      simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_neg, map_mul, isUnit_algMap_inv φ, wedgeTS_map, Function.comp_apply]; rfl
    · next ha hb hc =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u1, u4, u0', u1', u4', and_self, ↓reduceDIte]
      unfold rawCA014 rawCA123
      simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_neg, map_mul, isUnit_algMap_inv φ, wedgeTS_map, Function.comp_apply]; rfl
    · next ha hb hc =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u2, u4, u0', u2', u4', and_self, ↓reduceDIte]
      unfold rawCA024 rawCA023
      simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_neg, map_mul, isUnit_algMap_inv φ, wedgeTS_map, Function.comp_apply]; rfl
    · next ha hb hc =>
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u1, u3, u4, u1', u3', u4', and_self, ↓reduceDIte,
        rawCA134, map_smul, map_mul, isUnit_algMap_inv φ, wedgeTS_map]; rfl
    · next ha hb hc =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u3, u4, u0', u3', u4', and_self, ↓reduceDIte]
      exact hraw034 f ft fz u0 u3 u4
    · next ha hb hc =>
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u2, u3, u4, u2', u3', u4', and_self, ↓reduceDIte]
      unfold rawCA234 rawCA034
      simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_neg, map_sub, map_add, map_smul, map_mul, isUnit_algMap_inv φ, wedgeTS_map,
        Function.comp_apply]; rfl
    · exact map_zero φ
  unfold cGysinA
  split_ifs
  · exact hord i j k hi hj hk
  · rw [map_neg, hord i k j hi hk hj]
  · rw [map_neg, hord j i k hj hi hk]
  · exact hord j k i hj hk hi
  · exact hord k i j hk hi hj
  · rw [map_neg, hord k j i hk hj hi]
  · exact map_zero φ

omit [CharZero K] in
lemma lambda3_map (f ft : Fin 6 → A)
    {i j k l : Fin 5} (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc))
    (uk : IsUnit (f k.castSucc)) (ul : IsUnit (f l.castSucc)) :
    φ (lambda3 (K := K) f ft i j k l) = lambda3 (K := K) (φ ∘ f) (φ ∘ ft) i j k l := by
  have hord : ∀ a b c d : Fin 5, IsUnit (f a.castSucc) → IsUnit (f b.castSucc) →
      IsUnit (f c.castSucc) → IsUnit (f d.castSucc) →
      φ (lambda3Ord (K := K) f ft a b c d) = lambda3Ord (K := K) (φ ∘ f) (φ ∘ ft) a b c d := by
    intro a b c d ua ub uc ud
    unfold lambda3Ord
    split
    · next ha hb _ hd =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = d.castSucc from Fin.ext hd.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u1, u4, u0', u1', u4', and_self, ↓reduceDIte,
        map_sub, map_mul, map_smul, map_pow, isUnit_algMap_inv φ]
    · next ha hb hc _ =>
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      simp only [Function.comp_apply, u1, u2, u3, u1', u2', u3', and_self, ↓reduceDIte,
        map_sub, map_mul, map_smul, map_pow, isUnit_algMap_inv φ]
    · next ha hb hc hd =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = d.castSucc from Fin.ext hd.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u2, u3, u4, u0', u2', u3', u4', and_self, ↓reduceDIte,
        map_sub, map_mul, map_neg, map_smul, map_pow, isUnit_algMap_inv φ]
    · exact map_zero φ
  unfold lambda3
  change φ.toRingHom.toAddMonoidHom (alt4 _ i j k l) = _
  rw [alt4_map]
  unfold alt4
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  split_ifs
  · congr 1
    have hu : ∀ m : Fin 4, IsUnit (f ((![i, j, k, l] ∘ σ) m).castSucc) := fun m => by
      change IsUnit (f (![i, j, k, l] (σ m)).castSucc)
      generalize σ m = x; fin_cases x <;> assumption
    exact hord _ _ _ _ (hu 0) (hu 1) (hu 2) (hu 3)
  · rfl

omit [CharZero K] in
lemma mu2_map (f ft : Fin 6 → A)
    {i j k : Fin 5} (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc))
    (uk : IsUnit (f k.castSucc)) :
    φ (mu2 (K := K) f ft i j k) = mu2 (K := K) (φ ∘ f) (φ ∘ ft) i j k := by
  have hord : ∀ a b c : Fin 5, IsUnit (f a.castSucc) → IsUnit (f b.castSucc) →
      IsUnit (f c.castSucc) →
      φ (mu2Ord (K := K) f ft a b c) = mu2Ord (K := K) (φ ∘ f) (φ ∘ ft) a b c := by
    intro a b c ua ub uc
    unfold mu2Ord
    split
    · next ha _ hc =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u4, u0', u4', and_self, ↓reduceDIte,
        map_smul, map_mul, map_pow, isUnit_algMap_inv φ]
    · next ha hb _ =>
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      simp only [Function.comp_apply, u2, u3, u2', u3', and_self, ↓reduceDIte,
        map_smul, map_mul, map_pow, isUnit_algMap_inv φ]
    · exact map_zero φ
  unfold mu2
  split_ifs
  · exact hord i j k ui uj uk
  · rw [map_neg, hord i k j ui uk uj]
  · rw [map_neg, hord j i k uj ui uk]
  · exact hord j k i uj uk ui
  · exact hord k i j uk ui uj
  · rw [map_neg, hord k j i uk uj ui]
  · exact map_zero φ

omit [CharZero K] in
lemma bridge6_map (f : Fin 6 → A) (q5 w_u : A)
    {i j k l : Fin 6}
    (ui : IsUnit (cov6Gen f q5 i)) (uj : IsUnit (cov6Gen f q5 j))
    (uk : IsUnit (cov6Gen f q5 k)) (ul : IsUnit (cov6Gen f q5 l)) :
    φ (bridge6 f q5 w_u i j k l) = bridge6 (φ ∘ f) (φ q5) (φ w_u) i j k l := by
  have hord : ∀ a b c d : Fin 6,
      IsUnit (cov6Gen f q5 a) → IsUnit (cov6Gen f q5 b) →
      IsUnit (cov6Gen f q5 c) → IsUnit (cov6Gen f q5 d) →
      φ (bridge6Ord f q5 w_u a b c d) = bridge6Ord (φ ∘ f) (φ q5) (φ w_u) a b c d := by
    intro a b c d ua ub uc ud
    unfold bridge6Ord
    split
    · next ha hb _ hd =>
      have u0 : IsUnit (f 0) := by have h : a = 0 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u1 : IsUnit (f 1) := by have h : b = 1 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u4 : IsUnit (f 4) := by have h : d = 4 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u1, u4, u0', u1', u4', and_self, ↓reduceDIte,
        map_mul, isUnit_algMap_inv φ]
    · next ha hb hc _ =>
      have u1 : IsUnit (f 1) := by have h : a = 1 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u2 : IsUnit (f 2) := by have h : b = 2 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u3 : IsUnit (f 3) := by have h : c = 3 := Fin.ext hc; subst h; simpa [cov6Gen] using uc
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      simp only [Function.comp_apply, u1, u2, u3, u1', u2', u3', and_self, ↓reduceDIte,
        map_mul, isUnit_algMap_inv φ]
    · next ha hb hc hd =>
      have u0 : IsUnit (f 0) := by have h : a = 0 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u2 : IsUnit (f 2) := by have h : b = 2 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u3 : IsUnit (f 3) := by have h : c = 3 := Fin.ext hc; subst h; simpa [cov6Gen] using uc
      have u4 : IsUnit (f 4) := by have h : d = 4 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u2, u3, u4, u0', u2', u3', u4', and_self, ↓reduceDIte,
        map_mul, map_neg, isUnit_algMap_inv φ]
    · next ha hb _ hd =>
      have u1 : IsUnit (f 1) := by have h : a = 1 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u2 : IsUnit (f 2) := by have h : b = 2 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u5 : IsUnit q5 := by have h : d = 5 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u5' : IsUnit (φ q5) := u5.map φ.toRingHom
      simp only [Function.comp_apply, u1, u2, u5, u1', u2', u5', and_self, ↓reduceDIte,
        map_mul, map_neg, isUnit_algMap_inv φ]
    · next ha hb _ hd =>
      have u1 : IsUnit (f 1) := by have h : a = 1 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u3 : IsUnit (f 3) := by have h : b = 3 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u5 : IsUnit q5 := by have h : d = 5 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u5' : IsUnit (φ q5) := u5.map φ.toRingHom
      simp only [Function.comp_apply, u1, u3, u5, u1', u3', u5', and_self, ↓reduceDIte,
        map_mul, map_neg, isUnit_algMap_inv φ]
    · next ha hb hc hd =>
      have u0 : IsUnit (f 0) := by have h : a = 0 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u2 : IsUnit (f 2) := by have h : b = 2 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u4 : IsUnit (f 4) := by have h : c = 4 := Fin.ext hc; subst h; simpa [cov6Gen] using uc
      have u5 : IsUnit q5 := by have h : d = 5 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      have u5' : IsUnit (φ q5) := u5.map φ.toRingHom
      simp only [Function.comp_apply, u0, u2, u4, u5, u0', u2', u4', u5', and_self, ↓reduceDIte,
        map_mul, isUnit_algMap_inv φ]
    · next ha hb hc hd =>
      have u0 : IsUnit (f 0) := by have h : a = 0 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u3 : IsUnit (f 3) := by have h : b = 3 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u4 : IsUnit (f 4) := by have h : c = 4 := Fin.ext hc; subst h; simpa [cov6Gen] using uc
      have u5 : IsUnit q5 := by have h : d = 5 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      have u5' : IsUnit (φ q5) := u5.map φ.toRingHom
      simp only [Function.comp_apply, u0, u3, u4, u5, u0', u3', u4', u5', and_self, ↓reduceDIte,
        map_mul, isUnit_algMap_inv φ]
    · next ha hb hc hd =>
      have u0 : IsUnit (f 0) := by have h : a = 0 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u1 : IsUnit (f 1) := by have h : b = 1 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u4 : IsUnit (f 4) := by have h : c = 4 := Fin.ext hc; subst h; simpa [cov6Gen] using uc
      have u5 : IsUnit q5 := by have h : d = 5 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      have u5' : IsUnit (φ q5) := u5.map φ.toRingHom
      simp only [Function.comp_apply, u0, u1, u4, u5, u0', u1', u4', u5', and_self, ↓reduceDIte,
        map_mul, map_neg, isUnit_algMap_inv φ]
    · exact map_zero φ
  unfold bridge6
  change φ.toRingHom.toAddMonoidHom (alt4 _ i j k l) = _
  rw [alt4_map]
  unfold alt4
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  split_ifs
  · congr 1
    have hu : ∀ m : Fin 4, IsUnit (cov6Gen f q5 ((![i, j, k, l] ∘ σ) m)) := fun m => by
      change IsUnit (cov6Gen f q5 (![i, j, k, l] (σ m)))
      generalize σ m = x; fin_cases x <;> assumption
    exact hord _ _ _ _ (hu 0) (hu 1) (hu 2) (hu 3)
  · rfl

omit [CharZero K] in
/-- Homogeneous scaling of `lambda3` (`weight -6`): scaling `f_k ↦ L^{w_k} f_k`, `ft_k ↦ L^{w_k} ft_k`
multiplies `lambda3` by `(L⁻¹)^6`! -/
lemma lambda3_scale (L : Aˣ) (f ft : Fin 6 → A) (i j k l : Fin 5) :
    lambda3 (K := K) (fun m => L.1 ^ gysinWt m * f m) (fun m => L.1 ^ gysinWt m * ft m) i j k l =
      (L⁻¹.1) ^ 6 * lambda3 (K := K) f ft i j k l := by
  have hunit : ∀ (m : Fin 6), IsUnit (L.1 ^ gysinWt m * f m) ↔ IsUnit (f m) := fun m =>
    ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => (L.isUnit.pow (gysinWt m)).mul h⟩
  have hinv : ∀ {a : A} (m : ℕ) (ua : IsUnit a) (u' : IsUnit (L.1 ^ m * a)),
      u'.unit⁻¹.1 = (L⁻¹.1) ^ m * ua.unit⁻¹.1 := fun m ua _ => isUnit_scale_inv ua L m
  have hord : ∀ a b c d : Fin 5,
      lambda3Ord (K := K) (fun m => L.1 ^ gysinWt m * f m) (fun m => L.1 ^ gysinWt m * ft m) a b c d =
        (L⁻¹.1) ^ 6 * lambda3Ord (K := K) f ft a b c d := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
    have hL : L.1 * L⁻¹.1 = 1 := L.mul_inv
    unfold lambda3Ord; dsimp only
    split
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4)
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) := ⟨(hunit 0).mpr h.1, (hunit 1).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h, Algebra.smul_def]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination
          (ft 1 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL -
          (algebraMap K A (3 / 4 : K) * ft 4 * h.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 ^ 2 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 3 + (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 1).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · have h' : IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3) := ⟨(hunit 1).mpr h.1, (hunit 2).mpr h.2.1, (hunit 3).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h, Algebra.smul_def]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2]
        simp only [gysinWt, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination
          (ft 1 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL -
          (algebraMap K A (3 / 4 : K) * ft 3 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 ^ 2 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 3 + (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 2).mp hh.2.1, (hunit 3).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3) ∧ IsUnit (L.1 ^ gysinWt 4 * f 4) :=
          ⟨(hunit 0).mpr h.1, (hunit 2).mpr h.2.1, (hunit 3).mpr h.2.2.1, (hunit 4).mpr h.2.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h, Algebra.smul_def]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2.1, hinv _ h.2.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination
          -(ft 1 * f 5 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 *
            (L⁻¹.1) ^ 6 * ((L.1 * L⁻¹.1) ^ 5 + (L.1 * L⁻¹.1) ^ 4 + (L.1 * L⁻¹.1) ^ 3 +
              (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL -
          (algebraMap K A (3 / 4 : K) * ft 4 * h.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 ^ 2 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 3 + (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL -
          (algebraMap K A (3 / 4 : K) * ft 3 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 ^ 2 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 3 + (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3) ∧ IsUnit (L.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 2).mp hh.2.1, (hunit 3).mp hh.2.2.1, (hunit 4).mp hh.2.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · rw [mul_zero]
  unfold lambda3 alt4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  split_ifs
  · rw [hord, zsmul_eq_mul, zsmul_eq_mul]; ring
  · rw [mul_zero]

omit [CharZero K] in
/-- Homogeneous scaling of `mu2` (`weight -6`). -/
lemma mu2_scale (L : Aˣ) (f ft : Fin 6 → A) (i j k : Fin 5) :
    mu2 (K := K) (fun m => L.1 ^ gysinWt m * f m) (fun m => L.1 ^ gysinWt m * ft m) i j k =
      (L⁻¹.1) ^ 6 * mu2 (K := K) f ft i j k := by
  have hunit : ∀ (m : Fin 6), IsUnit (L.1 ^ gysinWt m * f m) ↔ IsUnit (f m) := fun m =>
    ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => (L.isUnit.pow (gysinWt m)).mul h⟩
  have hinv : ∀ {a : A} (m : ℕ) (ua : IsUnit a) (u' : IsUnit (L.1 ^ m * a)),
      u'.unit⁻¹.1 = (L⁻¹.1) ^ m * ua.unit⁻¹.1 := fun m ua _ => isUnit_scale_inv ua L m
  have hord : ∀ a b c : Fin 5,
      mu2Ord (K := K) (fun m => L.1 ^ gysinWt m * f m) (fun m => L.1 ^ gysinWt m * ft m) a b c =
        (L⁻¹.1) ^ 6 * mu2Ord (K := K) f ft a b c := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    have hL : L.1 * L⁻¹.1 = 1 := L.mul_inv
    unfold mu2Ord; dsimp only
    split
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 4)
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 4 * f 4) :=
          ⟨(hunit 0).mpr h.1, (hunit 4).mpr h.2⟩
        simp only [dite_eq_left h', dite_eq_left h, Algebra.smul_def]
        rw [hinv _ h.1, hinv _ h.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val]
        linear_combination
          (algebraMap K A (-(3 / 4 : K)) * ft 4 * h.1.unit⁻¹.1 * h.2.unit⁻¹.1 ^ 2 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 3 + (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 4).mp hh.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 2) ∧ IsUnit (f 3)
      · have h' : IsUnit (L.1 ^ gysinWt 2 * f 2) ∧ IsUnit (L.1 ^ gysinWt 3 * f 3) :=
          ⟨(hunit 2).mpr h.1, (hunit 3).mpr h.2⟩
        simp only [dite_eq_left h', dite_eq_left h, Algebra.smul_def]
        rw [hinv _ h.1, hinv _ h.2]
        simp only [gysinWt, Matrix.cons_val]
        linear_combination
          (algebraMap K A (3 / 4 : K) * ft 3 * h.1.unit⁻¹.1 * h.2.unit⁻¹.1 ^ 2 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 3 + (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 2 * f 2) ∧ IsUnit (L.1 ^ gysinWt 3 * f 3)) := fun hh =>
          h ⟨(hunit 2).mp hh.1, (hunit 3).mp hh.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · rw [mul_zero]
  unfold mu2
  split_ifs <;> simp [hord]

/-- Homogeneous scaling of `bridge6` (`weight -9`): scaling `f_m ↦ L^{w_m} f_m`,
`q5 ↦ L^4 q5`, `w_u ↦ L^2 w_u` multiplies `bridge6` by `(L⁻¹)^9`! -/
lemma bridge6_scale (L : Aˣ) (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) :
    bridge6 (fun m => L.1 ^ gysinWt m * f m) (L.1 ^ 4 * q5) (L.1 ^ 2 * w_u) i j k l =
      (L⁻¹.1) ^ 9 * bridge6 f q5 w_u i j k l := by
  have hunit : ∀ (m : Fin 6), IsUnit (L.1 ^ gysinWt m * f m) ↔ IsUnit (f m) := fun m =>
    ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => (L.isUnit.pow (gysinWt m)).mul h⟩
  have hunitq : IsUnit (L.1 ^ 4 * q5) ↔ IsUnit q5 :=
    ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => (L.isUnit.pow 4).mul h⟩
  have hinv : ∀ {a : A} (m : ℕ) (ua : IsUnit a) (u' : IsUnit (L.1 ^ m * a)),
      u'.unit⁻¹.1 = (L⁻¹.1) ^ m * ua.unit⁻¹.1 := fun m ua _ => isUnit_scale_inv ua L m
  have hL : L.1 * L⁻¹.1 = 1 := L.mul_inv
  have hpow3 : L.1 ^ 3 * (L⁻¹.1) ^ 3 = 1 := by rw [← mul_pow, hL, one_pow]
  have hpow2 : L.1 ^ 2 * (L⁻¹.1) ^ 2 = 1 := by rw [← mul_pow, hL, one_pow]
  have hpow4 : L.1 ^ 4 * (L⁻¹.1) ^ 4 = 1 := by rw [← mul_pow, hL, one_pow]
  have hord : ∀ a b c d : Fin 6,
      bridge6Ord (fun m => L.1 ^ gysinWt m * f m) (L.1 ^ 4 * q5) (L.1 ^ 2 * w_u) a b c d =
        (L⁻¹.1) ^ 9 * bridge6Ord f q5 w_u a b c d := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
    unfold bridge6Ord; dsimp only
    split
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4)
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) := ⟨(hunit 0).mpr h.1, (hunit 1).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 1).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · have h' : IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3) := ⟨(hunit 1).mpr h.1, (hunit 2).mpr h.2.1, (hunit 3).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2]
        simp only [gysinWt, Matrix.cons_val_one, Matrix.cons_val]; ring
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 2).mp hh.2.1, (hunit 3).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3) ∧ IsUnit (L.1 ^ gysinWt 4 * f 4) :=
          ⟨(hunit 0).mpr h.1, (hunit 2).mpr h.2.1, (hunit 3).mpr h.2.2.1, (hunit 4).mpr h.2.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2.1, hinv _ h.2.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val]
        linear_combination
          -(f 5 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 *
            (L⁻¹.1) ^ 9) * hpow3
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3) ∧ IsUnit (L.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 2).mp hh.2.1, (hunit 3).mp hh.2.2.1, (hunit 4).mp hh.2.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit q5
      · have h' : IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ 4 * q5) := ⟨(hunit 1).mpr h.1, (hunit 2).mpr h.2.1, hunitq.mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2]
        simp only [gysinWt, Matrix.cons_val_one, Matrix.cons_val]; ring
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ 4 * q5)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 2).mp hh.2.1, hunitq.mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit q5
      · have h' : IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (L.1 ^ 4 * q5) := ⟨(hunit 1).mpr h.1, (hunit 3).mpr h.2.1, hunitq.mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2]
        simp only [gysinWt, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -(w_u * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 * (L⁻¹.1) ^ 9) * hpow2
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (L.1 ^ 4 * q5)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 3).mp hh.2.1, hunitq.mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4) ∧ IsUnit q5
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) ∧ IsUnit (L.1 ^ 4 * q5) :=
          ⟨(hunit 0).mpr h.1, (hunit 2).mpr h.2.1, (hunit 4).mpr h.2.2.1, hunitq.mpr h.2.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2.1, hinv _ h.2.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val]
        linear_combination
          (f 5 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 * (L⁻¹.1) ^ 9) *
            hpow3
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) ∧ IsUnit (L.1 ^ 4 * q5)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 2).mp hh.2.1, (hunit 4).mp hh.2.2.1, hunitq.mp hh.2.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4) ∧ IsUnit q5
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) ∧ IsUnit (L.1 ^ 4 * q5) :=
          ⟨(hunit 0).mpr h.1, (hunit 3).mpr h.2.1, (hunit 4).mpr h.2.2.1, hunitq.mpr h.2.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2.1, hinv _ h.2.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val]
        have hpow5 : L.1 ^ 5 * (L⁻¹.1) ^ 5 = 1 := by rw [← mul_pow, hL, one_pow]
        linear_combination
          (w_u * f 5 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 *
            (L⁻¹.1) ^ 9) * hpow5
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) ∧ IsUnit (L.1 ^ 4 * q5)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 3).mp hh.2.1, (hunit 4).mp hh.2.2.1, hunitq.mp hh.2.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) ∧ IsUnit q5
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) ∧ IsUnit (L.1 ^ 4 * q5) :=
          ⟨(hunit 0).mpr h.1, (hunit 1).mpr h.2.1, (hunit 4).mpr h.2.2.1, hunitq.mpr h.2.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2.1, hinv _ h.2.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination
          -(f 3 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 *
            (L⁻¹.1) ^ 9) * hpow4
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) ∧ IsUnit (L.1 ^ 4 * q5)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 1).mp hh.2.1, (hunit 4).mp hh.2.2.1, hunitq.mp hh.2.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · rw [mul_zero]
  unfold bridge6 alt4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  split_ifs
  · rw [hord, zsmul_eq_mul, zsmul_eq_mul]; ring
  · rw [mul_zero]

end MapAndScale

end AmbientCocycleAndBridge

end FptGysinBindAlg
