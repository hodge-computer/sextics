import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Bicomplex
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex
import Proposal.FptNormContactMap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Tactic

/-!
# FptCechOmegaLift: Carlson–Griffiths Čech–de Rham 3-Cocycle on Weighted Calabi–Yau Threefolds

This module is organized in two parts:
1. **General Construction (Parts 1–3):** Over any commutative ring `K` with `6` invertible, any smooth
   degree-6 homogeneous `H ∈ K[x₀, x₁, x₂, x₃]`, and any degree-4 homogeneous `P₄ ∈ K[x₀..x₃]`:
   - 5-variable weighted exterior algebra (`wt = (1, 1, 1, 1, 2)`): Levi-Civita tensor `eps5`,
     6-index Plücker identity `eps5_plucker`, horizontal 3-forms `PhiForm` and 2-forms `ThetaForm`,
     scaling invariance (L1), Calabi–Yau gluing (L2), Čech 1-cocycle identity (L3), exact exterior
     derivative `d(f • Θ_{ij}) = f_j • Φ_i - f_i • Φ_j` (L4), and 3-generator vanishing `Ω⁴ = 0` (L5).
   - Smooth weighted-projective Calabi–Yau threefold `T_H = Proj(K[x₀..x₃, u]/(u³ + H))` with its
     16-open principal affine cover `cov16` (`U_{i, k} = D_+(G_i · x_k)`, `i ∈ Fin 5`, `k ∈ Fin 4`,
     `i ≠ k`), closed total Čech–de Rham 3-cocycle `omegaR_cochain = (ω_{ij}, τ_i)` (`totD 3 = 0`),
     and canonical cohomology class `omegaR_class ∈ H^3_{dR}(T_H / K)`.
   - Exact cochain-level `G₆ = C₃ × C₂` eigenvalues (`ω_T^* [ω_R] = ζ² [ω_R]` and
     `σ_T^* [ω_R] = -[ω_R]` when `σ(H) = H`, `σ(P₄) = -P₄`), plus exact restriction to
     `π⁻¹(U_H) = D_+(H)` where `ω = 0` and `τ_4 = -(1/9) (u² P₄ / H²) Ω_{ℙ³}`.
2. **Specialization to Universal `T_K` (Part 4):**
   - Smoothness of `genericH` via specialization to Fermat `H`.
   - Concrete `P₄ = x₀³ x₂` (`σ`-odd), yielding `omegaR_TK ∈ H^3_{dR}(T_K / K)^-[ζ₃²]`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCechOmegaLift

/-! ## Part 1: Pure 5-Variable Weighted Exterior Algebra & Identities (L1)–(L5) -/

section WeightedExt5

/-- Weights `(1, 1, 1, 1, 2)` on `(x₀, x₁, x₂, x₃, u)` summing to `6`. -/
def wt5 : Fin 5 → ℕ := ![1, 1, 1, 1, 2]

lemma sum_wt5 : ∑ s : Fin 5, wt5 s = 6 := by decide

lemma wt5_pos (s : Fin 5) : 0 < wt5 s := by fin_cases s <;> decide

lemma wt5_le_two (s : Fin 5) : wt5 s ≤ 2 := by fin_cases s <;> decide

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

/-- Adjacent-transposition cycle moving `a` up to `a + k` on `Fin 5`. -/
private def adjCycle (a : ℕ) : ∀ (k : ℕ), a + k < 5 → Equiv.Perm (Fin 5)
  | 0, _ => 1
  | k + 1, hk => adjCycle a k (by omega) * Equiv.swap ⟨a + k, by omega⟩ ⟨a + k + 1, hk⟩

private lemma sign_adjCycle (a : ℕ) : ∀ (k : ℕ) (hk : a + k < 5),
    (Equiv.Perm.sign (adjCycle a k hk) : ℤ) = (-1 : ℤ) ^ k
  | 0, _ => by simp [adjCycle]
  | k + 1, hk => by
    have hne : (⟨a + k, by omega⟩ : Fin 5) ≠ ⟨a + k + 1, hk⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [adjCycle, map_mul, Units.val_mul, sign_adjCycle a k (by omega),
      Equiv.Perm.sign_swap hne]
    simp [pow_succ]

private lemma adjCycle_apply (a : ℕ) : ∀ (k : ℕ) (hk : a + k < 5) (j : Fin 5),
    (adjCycle a k hk j).1 =
      if j.1 < a then j.1
      else if j.1 < a + k then j.1 + 1
      else if j.1 = a + k then a
      else j.1
  | 0, _, j => by
    simp only [adjCycle, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs <;> omega
  | k + 1, hk, j => by
    rw [adjCycle, Equiv.Perm.mul_apply, adjCycle_apply a k (by omega)]
    have hj : (Equiv.swap (⟨a + k, by omega⟩ : Fin 5) ⟨a + k + 1, hk⟩ j).1 =
        if j.1 = a + k then a + k + 1 else if j.1 = a + k + 1 then a + k else j.1 := by
      by_cases h1 : j = ⟨a + k, by omega⟩
      · subst h1; simp
      · by_cases h2 : j = ⟨a + k + 1, hk⟩
        · subst h2
          simp
        · have hv1 : j.1 ≠ a + k := fun h => h1 (Fin.ext h)
          have hv2 : j.1 ≠ a + k + 1 := fun h => h2 (Fin.ext h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp [hv1, hv2]
    rw [hj]
    split_ifs <;> omega

/-- Universal 6-index Plücker identity on `Fin 5`: for any `x : Fin 6 → Fin 5` and any
`v : Fin 5 → A` into a commutative ring `A`, `∑ k : Fin 6, (-1)^k • v (x k) * eps5 (x ∘ k.succAbove) = 0`. -/
theorem eps5_plucker {A : Type*} [CommRing A] (x : Fin 6 → Fin 5) (v : Fin 5 → A) :
    ∑ k : Fin 6, ((-1 : ℤ) ^ k.1) • (v (x k) * (eps5 (x ∘ k.succAbove) : A)) = 0 := by
  have hnotinj : ¬ Function.Injective x := fun hinj => by
    have := Fintype.card_le_of_injective x hinj
    simp at this
  obtain ⟨a₀, b₀, hxeq₀, hne₀⟩ : ∃ a b : Fin 6, x a = x b ∧ a ≠ b := by
    by_contra hall; push Not at hall
    exact hnotinj fun a b hab => hall a b hab
  obtain ⟨a, b, hab, hxeq⟩ : ∃ a b : Fin 6, a < b ∧ x a = x b := by
    rcases lt_or_gt_of_ne hne₀ with hlt | hgt
    · exact ⟨a₀, b₀, hlt, hxeq₀⟩
    · exact ⟨b₀, a₀, hgt, hxeq₀.symm⟩
  -- Every `k ∉ {a, b}` has both `a` and `b` in the range of `k.succAbove`, so `eps5 = 0`:
  have hzero : ∀ k : Fin 6, k ≠ a → k ≠ b → eps5 (x ∘ k.succAbove) = 0 := by
    intro k hka hkb
    obtain ⟨ia, hia⟩ := Fin.exists_succAbove_eq hka.symm
    obtain ⟨ib, hib⟩ := Fin.exists_succAbove_eq hkb.symm
    have hiab : ia ≠ ib := fun h => hab.ne (by rw [← hia, ← hib, h])
    exact eps5_eq_zero_of_eq hiab (by simp only [Function.comp_apply, hia, hib, hxeq])
  have hsum : ∑ k : Fin 6, ((-1 : ℤ) ^ k.1) • (v (x k) * (eps5 (x ∘ k.succAbove) : A)) =
      ((-1 : ℤ) ^ a.1) • (v (x a) * (eps5 (x ∘ a.succAbove) : A)) +
      ((-1 : ℤ) ^ b.1) • (v (x b) * (eps5 (x ∘ b.succAbove) : A)) := by
    rw [Finset.sum_eq_add a b hab.ne]
    · intro k _ ⟨hka, hkb⟩; rw [hzero k hka hkb]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  -- Relate `x ∘ a.succAbove` to `(x ∘ b.succAbove) ∘ adjCycle a.1 (b.1 - a.1 - 1) _`:
  have hlt5 : a.1 + (b.1 - a.1 - 1) < 5 := by have := b.2; omega
  let σ : Equiv.Perm (Fin 5) := adjCycle a.1 (b.1 - a.1 - 1) hlt5
  have hcomp : x ∘ a.succAbove = (x ∘ b.succAbove) ∘ σ := by
    funext j
    simp only [Function.comp_apply]
    have hσv := adjCycle_apply a.1 (b.1 - a.1 - 1) hlt5 j
    have ha_val : (a.succAbove j).1 = if j.1 < a.1 then j.1 else j.1 + 1 := by
      by_cases h : j.castSucc < a
      · rw [Fin.succAbove_of_castSucc_lt a j h]
        have h' : j.1 < a.1 := h
        simp [h']
      · rw [Fin.succAbove_of_le_castSucc a j (not_lt.mp h)]
        have h' : ¬ j.1 < a.1 := fun hl => h hl
        simp [h']
    have hb_val : (b.succAbove (σ j)).1 = if (σ j).1 < b.1 then (σ j).1 else (σ j).1 + 1 := by
      by_cases h : (σ j).castSucc < b
      · rw [Fin.succAbove_of_castSucc_lt b (σ j) h]
        have h' : (σ j).1 < b.1 := h
        simp [h']
      · rw [Fin.succAbove_of_le_castSucc b (σ j) (not_lt.mp h)]
        have h' : ¬ (σ j).1 < b.1 := fun hl => h hl
        simp [h']
    by_cases h1 : j.1 + 1 = b.1
    · have ha1 : a.succAbove j = b := Fin.ext (by rw [ha_val]; split_ifs <;> omega)
      have hb1 : b.succAbove (σ j) = a := Fin.ext (by
        rw [hb_val, hσv]; split_ifs <;> omega)
      rw [ha1, hb1, hxeq]
    · congr 1; apply Fin.ext
      rw [ha_val, hb_val, hσv]
      split_ifs <;> omega
  rw [hcomp, eps5_comp_perm, sign_adjCycle a.1 (b.1 - a.1 - 1) hlt5, hxeq]
  push_cast
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hparity : ((-1 : A) ^ a.1) * ((-1 : A) ^ (b.1 - a.1 - 1)) + (-1 : A) ^ b.1 = 0 := by
    rw [← pow_add, show a.1 + (b.1 - a.1 - 1) = b.1 - 1 by omega]
    have hb1 : b.1 = (b.1 - 1) + 1 := by omega
    conv_rhs => rw [← zero_mul ((-1 : A) ^ (b.1 - 1))]
    conv_lhs => arg 2; rw [hb1, pow_succ]
    ring
  calc
    (-1 : A) ^ a.1 * (v (x b) * ((-1 : A) ^ (b.1 - a.1 - 1) * (eps5 (x ∘ b.succAbove) : A))) +
        (-1 : A) ^ b.1 * (v (x b) * (eps5 (x ∘ b.succAbove) : A))
      = (((-1 : A) ^ a.1) * ((-1 : A) ^ (b.1 - a.1 - 1)) + (-1 : A) ^ b.1) *
          (v (x b) * (eps5 (x ∘ b.succAbove) : A)) := by ring
    _ = 0 := by rw [hparity, zero_mul]

/-- Explicit 6-term form of `eps5_plucker` on `![m, i, j, p, q, r]`. -/
theorem eps5_plucker6 {A : Type*} [CommRing A] (v : Fin 5 → A) (m i j p q r : Fin 5) :
    v j * (eps5 ![m, i, p, q, r] : A) - v i * (eps5 ![m, j, p, q, r] : A) +
      v m * (eps5 ![i, j, p, q, r] : A) =
    v p * (eps5 ![m, i, j, q, r] : A) - v q * (eps5 ![m, i, j, p, r] : A) +
      v r * (eps5 ![m, i, j, p, q] : A) := by
  have h := eps5_plucker ![m, i, j, p, q, r] v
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
  rw [h0, h1, h2, h3, h4, h5] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
    show ((5 : Fin 6) : ℕ) = 5 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, pow_zero, pow_one, zsmul_eq_mul, Int.cast_one,
    Int.cast_neg, Int.cast_pow] at h
  linear_combination h

/-- If `eps5 y ≠ 0`, then `y` is bijective so `∑ k, wt5 (y k) = 6`. -/
lemma sum_wt5_of_eps5_ne_zero {y : Fin 5 → Fin 5} (hy : eps5 y ≠ 0) :
    ∑ k : Fin 5, wt5 (y k) = 6 := by
  have hb : Function.Bijective y := by
    by_contra hnb; exact hy (by unfold eps5; exact dite_eq_right_iff.mpr fun h => (hnb h).elim)
  rw [Fintype.sum_bijective y hb _ _ (fun _ => rfl)]
  exact sum_wt5

/-- If `eps5 y ≠ 0`, then `∏ k, c (y k) = ∏ s, c s` for any `c : Fin 5 → R`. -/
lemma prod_of_eps5_ne_zero {R : Type*} [CommMonoid R] {y : Fin 5 → Fin 5} (hy : eps5 y ≠ 0)
    (c : Fin 5 → R) : ∏ k : Fin 5, c (y k) = ∏ s : Fin 5, c s := by
  have hb : Function.Bijective y := by
    by_contra hnb; exact hy (by unfold eps5; exact dite_eq_right_iff.mpr fun h => (hnb h).elim)
  exact Fintype.prod_bijective y hb _ _ (fun _ => rfl)

lemma eps5_shift_2 (a b c d e : Fin 5) :
    eps5 ![c, a, b, d, e] = eps5 ![a, b, c, d, e] := by
  have h1 : ![c, a, b, d, e] = ![a, c, b, d, e] ∘ Equiv.swap (0 : Fin 5) 1 := by
    funext k; fin_cases k <;> rfl
  have h2 : ![a, c, b, d, e] = ![a, b, c, d, e] ∘ Equiv.swap (1 : Fin 5) 2 := by
    funext k; fin_cases k <;> rfl
  rw [h1, eps5_swap _ (by decide), h2, eps5_swap _ (by decide), neg_neg]

lemma eps5_shift_3 (a b c d e : Fin 5) :
    eps5 ![d, a, b, c, e] = -eps5 ![a, b, c, d, e] := by
  have h1 : ![d, a, b, c, e] = ![c, a, b, d, e] ∘ Equiv.swap (0 : Fin 5) 3 := by
    funext k; fin_cases k <;> rfl
  rw [h1, eps5_swap _ (by decide), eps5_shift_2]

lemma eps5_shift_4 (a b c d e : Fin 5) :
    eps5 ![e, a, b, c, d] = eps5 ![a, b, c, d, e] := by
  have h1 : ![e, a, b, c, d] = ![d, a, b, c, e] ∘ Equiv.swap (0 : Fin 5) 4 := by
    funext k; fin_cases k <;> rfl
  rw [h1, eps5_swap _ (by decide), eps5_shift_3, neg_neg]

lemma eps5_swap_01 (a b c d e : Fin 5) :
    eps5 ![b, a, c, d, e] = -eps5 ![a, b, c, d, e] := by
  have h : ![b, a, c, d, e] = ![a, b, c, d, e] ∘ Equiv.swap (0 : Fin 5) 1 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

lemma eps5_swap_12 (a b c d e : Fin 5) :
    eps5 ![a, c, b, d, e] = -eps5 ![a, b, c, d, e] := by
  have h : ![a, c, b, d, e] = ![a, b, c, d, e] ∘ Equiv.swap (1 : Fin 5) 2 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

lemma eps5_swap_23 (a b c d e : Fin 5) :
    eps5 ![a, b, d, c, e] = -eps5 ![a, b, c, d, e] := by
  have h : ![a, b, d, c, e] = ![a, b, c, d, e] ∘ Equiv.swap (2 : Fin 5) 3 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

lemma eps5_swap_34 (a b c d e : Fin 5) :
    eps5 ![a, b, c, e, d] = -eps5 ![a, b, c, d, e] := by
  have h : ![a, b, c, e, d] = ![a, b, c, d, e] ∘ Equiv.swap (3 : Fin 5) 4 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

lemma eps5_swap_02 (a b c d e : Fin 5) :
    eps5 ![c, b, a, d, e] = -eps5 ![a, b, c, d, e] := by
  have h : ![c, b, a, d, e] = ![a, b, c, d, e] ∘ Equiv.swap (0 : Fin 5) 2 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

lemma eps5_swap_03 (a b c d e : Fin 5) :
    eps5 ![d, b, c, a, e] = -eps5 ![a, b, c, d, e] := by
  have h : ![d, b, c, a, e] = ![a, b, c, d, e] ∘ Equiv.swap (0 : Fin 5) 3 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

lemma eps5_swap_04 (a b c d e : Fin 5) :
    eps5 ![e, b, c, d, a] = -eps5 ![a, b, c, d, e] := by
  have h : ![e, b, c, d, a] = ![a, b, c, d, e] ∘ Equiv.swap (0 : Fin 5) 4 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

/-! ### Exterior Algebra Building Blocks over Any `K`-Algebra `A` -/

section ExtForms

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

private lemma ιA_sq (x : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A x = 0 :=
  ExteriorAlgebra.ι_sq_zero x

private lemma ιA_anticomm (x y : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y = -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := A) (x + y)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma ιA_mul_mem2 (x y : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y ∈ ⋀[A]^2 (KaehlerDifferential K A) := by
  have hx : ExteriorAlgebra.ι A x ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
  have hy : ExteriorAlgebra.ι A y ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
  exact SetLike.GradedMul.mul_mem hx hy

private lemma ιA_mul3_mem3 (x y z : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A z ∈
      ⋀[A]^3 (KaehlerDifferential K A) := by
  have hz : ExteriorAlgebra.ι A z ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
  exact SetLike.GradedMul.mul_mem (ιA_mul_mem2 x y) hz

/-- Ordered 2-form `∑_{a < b} c a b • (ω a ∧ ω b)` in `Ω²_{A/K}`. -/
def sumPairs (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    deRhamModule K A 2 :=
  ⟨∑ a : Fin 5, ∑ b : Fin 5,
      if a < b then c a b • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0,
    Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => by
      split_ifs
      · exact Submodule.smul_mem _ _ (ιA_mul_mem2 (ω a) (ω b))
      · exact Submodule.zero_mem _⟩

lemma sumPairs_val (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (sumPairs c ω).1 = ∑ a : Fin 5, ∑ b : Fin 5,
      if a < b then c a b • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0 := rfl

/-- Ordered 3-form `∑_{p < q < r} c p q r • (ω p ∧ ω q ∧ ω r)` in `Ω³_{A/K}`. -/
def sumTriples (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    deRhamModule K A 3 :=
  ⟨∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
      if p < q ∧ q < r then
        c p q r • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r))
      else 0,
    Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => Submodule.sum_mem _ fun r _ => by
      split_ifs
      · exact Submodule.smul_mem _ _ (ιA_mul3_mem3 (ω p) (ω q) (ω r))
      · exact Submodule.zero_mem _⟩

lemma sumTriples_val (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (sumTriples c ω).1 = ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
      if p < q ∧ q < r then
        c p q r • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r))
      else 0 := rfl

lemma sumPairs_congr {c₁ c₂ : Fin 5 → Fin 5 → A} (ω : Fin 5 → KaehlerDifferential K A)
    (h : ∀ a b : Fin 5, a < b → c₁ a b = c₂ a b) :
    sumPairs c₁ ω = sumPairs c₂ ω := by
  apply Subtype.ext
  simp only [sumPairs_val]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte, h a b hab]
  · simp only [hab, ↓reduceIte]

lemma sumTriples_congr {c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A} (ω : Fin 5 → KaehlerDifferential K A)
    (h : ∀ p q r : Fin 5, p < q → q < r → c₁ p q r = c₂ p q r) :
    sumTriples c₁ ω = sumTriples c₂ ω := by
  apply Subtype.ext
  simp only [sumTriples_val]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases hpqr : p < q ∧ q < r
  · simp only [hpqr, h p q r hpqr.1 hpqr.2]
  · simp only [hpqr, ↓reduceIte]

lemma sumPairs_add (c₁ c₂ : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumPairs (fun a b => c₁ a b + c₂ a b) ω = sumPairs c₁ ω + sumPairs c₂ ω := by
  apply Subtype.ext
  rw [Submodule.coe_add, sumPairs_val, sumPairs_val, sumPairs_val]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [add_smul]

lemma sumPairs_sub (c₁ c₂ : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumPairs (fun a b => c₁ a b - c₂ a b) ω = sumPairs c₁ ω - sumPairs c₂ ω := by
  apply Subtype.ext
  rw [Submodule.coe_sub, sumPairs_val, sumPairs_val, sumPairs_val]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [sub_smul]

lemma sumPairs_smul (r : A) (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumPairs (fun a b => r * c a b) ω = r • sumPairs c ω := by
  apply Subtype.ext
  rw [SetLike.val_smul, sumPairs_val, sumPairs_val]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [mul_smul]

lemma sumTriples_add (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriples (fun p q r => c₁ p q r + c₂ p q r) ω = sumTriples c₁ ω + sumTriples c₂ ω := by
  apply Subtype.ext
  rw [Submodule.coe_add, sumTriples_val, sumTriples_val, sumTriples_val]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [add_smul]

lemma sumTriples_sub (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriples (fun p q r => c₁ p q r - c₂ p q r) ω = sumTriples c₁ ω - sumTriples c₂ ω := by
  apply Subtype.ext
  rw [Submodule.coe_sub, sumTriples_val, sumTriples_val, sumTriples_val]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [sub_smul]

lemma sumTriples_smul (s : A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriples (fun p q r => s * c p q r) ω = s • sumTriples c ω := by
  apply Subtype.ext
  rw [SetLike.val_smul, sumTriples_val, sumTriples_val]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [mul_smul]

/-- Wedge of a 1-form `∑ s, u s • ω s` with a 1-form `∑ a, c a • ω a` in ordered pairs. -/
lemma wedge1_mul_sumSingles (u c : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) *
      (∑ a : Fin 5, c a • ExteriorAlgebra.ι A (ω a)) =
    (sumPairs (fun a b => u a * c b - u b * c a) ω).1 := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  -- Split each `(s, a)` into `s < a`, `s = a` (= 0), and `a < s` (negated & swapped):
  have hsplit : ∀ s a : Fin 5,
      (u s * c a) • (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω a)) =
      (if s < a then (u s * c a) • (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω a)) else 0) +
      (if a < s then (-(u s * c a)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω s)) else 0) := by
    intro s a
    rcases lt_trichotomy s a with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp
    · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte, zero_add]
      rw [ιA_anticomm (ω s) (ω a), smul_neg, neg_smul]
  trans (∑ s : Fin 5, ∑ a : Fin 5,
      ((if s < a then (u s * c a) • (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω a)) else 0) +
       (if a < s then (-(u s * c a)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω s)) else 0)))
  · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => hsplit s a
  simp_rw [Finset.sum_add_distrib]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [sumPairs_val]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [sub_eq_add_neg, add_smul]

/-- Wedge of a 1-form `∑ s, u s • ω s` with an ordered 2-form `sumPairs c ω` in ordered triples. -/
lemma wedge1_mul_sumPairs (u : Fin 5 → A) (c : Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * (sumPairs c ω).1 =
    (sumTriples (fun p q r => u p * c q r - u q * c p r + u r * c p q) ω).1 := by
  change (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) *
      (∑ a : Fin 5, ∑ b : Fin 5, if a < b then c a b • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0) = _
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ s a b : Fin 5,
      (u s • ExteriorAlgebra.ι A (ω s)) *
        (if a < b then c a b • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0) =
      (if s < a ∧ a < b then (u s * c a b) • (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0) +
      (if a < s ∧ s < b then (-(u s * c a b)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω b)) else 0) +
      (if a < b ∧ b < s then (u s * c a b) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω s)) else 0) := by
    intro s a b
    by_cases hab : a < b
    · rw [ite_eq_left_iff.mpr fun h => (h hab).elim, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, ← mul_assoc]
      rcases lt_trichotomy s a with hsa | rfl | has
      · have h0 : s < a ∧ a < b := ⟨hsa, hab⟩
        have h1 : ¬ (a < s ∧ s < b) := fun h => lt_asymm hsa h.1
        have h2 : ¬ (a < b ∧ b < s) := fun h => lt_asymm (lt_trans hsa hab) h.2
        rw [ite_eq_left_iff.mpr fun h => (h h0).elim, ite_eq_right_iff.mpr fun h => (h1 h).elim,
          ite_eq_right_iff.mpr fun h => (h2 h).elim, add_zero, add_zero]
      · have h0 : ¬ (s < s ∧ s < b) := fun h => lt_irrefl _ h.1
        have h1 : ¬ (s < s ∧ s < b) := h0
        have h2 : ¬ (s < b ∧ b < s) := fun h => lt_asymm hab h.2
        rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, ite_eq_right_iff.mpr fun h => (h1 h).elim,
          ite_eq_right_iff.mpr fun h => (h2 h).elim, add_zero, add_zero, ιA_sq, zero_mul, smul_zero]
      · rcases lt_trichotomy s b with hsb | rfl | hbs
        · have h0 : ¬ (s < a ∧ a < b) := fun h => lt_asymm has h.1
          have h1 : a < s ∧ s < b := ⟨has, hsb⟩
          have h2 : ¬ (a < b ∧ b < s) := fun h => lt_asymm hsb h.2
          rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, ite_eq_left_iff.mpr fun h => (h h1).elim,
            ite_eq_right_iff.mpr fun h => (h2 h).elim, zero_add, add_zero,
            ιA_anticomm (ω s) (ω a), neg_mul, smul_neg, neg_smul]
        · have h0 : ¬ (s < a ∧ a < s) := fun h => lt_asymm has h.1
          have h1 : ¬ (a < s ∧ s < s) := fun h => lt_irrefl _ h.2
          have h2 : ¬ (a < s ∧ s < s) := h1
          rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, ite_eq_right_iff.mpr fun h => (h1 h).elim,
            ite_eq_right_iff.mpr fun h => (h2 h).elim, add_zero, add_zero,
            ιA_anticomm (ω s) (ω a), neg_mul, mul_assoc, ιA_sq, mul_zero, neg_zero, smul_zero]
        · have h0 : ¬ (s < a ∧ a < b) := fun h => lt_asymm has h.1
          have h1 : ¬ (a < s ∧ s < b) := fun h => lt_asymm hbs h.2
          have h2 : a < b ∧ b < s := ⟨hab, hbs⟩
          rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, ite_eq_right_iff.mpr fun h => (h1 h).elim,
            ite_eq_left_iff.mpr fun h => (h h2).elim, zero_add, zero_add,
            ιA_anticomm (ω s) (ω a), neg_mul, mul_assoc, ιA_anticomm (ω s) (ω b),
            mul_neg, neg_neg, ← mul_assoc]
    · have h0 : ¬ (s < a ∧ a < b) := fun h => hab h.2
      have h1 : ¬ (a < s ∧ s < b) := fun h => hab (lt_trans h.1 h.2)
      have h2 : ¬ (a < b ∧ b < s) := fun h => hab h.1
      rw [ite_eq_right_iff.mpr fun h => (hab h).elim, mul_zero,
        ite_eq_right_iff.mpr fun h => (h0 h).elim, ite_eq_right_iff.mpr fun h => (h1 h).elim,
        ite_eq_right_iff.mpr fun h => (h2 h).elim, add_zero, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  -- Reindex the 2nd sum `(s, a, b) ↦ (a, s, b)` and 3rd sum `(s, a, b) ↦ (a, b, s)`:
  have hS2 : (∑ s : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
        if a < s ∧ s < b then (-(u s * c a b)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω b)) else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < r then (-(u q * c p r)) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r)) else 0 := by
    rw [Finset.sum_comm]
  have hS3 : (∑ s : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
        if a < b ∧ b < s then (u s * c a b) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω s)) else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < r then (u r * c p q) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_comm]
  rw [hS2, hS3, sumTriples_val]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [sub_eq_add_neg, add_smul]

/-- Horizontal weighted 3-form `Φ_i(z, ω) = ι_{∂_i} ι_E (ω₀ ∧ … ∧ ω₄)` in `Ω³_{A/K}`. -/
def PhiForm (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i : Fin 5) :
    deRhamModule K A 3 :=
  sumTriples (fun p q r => ∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) ω

/-- Horizontal weighted 2-form `Θ_{ij}(z, ω) = ι_{∂_j} ι_{∂_i} ι_E (ω₀ ∧ … ∧ ω₄)` in `Ω²_{A/K}`. -/
def ThetaForm (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    deRhamModule K A 2 :=
  sumPairs (fun a b => ∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) ω

/-- Contracted volume 3-form `vol3_{ij}(ω) = ι_{∂_j} ι_{∂_i} (ω₀ ∧ … ∧ ω₄)` in `Ω³_{A/K}`. -/
def vol3Form (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) : deRhamModule K A 3 :=
  sumTriples (fun p q r => (eps5 ![i, j, p, q, r] : A)) ω

/-- Contracted volume 2-form `vol2_{ijr}(ω) = ι_{∂_r} ι_{∂_j} ι_{∂_i} (ω₀ ∧ … ∧ ω₄)` in `Ω²_{A/K}`. -/
def vol2Form (ω : Fin 5 → KaehlerDifferential K A) (i j r : Fin 5) : deRhamModule K A 2 :=
  sumPairs (fun a b => (eps5 ![i, j, r, a, b] : A)) ω

/-- Horizontal 1-form `Ψ_{ijr}(z, ω)` used in the Čech 1-cocycle identity (L3). -/
def PsiForm (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j r : Fin 5) :
    DeRhamAlg K A :=
  ∑ a : Fin 5, (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, r, a] : A)) •
    ExteriorAlgebra.ι A (ω a)

lemma ThetaForm_self (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i : Fin 5) :
    ThetaForm z ω i i = 0 := by
  apply Subtype.ext
  rw [ThetaForm, sumPairs_val, Submodule.coe_zero]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs
  · have hz : ∀ m : Fin 5, eps5 ![m, i, i, a, b] = 0 := fun m =>
      eps5_eq_zero_of_eq (a := (1 : Fin 5)) (b := 2) (by decide) rfl
    simp [hz]
  · rfl

lemma ThetaForm_anticomm (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    ThetaForm z ω j i = -ThetaForm z ω i j := by
  apply Subtype.ext
  rw [Submodule.coe_neg, ThetaForm, ThetaForm, sumPairs_val, sumPairs_val]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [← neg_smul, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    rw [eps5_swap_12, Int.cast_neg, mul_neg]
  · simp

/-- Functoriality of `PhiForm` under any `K`-algebra hom `φ : A →ₐ[K] B`. -/
lemma deRhamMap_PhiForm {B : Type _} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i : Fin 5) :
    deRhamMap φ 3 (PhiForm z ω i) = PhiForm (φ ∘ z) (kaehlerMap φ ∘ ω) i := by
  apply Subtype.ext
  change deRhamAlgMap φ (PhiForm z ω i).1 = (PhiForm (φ ∘ z) (kaehlerMap φ ∘ ω) i).1
  rw [PhiForm, PhiForm, sumTriples_val, sumTriples_val]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · simp only [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_ι,
      map_sum, map_natCast, map_intCast, Function.comp_apply]
  · simp

/-- Functoriality of `ThetaForm` under any `K`-algebra hom `φ : A →ₐ[K] B`. -/
lemma deRhamMap_ThetaForm {B : Type _} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    deRhamMap φ 2 (ThetaForm z ω i j) = ThetaForm (φ ∘ z) (kaehlerMap φ ∘ ω) i j := by
  apply Subtype.ext
  change deRhamAlgMap φ (ThetaForm z ω i j).1 = (ThetaForm (φ ∘ z) (kaehlerMap φ ∘ ω) i j).1
  rw [ThetaForm, ThetaForm, sumPairs_val, sumPairs_val]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_ι,
      map_sum, map_natCast, map_intCast, Function.comp_apply]
  · simp

/-- **(L1a) Scaling invariance of `PhiForm`:** under `z'_s = λ^{w_s} z_s` and
`ω'_s = λ^{w_s} ω_s + (w_s z_s λ^{w_s - 1}) dλ`, `PhiForm z' ω' i = λ^{6 - w_i} • PhiForm z ω i`. -/
theorem PhiForm_scale (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (lam : A) (dlam : KaehlerDifferential K A) (i : Fin 5) :
    PhiForm (fun s => lam ^ wt5 s * z s)
      (fun s => lam ^ wt5 s • ω s + ((wt5 s : A) * z s * lam ^ (wt5 s - 1)) • dlam) i =
    (lam ^ (6 - wt5 i)) • PhiForm z ω i := by
  apply Subtype.ext
  let η : Fin 5 → DeRhamAlg K A := fun s => ExteriorAlgebra.ι A (ω s)
  let dl : DeRhamAlg K A := ExteriorAlgebra.ι A dlam
  have hdl2 : dl * dl = 0 := ιA_sq dlam
  have hηdl : ∀ s : Fin 5, η s * dl = -(dl * η s) := fun s => ιA_anticomm (ω s) dlam
  -- Expand each triple product `(lam^{w_p} η_p + c_p dl) * (lam^{w_q} η_q + c_q dl) * (lam^{w_r} η_r + c_r dl)`:
  have hprod3 : ∀ p q r : Fin 5,
      ExteriorAlgebra.ι A (lam ^ wt5 p • ω p + ((wt5 p : A) * z p * lam ^ (wt5 p - 1)) • dlam) *
      ExteriorAlgebra.ι A (lam ^ wt5 q • ω q + ((wt5 q : A) * z q * lam ^ (wt5 q - 1)) • dlam) *
      ExteriorAlgebra.ι A (lam ^ wt5 r • ω r + ((wt5 r : A) * z r * lam ^ (wt5 r - 1)) • dlam) =
      (lam ^ (wt5 p + wt5 q + wt5 r)) • (η p * η q * η r) +
      dl * (
        ((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) • (η q * η r) -
        ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) • (η p * η r) +
        ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) • (η p * η q)) := by
    intro p q r
    simp only [map_add, map_smul, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_add, smul_smul]
    have hz1 : η p * dl * dl = 0 := by rw [mul_assoc, hdl2, mul_zero]
    have hz2 : dl * η q * dl = 0 := by rw [mul_assoc, hηdl q, mul_neg, ← mul_assoc, hdl2, zero_mul, neg_zero]
    have hz3 : dl * dl * η r = 0 := by rw [hdl2, zero_mul]
    have hz4 : dl * dl * dl = 0 := by rw [hdl2, zero_mul]
    have hm1 : η p * η q * dl = dl * (η p * η q) := by
      rw [mul_assoc, hηdl q, mul_neg, ← mul_assoc, hηdl p, neg_mul, neg_neg, mul_assoc]
    have hm2 : η p * dl * η r = -(dl * (η p * η r)) := by
      rw [hηdl p, neg_mul, mul_assoc]
    have hm3 : dl * η q * η r = dl * (η q * η r) := mul_assoc _ _ _
    change _ = _
    dsimp only [η, dl] at hz1 hz2 hz3 hz4 hm1 hm2 hm3 ⊢
    rw [hz1, hz2, hz3, hz4, hm1, hm2, hm3]
    simp only [smul_zero, add_zero, mul_sub, Algebra.mul_smul_comm, smul_neg]
    have hp1 : lam ^ wt5 r * (lam ^ wt5 q * lam ^ wt5 p) = lam ^ (wt5 p + wt5 q + wt5 r) := by
      rw [pow_add, pow_add]; ring
    have hp2 : ((wt5 r : A) * z r * lam ^ (wt5 r - 1)) * (lam ^ wt5 q * lam ^ wt5 p) =
        (wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1)) := by
      rw [pow_add, pow_add]; ring
    have hp3 : lam ^ wt5 r * (((wt5 q : A) * z q * lam ^ (wt5 q - 1)) * lam ^ wt5 p) =
        (wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r) := by
      rw [pow_add, pow_add]; ring
    have hp4 : lam ^ wt5 r * (lam ^ wt5 q * ((wt5 p : A) * z p * lam ^ (wt5 p - 1))) =
        (wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r) := by
      rw [pow_add, pow_add]; ring
    rw [hp1, hp2, hp3, hp4]
    abel
  -- Helper: symmetric * antisymmetric cancellation in `∑_m ∑_{a < b} ...`:
  have hkill : ∀ (S : Fin 5 → Fin 5 → DeRhamAlg K A),
      (∀ u v, S v u = -S u v) → (∀ u, S u u = 0) →
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < r then
          (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A)) •
            (((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) • S q r -
             ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) • S p r +
             ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) • S p q)
        else 0) = 0 := by
    intro S hSanti hSdiag
    -- Every nonzero term has `{m, i, p, q, r} = Fin 5`, so the exponent of `lam` is `5 - wt5 i`!
    have hexp : ∀ m p q r : Fin 5, eps5 ![m, i, p, q, r] ≠ 0 →
        wt5 m + (wt5 p - 1 + wt5 q + wt5 r) = 5 - wt5 i ∧
        wt5 m + (wt5 p + (wt5 q - 1) + wt5 r) = 5 - wt5 i ∧
        wt5 m + (wt5 p + wt5 q + (wt5 r - 1)) = 5 - wt5 i := by
      intro m p q r hne
      have hs := sum_wt5_of_eps5_ne_zero hne
      rw [Fin.sum_univ_five] at hs
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hs
      have hp := wt5_pos p; have hq := wt5_pos q; have hr := wt5_pos r; have hi := wt5_le_two i
      omega
    -- Rewrite each term factoring out `lam ^ (5 - wt5 i)` and grouping by `(a < b)`:
    let W : Fin 5 → A := fun s => (wt5 s : A) * z s
    have hcoeff : ∀ p q r : Fin 5,
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A)) •
          (((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) • S q r -
           ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) • S p r +
           ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) • S p q) =
        lam ^ (5 - wt5 i) • ∑ m : Fin 5,
          ((W m * W p * (eps5 ![m, i, p, q, r] : A)) • S q r -
           (W m * W q * (eps5 ![m, i, p, q, r] : A)) • S p r +
           (W m * W r * (eps5 ![m, i, p, q, r] : A)) • S p q) := by
      intro p q r
      rw [Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hne : eps5 ![m, i, p, q, r] = 0
      · simp [hne]
      · obtain ⟨he1, he2, he3⟩ := hexp m p q r hne
        simp only [smul_add, smul_sub, smul_smul, W]
        have h1 : (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A) *
            ((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) =
            lam ^ (5 - wt5 i) * ((wt5 m : A) * z m * ((wt5 p : A) * z p) * (eps5 ![m, i, p, q, r] : A)) := by
          rw [← he1, pow_add]; ring
        have h2 : (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A) *
            ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) =
            lam ^ (5 - wt5 i) * ((wt5 m : A) * z m * ((wt5 q : A) * z q) * (eps5 ![m, i, p, q, r] : A)) := by
          rw [← he2, pow_add]; ring
        have h3 : (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A) *
            ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) =
            lam ^ (5 - wt5 i) * ((wt5 m : A) * z m * ((wt5 r : A) * z r) * (eps5 ![m, i, p, q, r] : A)) := by
          rw [← he3, pow_add]; ring
        rw [h1, h2, h3]
    simp_rw [hcoeff]
    have hpull : ∀ (f : Fin 5 → Fin 5 → Fin 5 → DeRhamAlg K A),
        (∑ p, ∑ q, ∑ r, if p < q ∧ q < r then lam ^ (5 - wt5 i) • f p q r else 0) =
        lam ^ (5 - wt5 i) • (∑ p, ∑ q, ∑ r, if p < q ∧ q < r then f p q r else 0) := by
      intro f; simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    rw [hpull]
    suffices hcore :
        (∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
          if p < q ∧ q < r then
            ∑ m : Fin 5,
              ((W m * W p * (eps5 ![m, i, p, q, r] : A)) • S q r -
               (W m * W q * (eps5 ![m, i, p, q, r] : A)) • S p r +
               (W m * W r * (eps5 ![m, i, p, q, r] : A)) • S p q)
          else 0) = 0 by rw [hcore, smul_zero]
    -- Rewrite each `S a b` with `a < b` as sum over the OTHER 2 indices `(m, t)` with `eps5 ![m, i, t, a, b]`:
    -- Notice: `W m * W t * eps5 ![m, i, t, a, b]` is antisymmetric in `(m, t)`!
    have hantisym : ∀ a b : Fin 5,
        ∑ m : Fin 5, ∑ t : Fin 5, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b = 0 := by
      intro a b
      simp_rw [← Finset.sum_smul]
      suffices h0 : ∑ m : Fin 5, ∑ t : Fin 5, W m * W t * (eps5 ![m, i, t, a, b] : A) = 0 by
        rw [h0, zero_smul]
      -- Split into `m < t`, `m = t`, `t < m` (cancels by `eps5_swap_02`):
      have hsp : ∀ m t : Fin 5,
          W m * W t * (eps5 ![m, i, t, a, b] : A) =
          (if m < t then W m * W t * (eps5 ![m, i, t, a, b] : A) else 0) +
          (if t < m then -(W t * W m * (eps5 ![t, i, m, a, b] : A)) else 0) := by
        intro m t
        rcases lt_trichotomy m t with hlt | rfl | hgt
        · simp [hlt, not_lt.mpr (le_of_lt hlt)]
        · have hz : eps5 ![m, i, m, a, b] = 0 := eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl
          simp [hz]
        · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte, zero_add]
          rw [eps5_swap_02 t i m a b, Int.cast_neg]; ring
      trans (∑ m : Fin 5, ∑ t : Fin 5,
          ((if m < t then W m * W t * (eps5 ![m, i, t, a, b] : A) else 0) +
           (if t < m then -(W t * W m * (eps5 ![t, i, m, a, b] : A)) else 0)))
      · exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => hsp m t
      simp_rw [Finset.sum_add_distrib]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      have hneg_ite : ∀ (t m : Fin 5),
          (if t < m then -(W t * W m * (eps5 ![t, i, m, a, b] : A)) else 0) =
          -(if t < m then W t * W m * (eps5 ![t, i, m, a, b] : A) else 0) := by
        intro t m; split_ifs <;> simp
      simp_rw [hneg_ite, Finset.sum_neg_distrib]
      exact add_neg_cancel _
    -- Show `hcore = ∑ a < b, ∑ m, ∑ t, (W m * W t * eps5 ![m, i, t, a, b]) • S a b`:
    have hreidx :
        (∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
          if p < q ∧ q < r then
            ∑ m : Fin 5,
              ((W m * W p * (eps5 ![m, i, p, q, r] : A)) • S q r -
               (W m * W q * (eps5 ![m, i, p, q, r] : A)) • S p r +
               (W m * W r * (eps5 ![m, i, p, q, r] : A)) • S p q)
          else 0) =
        ∑ a : Fin 5, ∑ b : Fin 5, if a < b then
          ∑ m : Fin 5, ∑ t : Fin 5, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b
        else 0 := by
      -- For fixed `a < b` and `m`, split `∑ t` into `t < a`, `t = a` (=0), `a < t < b`, `t = b` (=0), `b < t`:
      have hinner : ∀ a b : Fin 5, a < b →
          (∑ m : Fin 5, ∑ t : Fin 5, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b) =
          (∑ t : Fin 5, if t < a then ∑ m, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b else 0) +
          (∑ t : Fin 5, if a < t ∧ t < b then ∑ m, -(W m * W t * (eps5 ![m, i, a, t, b] : A)) • S a b else 0) +
          (∑ t : Fin 5, if b < t then ∑ m, (W m * W t * (eps5 ![m, i, a, b, t] : A)) • S a b else 0) := by
        intro a b hab
        rw [Finset.sum_comm]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rcases lt_trichotomy t a with hta | rfl | hat
        · have h1 : ¬ (a < t ∧ t < b) := fun h => lt_asymm hta h.1
          have h2 : ¬ (b < t) := fun h => lt_asymm (lt_trans hta hab) h
          simp [hta, h1, h2]
        · have h1 : ¬ (t < t) := lt_irrefl _
          have h3 : ¬ (b < t) := not_lt.mpr (le_of_lt hab)
          simp only [h1, h3, false_and, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [eps5_eq_zero_of_eq (a := 2) (b := 3) (by decide) rfl]; simp
        · rcases lt_trichotomy t b with htb | rfl | hbt
          · have h1 : ¬ (t < a) := not_lt.mpr (le_of_lt hat)
            have h2 : ¬ (b < t) := not_lt.mpr (le_of_lt htb)
            simp only [h1, h2, hat, htb, and_self, ↓reduceIte, zero_add, add_zero]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [eps5_swap_23 m i a t b, Int.cast_neg, mul_neg, neg_smul]
          · have h1 : ¬ (t < a) := not_lt.mpr (le_of_lt hat)
            have h3 : ¬ (t < t) := lt_irrefl _
            simp only [h1, h3, and_false, ↓reduceIte, add_zero]
            refine Finset.sum_eq_zero fun m _ => ?_
            rw [eps5_eq_zero_of_eq (a := 2) (b := 4) (by decide) rfl]; simp
          · have h1 : ¬ (t < a) := not_lt.mpr (le_of_lt hat)
            have h2 : ¬ (a < t ∧ t < b) := fun h => lt_asymm hbt h.2
            simp only [h1, h2, hbt, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hrot : eps5 ![m, i, t, a, b] = eps5 ![m, i, a, b, t] := by
              rw [eps5_swap_23 m i a t b, eps5_swap_34 m i a b t, neg_neg]
            rw [hrot]
      symm
      trans (∑ a : Fin 5, ∑ b : Fin 5, if a < b then
          (∑ t : Fin 5, if t < a then ∑ m, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b else 0) +
          (∑ t : Fin 5, if a < t ∧ t < b then ∑ m, -(W m * W t * (eps5 ![m, i, a, t, b] : A)) • S a b else 0) +
          (∑ t : Fin 5, if b < t then ∑ m, (W m * W t * (eps5 ![m, i, a, b, t] : A)) • S a b else 0)
        else 0)
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs with hab
        · exact hinner a b hab
        · rfl
      -- Distribute `if a < b` across the 3 sums and reindex `(a, b, t)` to `(p, q, r)`:
      have hdist : ∀ a b : Fin 5,
          (if a < b then
            (∑ t : Fin 5, if t < a then ∑ m, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b else 0) +
            (∑ t : Fin 5, if a < t ∧ t < b then ∑ m, -(W m * W t * (eps5 ![m, i, a, t, b] : A)) • S a b else 0) +
            (∑ t : Fin 5, if b < t then ∑ m, (W m * W t * (eps5 ![m, i, a, b, t] : A)) • S a b else 0)
          else 0) =
          (∑ t : Fin 5, if t < a ∧ a < b then ∑ m, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b else 0) +
          (∑ t : Fin 5, if a < t ∧ t < b then ∑ m, -(W m * W t * (eps5 ![m, i, a, t, b] : A)) • S a b else 0) +
          (∑ t : Fin 5, if a < b ∧ b < t then ∑ m, (W m * W t * (eps5 ![m, i, a, b, t] : A)) • S a b else 0) := by
        intro a b
        by_cases hab : a < b
        · simp [hab]
        · simp only [hab, ↓reduceIte, and_false, false_and, Finset.sum_const_zero, add_zero, zero_add]
          symm
          refine Finset.sum_eq_zero fun t _ => ?_
          have hnt : ¬ (a < t ∧ t < b) := fun h => hab (lt_trans h.1 h.2)
          simp [hnt]
      simp_rw [hdist, Finset.sum_add_distrib]
      have h1 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ t : Fin 5,
            if t < a ∧ a < b then ∑ m, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b else 0) =
          ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
            if p < q ∧ q < r then ∑ m, (W m * W p * (eps5 ![m, i, p, q, r] : A)) • S q r else 0 := by
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      have h2 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ t : Fin 5,
            if a < t ∧ t < b then ∑ m, -(W m * W t * (eps5 ![m, i, a, t, b] : A)) • S a b else 0) =
          ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
            if p < q ∧ q < r then ∑ m, -(W m * W q * (eps5 ![m, i, p, q, r] : A)) • S p r else 0 := by
        refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_comm]
      rw [h1, h2]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · simp only [← Finset.sum_add_distrib, sub_eq_add_neg, neg_smul]
      · simp
    rw [hreidx]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs
    · exact hantisym a b
    · rfl
  -- Combine `hprod3` and `hkill`!
  rw [SetLike.val_smul, PhiForm, PhiForm, sumTriples_val, sumTriples_val]
  simp_rw [hprod3, smul_add]
  have hdist_if : ∀ p q r : Fin 5,
      (if p < q ∧ q < r then
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A)) •
          (lam ^ (wt5 p + wt5 q + wt5 r) • (η p * η q * η r)) +
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A)) •
          (dl * (((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) • (η q * η r) -
           ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) • (η p * η r) +
           ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) • (η p * η q)))
      else 0) =
      (if p < q ∧ q < r then
        lam ^ (6 - wt5 i) • ((∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) •
          (η p * η q * η r))
      else 0) +
      dl * (if p < q ∧ q < r then
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A)) •
          (((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) • (η q * η r) -
           ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) • (η p * η r) +
           ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) • (η p * η q))
      else 0) := by
    intro p q r
    split_ifs
    · refine congrArg₂ (· + ·) ?_ (Algebra.mul_smul_comm _ _ _).symm
      rw [smul_smul, smul_smul, Finset.sum_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hne : eps5 ![m, i, p, q, r] = 0
      · simp [hne]
      · have hs := sum_wt5_of_eps5_ne_zero hne
        rw [Fin.sum_univ_five] at hs
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hs
        have hi := wt5_le_two i
        have hexp : wt5 m + (wt5 p + wt5 q + wt5 r) = 6 - wt5 i := by omega
        calc
          (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A) * lam ^ (wt5 p + wt5 q + wt5 r)
            = (lam ^ wt5 m * lam ^ (wt5 p + wt5 q + wt5 r)) * ((wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) := by ring
          _ = lam ^ (6 - wt5 i) * ((wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) := by rw [← pow_add, hexp]
    · simp
  trans (∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
      ((if p < q ∧ q < r then
        lam ^ (6 - wt5 i) • ((∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) •
          (η p * η q * η r))
      else 0) +
      dl * (if p < q ∧ q < r then
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A)) •
          (((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) • (η q * η r) -
           ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) • (η p * η r) +
           ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) • (η p * η q))
      else 0)))
  · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => hdist_if p q r
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hkill (fun a b => η a * η b) (fun a b => ιA_anticomm (ω b) (ω a)) (fun a => ιA_sq (ω a)),
    mul_zero, add_zero]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rfl
  · exact (smul_zero _).symm

/-- **(L1b) Scaling invariance of `ThetaForm`:** under `z'_s = λ^{w_s} z_s` and
`ω'_s = λ^{w_s} ω_s + (w_s z_s λ^{w_s - 1}) dλ`, `ThetaForm z' ω' i j = λ^{6 - w_i - w_j} • ThetaForm z ω i j`. -/
theorem ThetaForm_scale (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (lam : A) (dlam : KaehlerDifferential K A) (i j : Fin 5) :
    ThetaForm (fun s => lam ^ wt5 s * z s)
      (fun s => lam ^ wt5 s • ω s + ((wt5 s : A) * z s * lam ^ (wt5 s - 1)) • dlam) i j =
    (lam ^ (6 - wt5 i - wt5 j)) • ThetaForm z ω i j := by
  apply Subtype.ext
  let η : Fin 5 → DeRhamAlg K A := fun s => ExteriorAlgebra.ι A (ω s)
  let dl : DeRhamAlg K A := ExteriorAlgebra.ι A dlam
  have hdl2 : dl * dl = 0 := ιA_sq dlam
  have hηdl : ∀ s : Fin 5, η s * dl = -(dl * η s) := fun s => ιA_anticomm (ω s) dlam
  have hprod2 : ∀ a b : Fin 5,
      ExteriorAlgebra.ι A (lam ^ wt5 a • ω a + ((wt5 a : A) * z a * lam ^ (wt5 a - 1)) • dlam) *
      ExteriorAlgebra.ι A (lam ^ wt5 b • ω b + ((wt5 b : A) * z b * lam ^ (wt5 b - 1)) • dlam) =
      (lam ^ (wt5 a + wt5 b)) • (η a * η b) +
      dl * (
        ((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) • η b -
        ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) • η a) := by
    intro a b
    simp only [map_add, map_smul, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_add, smul_smul]
    dsimp only [η, dl] at hdl2 hηdl ⊢
    rw [hdl2, hηdl a]
    simp only [smul_zero, add_zero, mul_sub, Algebra.mul_smul_comm, smul_neg]
    have hp1 : lam ^ wt5 b * lam ^ wt5 a = lam ^ (wt5 a + wt5 b) := by rw [pow_add]; ring
    have hp2 : ((wt5 b : A) * z b * lam ^ (wt5 b - 1)) * lam ^ wt5 a =
        (wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1)) := by rw [pow_add]; ring
    have hp3 : lam ^ wt5 b * ((wt5 a : A) * z a * lam ^ (wt5 a - 1)) =
        (wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b) := by rw [pow_add]; ring
    rw [hp1, hp2, hp3]
    abel
  -- `dl` part vanishes by `(m, t)` antisymmetry of `W m * W t * eps5 ![m, i, j, t, s]`:
  have hkill :
      (∑ a : Fin 5, ∑ b : Fin 5,
        if a < b then
          (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A)) •
            (((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) • η b -
             ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) • η a)
        else 0) = 0 := by
    let W : Fin 5 → A := fun s => (wt5 s : A) * z s
    have hcoeff : ∀ a b : Fin 5,
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A)) •
          (((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) • η b -
           ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) • η a) =
        lam ^ (5 - wt5 i - wt5 j) • ∑ m : Fin 5,
          ((W m * W a * (eps5 ![m, i, j, a, b] : A)) • η b -
           (W m * W b * (eps5 ![m, i, j, a, b] : A)) • η a) := by
      intro a b
      rw [Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hne : eps5 ![m, i, j, a, b] = 0
      · simp [hne]
      · have hs := sum_wt5_of_eps5_ne_zero hne
        rw [Fin.sum_univ_five] at hs
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hs
        have ha := wt5_pos a; have hb := wt5_pos b; have hi := wt5_le_two i; have hj := wt5_le_two j
        have he1 : wt5 m + (wt5 a - 1 + wt5 b) = 5 - wt5 i - wt5 j := by omega
        have he2 : wt5 m + (wt5 a + (wt5 b - 1)) = 5 - wt5 i - wt5 j := by omega
        simp only [smul_sub, smul_smul, W]
        have h1 : (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A) *
            ((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) =
            lam ^ (5 - wt5 i - wt5 j) * ((wt5 m : A) * z m * ((wt5 a : A) * z a) * (eps5 ![m, i, j, a, b] : A)) := by
          rw [← he1, pow_add]; ring
        have h2 : (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A) *
            ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) =
            lam ^ (5 - wt5 i - wt5 j) * ((wt5 m : A) * z m * ((wt5 b : A) * z b) * (eps5 ![m, i, j, a, b] : A)) := by
          rw [← he2, pow_add]; ring
        rw [h1, h2]
    simp_rw [hcoeff]
    have hpull : ∀ f : Fin 5 → Fin 5 → DeRhamAlg K A,
        (∑ a, ∑ b, if a < b then lam ^ (5 - wt5 i - wt5 j) • f a b else 0) =
        lam ^ (5 - wt5 i - wt5 j) • (∑ a, ∑ b, if a < b then f a b else 0) := by
      intro f; simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [hpull]
    suffices hcore :
        (∑ a : Fin 5, ∑ b : Fin 5, if a < b then
          ∑ m : Fin 5, ((W m * W a * (eps5 ![m, i, j, a, b] : A)) • η b -
            (W m * W b * (eps5 ![m, i, j, a, b] : A)) • η a)
        else 0) = 0 by rw [hcore, smul_zero]
    have hreidx :
        (∑ a : Fin 5, ∑ b : Fin 5, if a < b then
          ∑ m : Fin 5, ((W m * W a * (eps5 ![m, i, j, a, b] : A)) • η b -
            (W m * W b * (eps5 ![m, i, j, a, b] : A)) • η a)
        else 0) =
        ∑ s : Fin 5, ∑ m : Fin 5, ∑ t : Fin 5, (W m * W t * (eps5 ![m, i, j, t, s] : A)) • η s := by
      symm
      have hsp : ∀ s t : Fin 5,
          (∑ m, (W m * W t * (eps5 ![m, i, j, t, s] : A)) • η s) =
          (if t < s then ∑ m, (W m * W t * (eps5 ![m, i, j, t, s] : A)) • η s else 0) +
          (if s < t then ∑ m, -(W m * W t * (eps5 ![m, i, j, s, t] : A)) • η s else 0) := by
        intro s t
        rcases lt_trichotomy t s with hlt | rfl | hgt
        · simp [hlt, not_lt.mpr (le_of_lt hlt)]
        · simp only [lt_irrefl, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [eps5_eq_zero_of_eq (a := 3) (b := 4) (by decide) rfl]; simp
        · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [eps5_swap_34 m i j s t, Int.cast_neg, mul_neg, neg_smul]
      have h1 : (∑ s : Fin 5, ∑ m : Fin 5, ∑ t : Fin 5, (W m * W t * (eps5 ![m, i, j, t, s] : A)) • η s) =
          ∑ s : Fin 5, ∑ t : Fin 5, ∑ m : Fin 5, (W m * W t * (eps5 ![m, i, j, t, s] : A)) • η s :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [h1]
      trans (∑ s : Fin 5, ∑ t : Fin 5,
          ((if t < s then ∑ m, (W m * W t * (eps5 ![m, i, j, t, s] : A)) • η s else 0) +
           (if s < t then ∑ m, -(W m * W t * (eps5 ![m, i, j, s, t] : A)) • η s else 0)))
      · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => hsp s t
      simp_rw [Finset.sum_add_distrib]
      conv_lhs => arg 1; rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · simp only [← Finset.sum_add_distrib, sub_eq_add_neg, neg_smul]
      · simp
    rw [hreidx]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp_rw [← Finset.sum_smul]
    suffices h0 : ∑ m : Fin 5, ∑ t : Fin 5, W m * W t * (eps5 ![m, i, j, t, s] : A) = 0 by
      rw [h0, zero_smul]
    have hsp : ∀ m t : Fin 5,
        W m * W t * (eps5 ![m, i, j, t, s] : A) =
        (if m < t then W m * W t * (eps5 ![m, i, j, t, s] : A) else 0) +
        (if t < m then -(W t * W m * (eps5 ![t, i, j, m, s] : A)) else 0) := by
      intro m t
      rcases lt_trichotomy m t with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr (le_of_lt hlt)]
      · rw [eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl]; simp
      · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte, zero_add]
        rw [eps5_swap_03 t i j m s, Int.cast_neg]; ring
    trans (∑ m : Fin 5, ∑ t : Fin 5,
        ((if m < t then W m * W t * (eps5 ![m, i, j, t, s] : A) else 0) +
         (if t < m then -(W t * W m * (eps5 ![t, i, j, m, s] : A)) else 0)))
    · exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => hsp m t
    simp_rw [Finset.sum_add_distrib]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    have hneg_ite : ∀ (t m : Fin 5),
        (if t < m then -(W t * W m * (eps5 ![t, i, j, m, s] : A)) else 0) =
        -(if t < m then W t * W m * (eps5 ![t, i, j, m, s] : A) else 0) := by
      intro t m; split_ifs <;> simp
    simp_rw [hneg_ite, Finset.sum_neg_distrib]
    exact add_neg_cancel _
  rw [SetLike.val_smul, ThetaForm, ThetaForm, sumPairs_val, sumPairs_val]
  simp_rw [hprod2, smul_add]
  have hdist_if : ∀ a b : Fin 5,
      (if a < b then
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A)) •
          (lam ^ (wt5 a + wt5 b) • (η a * η b)) +
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A)) •
          (dl * (((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) • η b -
           ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) • η a))
      else 0) =
      (if a < b then
        lam ^ (6 - wt5 i - wt5 j) • ((∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) • (η a * η b))
      else 0) +
      dl * (if a < b then
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A)) •
          (((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) • η b -
           ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) • η a)
      else 0) := by
    intro a b
    split_ifs
    · refine congrArg₂ (· + ·) ?_ (Algebra.mul_smul_comm _ _ _).symm
      rw [smul_smul, smul_smul, Finset.sum_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hne : eps5 ![m, i, j, a, b] = 0
      · simp [hne]
      · have hs := sum_wt5_of_eps5_ne_zero hne
        rw [Fin.sum_univ_five] at hs
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hs
        have hi := wt5_le_two i; have hj := wt5_le_two j
        have hexp : wt5 m + (wt5 a + wt5 b) = 6 - wt5 i - wt5 j := by omega
        calc
          (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A) * lam ^ (wt5 a + wt5 b)
            = (lam ^ wt5 m * lam ^ (wt5 a + wt5 b)) * ((wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) := by ring
          _ = lam ^ (6 - wt5 i - wt5 j) * ((wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) := by rw [← pow_add, hexp]
    · simp
  trans (∑ a : Fin 5, ∑ b : Fin 5,
      ((if a < b then
        lam ^ (6 - wt5 i - wt5 j) • ((∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) • (η a * η b))
      else 0) +
      dl * (if a < b then
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A)) •
          (((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) • η b -
           ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) • η a)
      else 0)))
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hdist_if a b
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hkill, mul_zero, add_zero]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rfl
  · exact (smul_zero _).symm

/-- Diagonal rescaling of `PhiForm` (simultaneously proves `ω_T` and `σ_T` eigenvalues!). -/
theorem PhiForm_diag_scale (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (c : Fin 5 → A) (i : Fin 5) :
    c i • PhiForm (fun s => c s * z s) (fun s => c s • ω s) i =
    (∏ s : Fin 5, c s) • PhiForm z ω i := by
  apply Subtype.ext
  rw [SetLike.val_smul, SetLike.val_smul, PhiForm, PhiForm, sumTriples_val, sumTriples_val]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · simp only [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      Finset.mul_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hne : eps5 ![m, i, p, q, r] = 0
    · simp [hne]
    · have hp := prod_of_eps5_ne_zero hne c
      rw [Fin.prod_univ_five] at hp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hp
      calc
        c i * ((wt5 m : A) * (c m * z m) * (eps5 ![m, i, p, q, r] : A) * (c r * (c q * c p)))
          = (c m * c i * c p * c q * c r) * ((wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) := by ring
        _ = (∏ s : Fin 5, c s) * ((wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) := by rw [hp]
  · simp

/-- Diagonal rescaling of `ThetaForm` (simultaneously proves `ω_T` and `σ_T` eigenvalues!). -/
theorem ThetaForm_diag_scale (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (c : Fin 5 → A) (i j : Fin 5) :
    (c i * c j) • ThetaForm (fun s => c s * z s) (fun s => c s • ω s) i j =
    (∏ s : Fin 5, c s) • ThetaForm z ω i j := by
  apply Subtype.ext
  rw [SetLike.val_smul, SetLike.val_smul, ThetaForm, ThetaForm, sumPairs_val, sumPairs_val]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      Finset.mul_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hne : eps5 ![m, i, j, a, b] = 0
    · simp [hne]
    · have hp := prod_of_eps5_ne_zero hne c
      rw [Fin.prod_univ_five] at hp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hp
      calc
        c i * c j * ((wt5 m : A) * (c m * z m) * (eps5 ![m, i, j, a, b] : A) * (c b * c a))
          = (c m * c i * c j * c a * c b) * ((wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) := by ring
        _ = (∏ s : Fin 5, c s) * ((wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) := by rw [hp]
  · simp

/-- **(L2) Calabi–Yau 3-Form Gluing Identity:**
`G_j • Φ_i - G_i • Φ_j = -(∑ w_s z_s G_s) • vol3_{ij} + (∑ G_s ω_s) ∧ Θ_{ij}`. -/
theorem PhiForm_glue_identity (z G : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    (G j • PhiForm z ω i - G i • PhiForm z ω j).1 =
    (-(∑ m : Fin 5, (wt5 m : A) * z m * G m) • vol3Form ω i j).1 +
    (∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s)) * (ThetaForm z ω i j).1 := by
  unfold PhiForm ThetaForm vol3Form
  rw [wedge1_mul_sumPairs]
  have hL : (G j • sumTriples (fun p q r => ∑ m, (wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) ω -
      G i • sumTriples (fun p q r => ∑ m, (wt5 m : A) * z m * (eps5 ![m, j, p, q, r] : A)) ω).1 =
      (sumTriples (fun p q r =>
        ∑ m : Fin 5, (wt5 m : A) * z m *
          (G j * (eps5 ![m, i, p, q, r] : A) - G i * (eps5 ![m, j, p, q, r] : A))) ω).1 := by
    rw [← sumTriples_smul, ← sumTriples_smul, ← sumTriples_sub]
    refine congrArg Subtype.val (sumTriples_congr ω fun p q r _ _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hR : (-(∑ m : Fin 5, (wt5 m : A) * z m * G m) • sumTriples (fun p q r => (eps5 ![i, j, p, q, r] : A)) ω).1 +
      (sumTriples (fun p q r =>
        G p * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, q, r] : A)) -
        G q * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, p, r] : A)) +
        G r * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, p, q] : A))) ω).1 =
      (sumTriples (fun p q r =>
        ∑ m : Fin 5, (wt5 m : A) * z m *
          (-(G m * (eps5 ![i, j, p, q, r] : A)) +
            G p * (eps5 ![m, i, j, q, r] : A) - G q * (eps5 ![m, i, j, p, r] : A) +
            G r * (eps5 ![m, i, j, p, q] : A))) ω).1 := by
    rw [← sumTriples_smul, ← Submodule.coe_add, ← sumTriples_add]
    refine congrArg Subtype.val (sumTriples_congr ω fun p q r _ _ => ?_)
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      neg_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hL, hR]
  exact congrArg Subtype.val (sumTriples_congr (ω := ω) fun p q r _ _ =>
    Finset.sum_congr rfl fun m _ => by
      have hp := eps5_plucker6 G m i j p q r
      linear_combination (wt5 m : A) * z m * hp)

/-- Corollary of (L2): on `u³ + H = 0` (where `∑ w_s z_s G_s = 0` and `∑ G_s ω_s = 0`),
`G_j • Φ_i = G_i • Φ_j`. -/
theorem PhiForm_glue {z G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (heuler : ∑ m : Fin 5, (wt5 m : A) * z m * G m = 0)
    (hdG : ∑ s : Fin 5, G s • ω s = 0) (i j : Fin 5) :
    G j • PhiForm z ω i = G i • PhiForm z ω j := by
  apply sub_eq_zero.mp; apply Subtype.ext
  rw [PhiForm_glue_identity, heuler, neg_zero, zero_smul, Submodule.coe_zero, zero_add]
  have hdG' : ∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s) = 0 := by
    have := congrArg (ExteriorAlgebra.ι A) hdG
    simpa only [map_sum, map_smul, map_zero] using this
  rw [hdG', zero_mul]

/-- **(L3) Čech 1-Cocycle Identity:**
`G_i • Θ_{jr} - G_j • Θ_{ir} + G_r • Θ_{ij} = (∑ w_s z_s G_s) • vol2_{ijr} + (∑ G_s ω_s) ∧ Ψ_{ijr}`. -/
theorem ThetaForm_cocycle_identity (z G : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (i j r : Fin 5) :
    (G i • ThetaForm z ω j r - G j • ThetaForm z ω i r + G r • ThetaForm z ω i j).1 =
    ((∑ m : Fin 5, (wt5 m : A) * z m * G m) • vol2Form ω i j r).1 +
    (∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s)) * PsiForm z ω i j r := by
  unfold PsiForm ThetaForm vol2Form
  rw [wedge1_mul_sumSingles]
  have hL : (G i • sumPairs (fun a b => ∑ m, (wt5 m : A) * z m * (eps5 ![m, j, r, a, b] : A)) ω -
      G j • sumPairs (fun a b => ∑ m, (wt5 m : A) * z m * (eps5 ![m, i, r, a, b] : A)) ω +
      G r • sumPairs (fun a b => ∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) ω).1 =
      (sumPairs (fun a b =>
        ∑ m : Fin 5, (wt5 m : A) * z m *
          (G i * (eps5 ![m, j, r, a, b] : A) - G j * (eps5 ![m, i, r, a, b] : A) +
            G r * (eps5 ![m, i, j, a, b] : A))) ω).1 := by
    rw [← sumPairs_smul, ← sumPairs_smul, ← sumPairs_smul, ← sumPairs_sub, ← sumPairs_add]
    refine congrArg Subtype.val (sumPairs_congr ω fun a b _ => ?_)
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hR : ((∑ m : Fin 5, (wt5 m : A) * z m * G m) • sumPairs (fun a b => (eps5 ![i, j, r, a, b] : A)) ω).1 +
      (sumPairs (fun a b =>
        G a * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, r, b] : A)) -
        G b * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, r, a] : A))) ω).1 =
      (sumPairs (fun a b =>
        ∑ m : Fin 5, (wt5 m : A) * z m *
          (G m * (eps5 ![i, j, r, a, b] : A) +
            G a * (eps5 ![m, i, j, r, b] : A) - G b * (eps5 ![m, i, j, r, a] : A))) ω).1 := by
    rw [← sumPairs_smul, ← Submodule.coe_add, ← sumPairs_add]
    refine congrArg Subtype.val (sumPairs_congr ω fun a b _ => ?_)
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hL, hR]
  refine congrArg Subtype.val (sumPairs_congr ω fun a b _ => ?_)
  refine Finset.sum_congr rfl fun m _ => ?_
  -- Apply `eps5_plucker6 G m i j r a b` and note signs!
  have hp := eps5_plucker6 G m i j r a b
  -- `eps5 ![m, i, r, a, b]`, `eps5 ![m, j, r, a, b]`, `eps5 ![i, j, r, a, b]` match `![m, i, j, r, a, b]`!
  -- Wait: `eps5_plucker6 G m i j r a b` is:
  --   G j * eps5 ![m,i,r,a,b] - G i * eps5 ![m,j,r,a,b] + G m * eps5 ![i,j,r,a,b]
  --   = G r * eps5 ![m,i,j,a,b] - G a * eps5 ![m,i,j,r,b] + G b * eps5 ![m,i,j,r,a]!
  linear_combination -(wt5 m : A) * z m * hp

/-- Corollary of (L3): on `u³ + H = 0`, `G_i • Θ_{jr} - G_j • Θ_{ir} + G_r • Θ_{ij} = 0`. -/
theorem ThetaForm_cocycle {z G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (heuler : ∑ m : Fin 5, (wt5 m : A) * z m * G m = 0)
    (hdG : ∑ s : Fin 5, G s • ω s = 0) (i j r : Fin 5) :
    G i • ThetaForm z ω j r - G j • ThetaForm z ω i r + G r • ThetaForm z ω i j = 0 := by
  apply Subtype.ext
  rw [ThetaForm_cocycle_identity, heuler, zero_smul, Submodule.coe_zero, zero_add]
  have hdG' : ∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s) = 0 := by
    have := congrArg (ExteriorAlgebra.ι A) hdG
    simpa only [map_sum, map_smul, map_zero] using this
  rw [hdG', zero_mul]

/-- **(L4) Exterior Derivative of `f • Θ_{ij}`:**
If `df = ∑ s, fs s • dz_s` and `((6 - w_i - w_j) : A) * f + ∑ s, w_s z_s fs_s = 0`
(weighted homogeneity of degree `w_i + w_j - 6`), then
`d(f • Θ_{ij}(z, dz)) = fs j • Φ_i(z, dz) - fs i • Φ_j(z, dz)`. -/
theorem deRhamDiff_smul_ThetaForm (z : Fin 5 → A) (i j : Fin 5) (f : A) (fs : Fin 5 → A)
    (hdf : KaehlerDifferential.D K A f = ∑ s : Fin 5, fs s • KaehlerDifferential.D K A (z s))
    (heuler : ((6 - wt5 i - wt5 j : ℕ) : A) * f + ∑ s : Fin 5, (wt5 s : A) * z s * fs s = 0) :
    deRhamDiff K A 2 (f • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j) =
    fs j • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i -
      fs i • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) j := by
  let Dz : Fin 5 → KaehlerDifferential K A := fun s => KaehlerDifferential.D K A (z s)
  let η : Fin 5 → DeRhamAlg K A := fun s => ExteriorAlgebra.ι A (Dz s)
  -- Helper: `d(a • (η x * η y)) = ι(D a) * (η x * η y)`!
  have hd_term : ∀ (a : A) (x y : Fin 5),
      deRhamTotalDiff K A (a • (η x * η y)) = ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) * (η x * η y) := by
    intro a x y
    rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes]
    have hxy0 : deRhamTotalDiff K A (η x * η y) = 0 := by
      rw [deRhamTotalDiff_mul, deRhamTotalDiff_ι_D, deRhamTotalDiff_ι_D]
      simp
    rw [hxy0, mul_zero, add_zero]
  -- Compute `d(f • ThetaForm)` via `hd_term`:
  have hdiff : (deRhamDiff K A 2 (f • ThetaForm z Dz i j)).1 =
      (∑ s : Fin 5, fs s • η s) * (ThetaForm z Dz i j).1 +
      f • (∑ a : Fin 5, ∑ b : Fin 5,
        if a < b then
          (∑ m : Fin 5, ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) * (η a * η b)
        else 0) := by
    have hsum1 : (∑ s : Fin 5, fs s • η s) * (ThetaForm z Dz i j).1 =
        ∑ a : Fin 5, ∑ b : Fin 5,
          if a < b then
            (∑ s : Fin 5, fs s • η s) *
              ((∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) • (η a * η b))
          else 0 := by
      rw [ThetaForm, sumPairs_val]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rfl
      · simp
    change deRhamTotalDiff K A (f • (ThetaForm z Dz i j).1) = _
    rw [hsum1, ThetaForm, sumPairs_val, Finset.smul_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [smul_smul]
      change deRhamTotalDiff K A ((f * ∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) • (η a * η b)) = _
      rw [hd_term]
      have hD : KaehlerDifferential.D K A (f * ∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) =
          (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) • (∑ s : Fin 5, fs s • Dz s) +
          f • (∑ m : Fin 5, ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • Dz m) := by
        rw [Derivation.leibniz, add_comm, hdf, map_sum]
        congr 2
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_assoc, mul_comm (z m), ← mul_assoc, Derivation.leibniz]
        have hc0 : KaehlerDifferential.D K A ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) = 0 := by
          have : (wt5 m : A) * (eps5 ![m, i, j, a, b] : A) =
              algebraMap K A ((wt5 m : K) * (eps5 ![m, i, j, a, b] : K)) := by simp
          rw [this, Derivation.map_algebraMap]
        rw [hc0, smul_zero, add_zero]
      rw [hD, map_add, map_smul, map_smul, map_sum, map_sum, add_mul,
        Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      congr 1
      · congr 1; congr 1; refine Finset.sum_congr rfl fun s _ => map_smul _ _ _
      · congr 1; congr 1; refine Finset.sum_congr rfl fun m _ => map_smul _ _ _
    · simp
  -- Evaluate the 2nd term of `hdiff` as `((6 - wt5 i - wt5 j) * f) • vol3Form Dz i j`:
  have hdTheta : (∑ a : Fin 5, ∑ b : Fin 5,
        if a < b then
          (∑ m : Fin 5, ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) * (η a * η b)
        else 0) =
      (((6 - wt5 i - wt5 j : ℕ) : A) • vol3Form Dz i j).1 := by
    have hsplit : ∀ m a b : Fin 5,
        (((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) *
          (if a < b then η a * η b else 0) =
        (if m < a ∧ a < b then ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • (η m * η a * η b) else 0) +
        (if a < m ∧ m < b then (-((wt5 m : A) * (eps5 ![m, i, j, a, b] : A))) • (η a * η m * η b) else 0) +
        (if a < b ∧ b < m then ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • (η a * η b * η m) else 0) := by
      intro m a b
      by_cases hab : a < b
      · have hL : (if a < b then η a * η b else 0) = η a * η b := by split_ifs; rfl
        rw [hL, Algebra.smul_mul_assoc, ← mul_assoc]
        rcases lt_trichotomy m a with hma | rfl | ham
        · split_ifs with h0 h1 h2 <;> try (exfalso; omega)
          rw [add_zero, add_zero]
        · split_ifs with h0 h1 h2 <;> try (exfalso; omega)
          rw [add_zero, add_zero]
          change _ • ((ExteriorAlgebra.ι A (Dz m) * ExteriorAlgebra.ι A (Dz m)) * η b) = 0
          rw [ιA_sq, zero_mul, smul_zero]
        · rcases lt_trichotomy m b with hmb | rfl | hbm
          · split_ifs with h0 h1 h2 <;> try (exfalso; omega)
            rw [zero_add, add_zero]
            change _ • ((ExteriorAlgebra.ι A (Dz m) * ExteriorAlgebra.ι A (Dz a)) * η b) = _
            rw [ιA_anticomm (Dz m) (Dz a), neg_mul, smul_neg, neg_smul]
          · split_ifs with h0 h1 h2 <;> try (exfalso; omega)
            rw [add_zero, add_zero]
            change _ • ((ExteriorAlgebra.ι A (Dz m) * ExteriorAlgebra.ι A (Dz a)) * ExteriorAlgebra.ι A (Dz m)) = 0
            rw [ιA_anticomm (Dz m) (Dz a), neg_mul, mul_assoc, ιA_sq, mul_zero, neg_zero, smul_zero]
          · split_ifs with h0 h1 h2 <;> try (exfalso; omega)
            rw [zero_add, zero_add]
            change _ • ((ExteriorAlgebra.ι A (Dz m) * ExteriorAlgebra.ι A (Dz a)) * ExteriorAlgebra.ι A (Dz b)) = _
            rw [ιA_anticomm (Dz m) (Dz a), neg_mul, mul_assoc, ιA_anticomm (Dz m) (Dz b),
              mul_neg, neg_neg, ← mul_assoc]
      · split_ifs with h0 h1 h2 <;> try (exfalso; omega)
        simp only [mul_zero, add_zero]
    have hpre : (∑ a : Fin 5, ∑ b : Fin 5,
          if a < b then (∑ m : Fin 5, ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) * (η a * η b) else 0) =
        ∑ m : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
          (((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) * (if a < b then η a * η b else 0) := by
      have h1 : ∀ a b : Fin 5,
          (if a < b then (∑ m : Fin 5, ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) * (η a * η b) else 0) =
          ∑ m : Fin 5, (((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) * (if a < b then η a * η b else 0) := by
        intro a b; split_ifs
        · rw [Finset.sum_mul]
        · simp
      simp_rw [h1]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hpre]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hS2 : (∑ m : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
          if a < m ∧ m < b then (-((wt5 m : A) * (eps5 ![m, i, j, a, b] : A))) • (η a * η m * η b) else 0) =
        ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
          if p < q ∧ q < r then (-((wt5 q : A) * (eps5 ![q, i, j, p, r] : A))) • (η p * η q * η r) else 0 := by
      rw [Finset.sum_comm]
    have hS3 : (∑ m : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
          if a < b ∧ b < m then ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • (η a * η b * η m) else 0) =
        ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
          if p < q ∧ q < r then ((wt5 r : A) * (eps5 ![r, i, j, p, q] : A)) • (η p * η q * η r) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_comm]
    rw [hS2, hS3, vol3Form, ← sumTriples_smul, sumTriples_val]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [← add_smul, ← add_smul]
      congr 1
      rw [eps5_shift_2 i j p q r, eps5_shift_3 i j p q r, eps5_shift_4 i j p q r]
      by_cases hne : eps5 ![i, j, p, q, r] = 0
      · simp [hne]
      · have hs := sum_wt5_of_eps5_ne_zero hne
        rw [Fin.sum_univ_five] at hs
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hs
        have hi := wt5_le_two i; have hj := wt5_le_two j
        have hnat : wt5 p + wt5 q + wt5 r = 6 - wt5 i - wt5 j := by omega
        have hcast : (wt5 p : A) + (wt5 q : A) + (wt5 r : A) = ((6 - wt5 i - wt5 j : ℕ) : A) := by
          rw [← hnat]; push_cast; ring
        simp only [Int.cast_neg]
        linear_combination (eps5 ![i, j, p, q, r] : A) * hcast
    · simp
  -- Combine `hdiff`, `hdTheta`, `wedge1_mul_sumPairs`, and `eps5_plucker6`:
  apply Subtype.ext
  rw [hdiff, hdTheta]
  change (∑ s : Fin 5, fs s • ExteriorAlgebra.ι A (Dz s)) * (ThetaForm z Dz i j).1 +
      (f • (((6 - wt5 i - wt5 j : ℕ) : A) • vol3Form Dz i j)).1 =
    (fs j • PhiForm z Dz i - fs i • PhiForm z Dz j).1
  unfold ThetaForm vol3Form PhiForm
  rw [wedge1_mul_sumPairs, ← sumTriples_smul, ← sumTriples_smul, ← Submodule.coe_add, ← sumTriples_add,
    ← sumTriples_smul, ← sumTriples_smul, ← sumTriples_sub]
  refine congrArg Subtype.val (sumTriples_congr Dz fun p q r _ _ => ?_)
  have h1 : fs p * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, q, r] : A)) -
      fs q * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, p, r] : A)) +
      fs r * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, p, q] : A)) =
      ∑ m : Fin 5, (wt5 m : A) * z m *
        (fs j * (eps5 ![m, i, p, q, r] : A) - fs i * (eps5 ![m, j, p, q, r] : A) +
          fs m * (eps5 ![i, j, p, q, r] : A)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hp := eps5_plucker6 fs m i j p q r
    linear_combination -(wt5 m : A) * z m * hp
  rw [h1]
  have h2 : (∑ m : Fin 5, (wt5 m : A) * z m *
        (fs j * (eps5 ![m, i, p, q, r] : A) - fs i * (eps5 ![m, j, p, q, r] : A) +
          fs m * (eps5 ![i, j, p, q, r] : A))) =
      fs j * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) -
      fs i * (∑ m, (wt5 m : A) * z m * (eps5 ![m, j, p, q, r] : A)) +
      (∑ m, (wt5 m : A) * z m * fs m) * (eps5 ![i, j, p, q, r] : A) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [h2]
  linear_combination (eps5 ![i, j, p, q, r] : A) * heuler

/-- **(L5) Vanishing of `Ω⁴` from 3 Generators:**
If `Ω¹_{A/K}` is generated over `A` by 3 elements, then `Ω⁴_{A/K} = 0`. -/
theorem deRhamModule_four_eq_zero_of_three_gens (e : Fin 3 → KaehlerDifferential K A)
    (hspan : Submodule.span A (Set.range e) = ⊤) (α : deRhamModule K A 4) : α = 0 := by
  apply Subtype.ext
  change α.1 = 0
  have hmem : α.1 ∈ Submodule.span A (Set.range (ExteriorAlgebra.ιMulti A 4)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact α.2
  refine Submodule.span_induction (p := fun x _ => x = 0) ?_ rfl ?_ ?_ hmem
  · rintro _ ⟨v, rfl⟩
    -- Express each `v k` as `∑ j : Fin 3, c k j • e j` using `hspan`:
    have hv : ∀ k : Fin 4, ∃ c : Fin 3 → A, v k = ∑ j : Fin 3, c j • e j := by
      intro k
      have hk : v k ∈ Submodule.span A (Set.range e) := by rw [hspan]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hk
      obtain ⟨c, hc⟩ := hk
      exact ⟨c, hc.symm⟩
    choose c hc using hv
    have hv_eq : v = fun k => ∑ j : Fin 3, c k j • e j := funext hc
    rw [hv_eq]
    -- Expand `ιMulti A 4` via `MultilinearMap.map_sum_finset`:
    have hexp : ExteriorAlgebra.ιMulti A 4 (fun k => ∑ j : Fin 3, c k j • e j) =
        ∑ f : Fin 4 → Fin 3, (∏ k : Fin 4, c k (f k)) •
          ExteriorAlgebra.ιMulti A 4 (fun k => e (f k)) := by
      have h1 := ((ExteriorAlgebra.ιMulti A 4).toMultilinearMap).map_sum_finset
        (g := fun k (j : Fin 3) => c k j • e j) (A := fun _ : Fin 4 => (Finset.univ : Finset (Fin 3)))
      have hpi : Fintype.piFinset (fun _ : Fin 4 => (Finset.univ : Finset (Fin 3))) = Finset.univ := by
        ext f; simp
      rw [hpi] at h1
      change ((ExteriorAlgebra.ιMulti A 4).toMultilinearMap) (fun k => ∑ j ∈ Finset.univ, c k j • e j) = _
      rw [h1]
      refine Finset.sum_congr rfl fun f _ => ?_
      exact (ExteriorAlgebra.ιMulti A 4).map_smul_univ (fun k => c k (f k)) (fun k => e (f k))
    rw [hexp]
    refine Finset.sum_eq_zero fun f _ => ?_
    -- By pigeonhole `4 > 3`, `∃ a ≠ b` with `f a = f b`, so `ιMulti A 4 (e ∘ f) = 0`!
    have hnotinj : ¬ Function.Injective f := fun hinj => by
      have := Fintype.card_le_of_injective f hinj
      simp at this
    obtain ⟨a, b, hab, hne⟩ : ∃ a b : Fin 4, f a = f b ∧ a ≠ b := by
      by_contra hall; push Not at hall
      exact hnotinj fun a b h => hall a b h
    have hz : ExteriorAlgebra.ιMulti A 4 (fun k => e (f k)) = 0 :=
      (ExteriorAlgebra.ιMulti A 4).map_eq_zero_of_eq _ (by simp [hab]) hne
    rw [hz, smul_zero]
  · intro x y _ _ hx hy; rw [hx, hy, add_zero]
  · intro a x _ hx; rw [hx, smul_zero]

end ExtForms

end WeightedExt5

/-! ## Part 2: Smooth Weighted CY3 `T_H` & Carlson–Griffiths Čech–de Rham 3-Cocycle -/

section GeneralCY3

open FptNormContactMap

/-! ### 2A: Polynomial Helpers (Homogeneous Partial Derivatives, Euler Identity, Chain Rule) -/

section PolyHelpers

private theorem mv_pderiv_isHomogeneous {K : Type*} [CommRing K] {p : MvPolynomial (Fin 4) K} {n : ℕ}
    (hp : p.IsHomogeneous n) (j : Fin 4) : (MvPolynomial.pderiv j p).IsHomogeneous (n - 1) := by
  intro m hm
  have hne : (MvPolynomial.pderiv j p).coeff m ≠ 0 := hm
  rw [MvPolynomial.coeff_pderiv] at hne
  have hpne : p.coeff (m + Finsupp.single j 1) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have hdeg := hp hpne
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.add_apply, Finsupp.single_apply] at hdeg ⊢
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq] at hdeg
  simp only [Finset.mem_univ, ↓reduceIte] at hdeg
  omega

private theorem mv_euler {K : Type*} [CommRing K] {p : MvPolynomial (Fin 4) K} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j p = (n : K) • p := by
  ext m
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  have hterm : ∀ j : Fin 4,
      (MvPolynomial.X j * MvPolynomial.pderiv j p).coeff m = (m j : K) * p.coeff m := by
    intro j
    rw [MvPolynomial.coeff_X_mul']
    by_cases h0 : m j = 0
    · have hnot : ¬ (Finsupp.single j 1 ≤ m) := by
        intro hle
        have := hle j
        simp only [Finsupp.single_eq_same] at this
        omega
      simp [h0]
    · have hmem : j ∈ m.support := Finsupp.mem_support_iff.mpr h0
      have hle : Finsupp.single j 1 ≤ m := by
        intro k
        by_cases hjk : k = j
        · subst hjk; simp only [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hjk]
      simp only [hmem, ↓reduceIte, MvPolynomial.coeff_pderiv]
      have hadd : m - Finsupp.single j 1 + Finsupp.single j 1 = m := tsub_add_cancel_of_le hle
      have hval : ((m - Finsupp.single j 1 : Fin 4 →₀ ℕ) j) + 1 = m j := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      have hvalK : (((m - Finsupp.single j 1 : Fin 4 →₀ ℕ) j : K) + 1) = (m j : K) := by
        rw [← Nat.cast_add_one]; exact congrArg Nat.cast hval
      rw [hadd, hvalK, mul_comm]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hpc : p.coeff m = 0
  · rw [hpc, mul_zero, mul_zero]
  · have hdeg := hp hpc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hcast : (∑ j : Fin 4, (m j : K)) = (n : K) := by
      rw [← Nat.cast_sum, hdeg]
    rw [hcast]

private theorem kaehler_D_pow {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (a : A) (n : ℕ) :
    KaehlerDifferential.D K A (a ^ n) = ((n : A) * a ^ (n - 1)) • KaehlerDifferential.D K A a := by
  induction n with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, ih, smul_smul]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [← add_smul]
      congr 1
      rw [pow_succ]
      ring

private theorem kaehler_D_aeval {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (y : Fin 4 → A) (p : MvPolynomial (Fin 4) K) :
    KaehlerDifferential.D K A (MvPolynomial.aeval y p) =
      ∑ j : Fin 4, MvPolynomial.aeval y (MvPolynomial.pderiv j p) • KaehlerDifferential.D K A (y j) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, Derivation.map_algebraMap, MvPolynomial.pderiv_C,
      map_zero, zero_smul, Finset.sum_const_zero]
  | add u v hu hv =>
    simp only [map_add, hu, hv, add_smul, Finset.sum_add_distrib]
  | mul_X u i ih =>
    have hterm : ∀ j : Fin 4,
        MvPolynomial.aeval y (MvPolynomial.pderiv j (u * MvPolynomial.X i)) • KaehlerDifferential.D K A (y j) =
        (y i * MvPolynomial.aeval y (MvPolynomial.pderiv j u)) • KaehlerDifferential.D K A (y j) +
        (if j = i then MvPolynomial.aeval y u • KaehlerDifferential.D K A (y i) else 0) := by
      intro j
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
      by_cases hij : j = i
      · subst hij
        simp only [Pi.single_eq_same, mul_one, map_add, map_mul, MvPolynomial.aeval_X,
          add_smul, ↓reduceIte]
        abel
      · have hji : i ≠ j := Ne.symm hij
        simp only [Pi.single_eq_of_ne hji, mul_zero, zero_add, map_mul, MvPolynomial.aeval_X,
          hij, ↓reduceIte, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hite : ∑ j : Fin 4,
        (if j = i then MvPolynomial.aeval y u • KaehlerDifferential.D K A (y i) else 0) =
        MvPolynomial.aeval y u • KaehlerDifferential.D K A (y i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hite, map_mul, MvPolynomial.aeval_X, Derivation.leibniz, ih, Finset.smul_sum]
    simp_rw [smul_smul]
    abel

end PolyHelpers

/-! ### 2B: Weighted Coordinates, Jacobian Partials & Euler Identities in `CyclicGradRing K H` -/

section WeightedRingData

variable {K : Type} [CommRing K]
variable (H : MvPolynomial (Fin 4) K)

/-- The 5 weighted homogeneous coordinates `(x₀, x₁, x₂, x₃, u)` in `CyclicGradRing K H`. -/
def Z_hom : Fin 5 → CyclicGradRing K H :=
  ![CyclicGradRing.ofBase (MvPolynomial.X 0),
    CyclicGradRing.ofBase (MvPolynomial.X 1),
    CyclicGradRing.ofBase (MvPolynomial.X 2),
    CyclicGradRing.ofBase (MvPolynomial.X 3),
    CyclicGradRing.uGen]

lemma Z_hom_castSucc (k : Fin 4) : Z_hom H k.castSucc = CyclicGradRing.ofBase (MvPolynomial.X k) := by
  fin_cases k <;> rfl

lemma Z_hom_last : Z_hom H 4 = CyclicGradRing.uGen := rfl

lemma Z_hom_mem (s : Fin 5) : Z_hom H s ∈ CyclicGradRing.grade K H (wt5 s) := by
  fin_cases s
  · exact ⟨MvPolynomial.isHomogeneous_X K 0,
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨MvPolynomial.isHomogeneous_X K 1,
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨MvPolynomial.isHomogeneous_X K 2,
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨MvPolynomial.isHomogeneous_X K 3,
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · refine ⟨by simp [Z_hom, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · change (if 2 ≤ 2 then (1 : MvPolynomial (Fin 4) K).IsHomogeneous (2 - 2) else _)
      simp only [le_refl, ↓reduceIte, tsub_self]
      simpa using MvPolynomial.isHomogeneous_C (Fin 4) (1 : K)
    · simp [Z_hom, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero]

lemma Z_hom_mem_one (k : Fin 4) : Z_hom H k.castSucc ∈ CyclicGradRing.grade K H 1 := by
  have hwk : wt5 k.castSucc = 1 := by fin_cases k <;> decide
  exact hwk ▸ Z_hom_mem H k.castSucc

/-- The 5 Jacobian partial derivatives `(∂₀H, ∂₁H, ∂₂H, ∂₃H, 3u²)` of `u³ + H = 0`. -/
def G_hom : Fin 5 → CyclicGradRing K H :=
  ![CyclicGradRing.ofBase (MvPolynomial.pderiv 0 H),
    CyclicGradRing.ofBase (MvPolynomial.pderiv 1 H),
    CyclicGradRing.ofBase (MvPolynomial.pderiv 2 H),
    CyclicGradRing.ofBase (MvPolynomial.pderiv 3 H),
    (3 : K) • (CyclicGradRing.uGen ^ 2)]

lemma G_hom_castSucc (k : Fin 4) : G_hom H k.castSucc = CyclicGradRing.ofBase (MvPolynomial.pderiv k H) := by
  fin_cases k <;> rfl

lemma G_hom_last : G_hom H 4 = (3 : K) • (CyclicGradRing.uGen ^ 2) := rfl

lemma G_hom_mem {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (i : Fin 5) :
    G_hom H i ∈ CyclicGradRing.grade K H (6 - wt5 i) := by
  fin_cases i
  · exact ⟨mv_pderiv_isHomogeneous hH 0,
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨mv_pderiv_isHomogeneous hH 1,
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨mv_pderiv_isHomogeneous hH 2,
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨mv_pderiv_isHomogeneous hH 3,
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · refine ⟨by simp [G_hom, CyclicGradRing.uGen, pow_two, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · simp [G_hom, CyclicGradRing.uGen, pow_two, MvPolynomial.isHomogeneous_zero]
    · have h1 : ((3 : K) • (CyclicGradRing.uGen (K := K) (H := H)) ^ 2).p2 = MvPolynomial.C (3 : K) := by
        simp [CyclicGradRing.uGen, pow_two, MvPolynomial.C_eq_smul_one]
      change (if 4 ≤ 4 then ((3 : K) • (CyclicGradRing.uGen (K := K) (H := H)) ^ 2).p2.IsHomogeneous (4 - 4) else _)
      simp only [le_refl, ↓reduceIte, tsub_self, h1]
      exact MvPolynomial.isHomogeneous_C (Fin 4) (3 : K)

/-- Weighted Euler identity `∑_s w_s z_s G_s = 0` in `CyclicGradRing K H`. -/
theorem euler_G_hom {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
    ∑ s : Fin 5, ((wt5 s : ℕ) : K) • (Z_hom H s * G_hom H s) = 0 := by
  rw [Fin.sum_univ_five]
  have hbase : ∑ j : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X j) *
      CyclicGradRing.ofBase (MvPolynomial.pderiv j H) = (6 : K) • CyclicGradRing.ofBase H := by
    have h1 := congrArg (CyclicGradRing.ofBase (H := H)) (mv_euler hH)
    rw [map_sum] at h1
    simp only [map_mul] at h1
    rw [h1]
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase]
  have hu : ((2 : ℕ) : K) • (CyclicGradRing.uGen (K := K) (H := H) *
      ((3 : K) • CyclicGradRing.uGen ^ 2)) = -((6 : K) • CyclicGradRing.ofBase H) := by
    rw [mul_smul_comm, smul_smul, ← pow_succ', CyclicGradRing.uGen_cube, smul_neg]
    norm_num
  change ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 0) * CyclicGradRing.ofBase (MvPolynomial.pderiv 0 H)) +
      ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 1) * CyclicGradRing.ofBase (MvPolynomial.pderiv 1 H)) +
      ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 2) * CyclicGradRing.ofBase (MvPolynomial.pderiv 2 H)) +
      ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 3) * CyclicGradRing.ofBase (MvPolynomial.pderiv 3 H)) +
      ((2 : ℕ) : K) • (CyclicGradRing.uGen * ((3 : K) • CyclicGradRing.uGen ^ 2)) = 0
  simp only [Nat.cast_one, one_smul]
  rw [Fin.sum_univ_four] at hbase
  rw [hbase, hu, add_neg_cancel]

/-- Degree-6 weighted numerator `R = P₄ · u` associated to a degree-4 polynomial `P₄ ∈ K[x₀..x₃]`. -/
def R_hom (P4 : MvPolynomial (Fin 4) K) : CyclicGradRing K H :=
  CyclicGradRing.ofBase P4 * CyclicGradRing.uGen

lemma R_hom_mem {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4) :
    R_hom H P4 ∈ CyclicGradRing.grade K H 6 := by
  refine ⟨by simp [R_hom, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
  · simp only [show (2 : ℕ) ≤ 6 by decide, ↓reduceIte]
    simpa [R_hom, CyclicGradRing.ofBase, CyclicGradRing.uGen] using hP4
  · simp [R_hom, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero]

/-- Partial derivatives `∂_s R` of `R = P₄ · u` (`s ∈ Fin 5`, degree `6 - wt5 s`). -/
def R_deriv (P4 : MvPolynomial (Fin 4) K) : Fin 5 → CyclicGradRing K H :=
  ![CyclicGradRing.ofBase (MvPolynomial.pderiv 0 P4) * CyclicGradRing.uGen,
    CyclicGradRing.ofBase (MvPolynomial.pderiv 1 P4) * CyclicGradRing.uGen,
    CyclicGradRing.ofBase (MvPolynomial.pderiv 2 P4) * CyclicGradRing.uGen,
    CyclicGradRing.ofBase (MvPolynomial.pderiv 3 P4) * CyclicGradRing.uGen,
    CyclicGradRing.ofBase P4]

lemma R_deriv_castSucc (P4 : MvPolynomial (Fin 4) K) (k : Fin 4) :
    R_deriv H P4 k.castSucc = CyclicGradRing.ofBase (MvPolynomial.pderiv k P4) * CyclicGradRing.uGen := by
  fin_cases k <;> rfl

lemma R_deriv_last (P4 : MvPolynomial (Fin 4) K) :
    R_deriv H P4 4 = CyclicGradRing.ofBase P4 := rfl

lemma R_deriv_mem {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4) (s : Fin 5) :
    R_deriv H P4 s ∈ CyclicGradRing.grade K H (6 - wt5 s) := by
  fin_cases s
  · refine ⟨by simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · change (if 2 ≤ 5 then (CyclicGradRing.ofBase (H := H) (MvPolynomial.pderiv 0 P4) * CyclicGradRing.uGen).p1.IsHomogeneous (5 - 2) else _)
      simp only [show (2 : ℕ) ≤ 5 by decide, ↓reduceIte]
      simpa [CyclicGradRing.ofBase, CyclicGradRing.uGen] using mv_pderiv_isHomogeneous hP4 0
    · simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero]
  · refine ⟨by simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · change (if 2 ≤ 5 then (CyclicGradRing.ofBase (H := H) (MvPolynomial.pderiv 1 P4) * CyclicGradRing.uGen).p1.IsHomogeneous (5 - 2) else _)
      simp only [show (2 : ℕ) ≤ 5 by decide, ↓reduceIte]
      simpa [CyclicGradRing.ofBase, CyclicGradRing.uGen] using mv_pderiv_isHomogeneous hP4 1
    · simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero]
  · refine ⟨by simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · change (if 2 ≤ 5 then (CyclicGradRing.ofBase (H := H) (MvPolynomial.pderiv 2 P4) * CyclicGradRing.uGen).p1.IsHomogeneous (5 - 2) else _)
      simp only [show (2 : ℕ) ≤ 5 by decide, ↓reduceIte]
      simpa [CyclicGradRing.ofBase, CyclicGradRing.uGen] using mv_pderiv_isHomogeneous hP4 2
    · simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero]
  · refine ⟨by simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · change (if 2 ≤ 5 then (CyclicGradRing.ofBase (H := H) (MvPolynomial.pderiv 3 P4) * CyclicGradRing.uGen).p1.IsHomogeneous (5 - 2) else _)
      simp only [show (2 : ℕ) ≤ 5 by decide, ↓reduceIte]
      simpa [CyclicGradRing.ofBase, CyclicGradRing.uGen] using mv_pderiv_isHomogeneous hP4 3
    · simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero]
  · exact ⟨hP4, by simp [R_deriv, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [R_deriv, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩

theorem euler_R_hom {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4) :
    ∑ s : Fin 5, ((wt5 s : ℕ) : K) • (Z_hom H s * R_deriv H P4 s) = (6 : K) • R_hom H P4 := by
  rw [Fin.sum_univ_five]
  have hbase : ∑ j : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X j) *
      (CyclicGradRing.ofBase (MvPolynomial.pderiv j P4) * CyclicGradRing.uGen) =
      (4 : K) • R_hom H P4 := by
    have h1 := congrArg (fun p => CyclicGradRing.ofBase (H := H) p * CyclicGradRing.uGen) (mv_euler hP4)
    rw [map_sum, Finset.sum_mul] at h1
    have h2 : ∑ j : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X j * MvPolynomial.pderiv j P4) * CyclicGradRing.uGen =
        ∑ j : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X j) *
          (CyclicGradRing.ofBase (MvPolynomial.pderiv j P4) * CyclicGradRing.uGen) :=
      Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
    rw [← h2, h1, R_hom]
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, CyclicGradRing.uGen]
  change ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 0) * (CyclicGradRing.ofBase (MvPolynomial.pderiv 0 P4) * CyclicGradRing.uGen)) +
      ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 1) * (CyclicGradRing.ofBase (MvPolynomial.pderiv 1 P4) * CyclicGradRing.uGen)) +
      ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 2) * (CyclicGradRing.ofBase (MvPolynomial.pderiv 2 P4) * CyclicGradRing.uGen)) +
      ((1 : ℕ) : K) • (CyclicGradRing.ofBase (MvPolynomial.X 3) * (CyclicGradRing.ofBase (MvPolynomial.pderiv 3 P4) * CyclicGradRing.uGen)) +
      ((2 : ℕ) : K) • (CyclicGradRing.uGen * CyclicGradRing.ofBase P4) = (6 : K) • R_hom H P4
  simp only [Nat.cast_one, one_smul]
  rw [Fin.sum_univ_four] at hbase
  rw [hbase, mul_comm CyclicGradRing.uGen, ← R_hom, ← add_smul]
  norm_num

/-- Second partial derivatives `∂_s G_i` (`i, s ∈ Fin 5`, degree `6 - wt5 i - wt5 s`). -/
def G_deriv (i s : Fin 5) : CyclicGradRing K H :=
  if hi : i.val < 4 then
    if hs : s.val < 4 then
      CyclicGradRing.ofBase (MvPolynomial.pderiv ⟨s.val, hs⟩ (MvPolynomial.pderiv ⟨i.val, hi⟩ H))
    else 0
  else
    if s = 4 then (6 : K) • CyclicGradRing.uGen else 0

theorem G_deriv_symm (i s : Fin 5) : G_deriv H i s = G_deriv H s i := by
  unfold G_deriv
  by_cases hi : i.val < 4 <;> by_cases hs : s.val < 4
  · simp only [hi, hs, ↓reduceDIte]
    exact congrArg CyclicGradRing.ofBase (MvPolynomial.pderiv_comm _ _ H)
  · have hs4 : s = 4 := Fin.ext (by omega)
    have hi4 : i ≠ 4 := fun h => by subst h; omega
    simp [hi, hs, hi4]
  · have hi4 : i = 4 := Fin.ext (by omega)
    have hs4 : s ≠ 4 := fun h => by subst h; omega
    simp [hi, hs, hs4]
  · have hi4 : i = 4 := Fin.ext (by omega)
    have hs4 : s = 4 := Fin.ext (by omega)
    simp [hi4, hs4]

lemma G_deriv_mem {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (i s : Fin 5) :
    G_deriv H i s ∈ CyclicGradRing.grade K H (6 - wt5 i - wt5 s) := by
  unfold G_deriv
  by_cases hi : i.val < 4
  · by_cases hs : s.val < 4
    · simp only [hi, hs, ↓reduceDIte]
      have hwi : wt5 i = 1 := by revert hi; fin_cases i <;> decide
      have hws : wt5 s = 1 := by revert hs; fin_cases s <;> decide
      rw [hwi, hws]
      exact ⟨mv_pderiv_isHomogeneous (mv_pderiv_isHomogeneous hH ⟨i.val, hi⟩) ⟨s.val, hs⟩,
        by simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
    · simp only [hi, hs, ↓reduceDIte]; exact zero_mem _
  · by_cases hs4 : s = 4
    · subst hs4
      have hi4 : i = 4 := Fin.ext (by omega)
      subst hi4
      simp only [hi, ↓reduceDIte, ↓reduceIte]
      have hdeg : 6 - wt5 (4 : Fin 5) - wt5 (4 : Fin 5) = 2 := by decide
      rw [hdeg]
      exact (CyclicGradRing.grade K H 2).smul_mem (6 : K) (Z_hom_mem H 4)
    · simp only [hi, hs4, ↓reduceDIte, ↓reduceIte]; exact zero_mem _

theorem euler_G_deriv {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (i : Fin 5) :
    ∑ s : Fin 5, ((wt5 s : ℕ) : K) • (Z_hom H s * G_deriv H i s) =
      ((6 - wt5 i : ℕ) : K) • G_hom H i := by
  by_cases hi : i.val < 4
  · let i' : Fin 4 := ⟨i.val, hi⟩
    have hi_eq : i = i'.castSucc := Fin.ext rfl
    have hwi : wt5 i = 1 := by revert hi; fin_cases i <;> decide
    rw [Fin.sum_univ_five, hwi]
    have hbase := congrArg (CyclicGradRing.ofBase (H := H)) (mv_euler (mv_pderiv_isHomogeneous hH i'))
    rw [map_sum, Fin.sum_univ_four] at hbase
    simp only [map_mul] at hbase
    have h4 : G_deriv H i 4 = 0 := by simp [G_deriv, hi]
    have hcs : ∀ k : Fin 4, G_deriv H i k.castSucc =
        CyclicGradRing.ofBase (MvPolynomial.pderiv k (MvPolynomial.pderiv i' H)) := fun k => by
      simp [G_deriv, hi, k.isLt, i']
    have hG : G_hom H i = CyclicGradRing.ofBase (MvPolynomial.pderiv i' H) := by
      rw [hi_eq, G_hom_castSucc]
    rw [hG, h4, mul_zero, smul_zero, add_zero]
    change ((1 : ℕ) : K) • (Z_hom H (0 : Fin 4).castSucc * G_deriv H i (0 : Fin 4).castSucc) +
        ((1 : ℕ) : K) • (Z_hom H (1 : Fin 4).castSucc * G_deriv H i (1 : Fin 4).castSucc) +
        ((1 : ℕ) : K) • (Z_hom H (2 : Fin 4).castSucc * G_deriv H i (2 : Fin 4).castSucc) +
        ((1 : ℕ) : K) • (Z_hom H (3 : Fin 4).castSucc * G_deriv H i (3 : Fin 4).castSucc) = _
    simp only [Nat.cast_one, one_smul, Z_hom_castSucc, hcs]
    rw [hbase]
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase]
  · have hi4 : i = 4 := Fin.ext (by omega)
    subst hi4
    rw [Fin.sum_univ_five]
    have h0 : G_deriv H 4 0 = 0 := by simp [G_deriv]
    have h1 : G_deriv H 4 1 = 0 := by simp [G_deriv]
    have h2 : G_deriv H 4 2 = 0 := by simp [G_deriv]
    have h3 : G_deriv H 4 3 = 0 := by simp [G_deriv]
    have h4 : G_deriv H 4 4 = (6 : K) • CyclicGradRing.uGen := by simp [G_deriv]
    rw [h0, h1, h2, h3, h4]
    simp only [mul_zero, smul_zero, zero_add, G_hom_last, Z_hom_last, mul_smul_comm, smul_smul, ← sq]
    have hw4 : wt5 (4 : Fin 5) = 2 := by decide
    rw [hw4]
    norm_num

end WeightedRingData

/-! ### 2C: Smooth CY3 `T_H = Proj (CyclicGradRing.grade K H)`, 16-Open Cover & Local Coordinates -/

section SmoothThreefold

variable {K : Type} [CommRing K]
variable {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)

/-- Ring isomorphism `K ≃+* (CyclicGradRing.grade K H 0)`. -/
def gradZeroEquiv {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    K ≃+* CyclicGradRing.grade K H 0 := by
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  exact
    { toFun := fun c => ⟨CyclicGradRing.ofBase (MvPolynomial.C c), by
        refine ⟨MvPolynomial.isHomogeneous_C (Fin 4) c, ?_, ?_⟩
        · change (if 2 ≤ 0 then _ else (0 : MvPolynomial (Fin 4) K) = 0); simp
        · change (if 4 ≤ 0 then _ else (0 : MvPolynomial (Fin 4) K) = 0); simp⟩
      invFun := fun x => x.1.p0.coeff 0
      left_inv := fun c => by simp [CyclicGradRing.ofBase, MvPolynomial.coeff_C]
      right_inv := fun x => by
        apply Subtype.ext; apply CyclicGradRing.ext
        · ext m
          by_cases hm : m = 0
          · subst hm; simp [CyclicGradRing.ofBase, MvPolynomial.coeff_C]
          · have hne0 : (0 : Fin 4 →₀ ℕ) ≠ m := Ne.symm hm
            change (MvPolynomial.C (x.1.p0.coeff 0)).coeff m = x.1.p0.coeff m
            rw [MvPolynomial.coeff_C]; simp only [hne0, ↓reduceIte]
            symm; by_contra hne
            have hdeg := x.2.1 hne
            rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
            simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
            exact hm (Finsupp.ext fun i => if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
        · have hp1 := x.2.2.1
          simp only [Nat.not_le.mpr (by omega : 0 < 2), ↓reduceIte] at hp1
          exact hp1.symm
        · have hp2 := x.2.2.2
          simp only [Nat.not_le.mpr (by omega : 0 < 4), ↓reduceIte] at hp2
          exact hp2.symm
      map_mul' := fun c d => Subtype.ext (by
        apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, CyclicGradRing.mul_p0,
          CyclicGradRing.mul_p1, CyclicGradRing.mul_p2])
      map_add' := fun c d => Subtype.ext (by
        apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase]) }

/-- Weighted-projective CY3 threefold `T_H = Proj (CyclicGradRing.grade K H)` over `Spec K`. -/
abbrev THScheme {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) : Scheme.{0} :=
  @Proj _ _ _ _ _ (CyclicGradRing.grade K H) (CyclicGradRing.gradedRing hH)

/-- Structure morphism `sTH : T_H ⟶ Spec K` (definitionally equal to `FptNormContactMap.sTK`
when `H = genericH`). -/
def sTH {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
    THScheme hH ⟶ Spec (CommRingCat.of K) :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  Proj.toSpecZero (CyclicGradRing.grade K H) ≫
    Spec.map (CommRingCat.ofHom (gradZeroEquiv hH).toRingHom)

/-- Index equivalence `Fin 16 ≃ { p : Fin 5 × Fin 4 // p.1.val ≠ p.2.val }`. -/
def idx16Equiv : Fin 16 ≃ { p : Fin 5 × Fin 4 // p.1.val ≠ p.2.val } :=
  (Equiv.cast (by
    have hc : Fintype.card { p : Fin 5 × Fin 4 // p.1.val ≠ p.2.val } = 16 := by decide
    rw [hc])).trans (Fintype.equivFin { p : Fin 5 × Fin 4 // p.1.val ≠ p.2.val }).symm

/-- First index `i ∈ Fin 5` (which Jacobian partial `G_i` is inverted) for `α : Fin 16`. -/
def idxI (α : Fin 16) : Fin 5 := (idx16Equiv α).1.1

/-- Second index `k ∈ Fin 4` (which coordinate `x_k` is inverted) for `α : Fin 16`. -/
def idxK (α : Fin 16) : Fin 4 := (idx16Equiv α).1.2

lemma idxI_ne_idxK (α : Fin 16) : (idxI α).val ≠ (idxK α).val := (idx16Equiv α).2

lemma idxI_ne_idxK_castSucc (α : Fin 16) : idxI α ≠ (idxK α).castSucc := fun h =>
  idxI_ne_idxK α (congrArg Fin.val h)

/-- Homogeneous degree of `G_i * x_k`: `7 - wt5 i` (`6` for `i < 4`, `5` for `i = 4`). -/
def gkDeg (i : Fin 5) : ℕ := (6 - wt5 i) + 1

lemma gkDeg_pos (i : Fin 5) : 0 < gkDeg i := by fin_cases i <;> decide

lemma gk_mem (hH : H.IsHomogeneous 6) (i : Fin 5) (k : Fin 4) :
    G_hom H i * Z_hom H k.castSucc ∈ CyclicGradRing.grade K H (gkDeg i) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  exact SetLike.mul_mem_graded (G_hom_mem hH i) (Z_hom_mem_one H k)

private theorem irrelevant_le_of_X_and_u_gen {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K}
    (hH : H.IsHomogeneous 6) (I : Ideal (CyclicGradRing K H))
    (hX : ∀ k : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X k) ∈ I)
    (hu : CyclicGradRing.uGen ∈ I) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).toIdeal ≤ I := by
  classical
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hbase : ∀ {d : ℕ} (hd : 0 < d) (p : MvPolynomial (Fin 4) K), p.IsHomogeneous d →
      CyclicGradRing.ofBase (H := H) p ∈ I := by
    intro d hd p hp
    rw [p.as_sum, map_sum]
    refine Ideal.sum_mem I fun m hm => ?_
    have hm_deg := hp (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum] at hm_deg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hm_deg
    have hne : m ≠ 0 := fun h0 => by rw [h0] at hm_deg; simp at hm_deg; omega
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, m j ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
    have hadd : m - Finsupp.single j 1 + Finsupp.single j 1 = m := by
      ext l; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hjl : j = l
      · subst hjl; simp only [↓reduceIte]; omega
      · simp only [hjl, ↓reduceIte, tsub_zero, add_zero]
    have hsplit : MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.monomial (m - Finsupp.single j 1) (p.coeff m) * MvPolynomial.X j := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
    rw [hsplit, map_mul]
    exact Ideal.mul_mem_left I _ (hX j)
  intro x hx
  have h0 : (DirectSum.decompose (CyclicGradRing.grade K H) x 0 : CyclicGradRing K H) = 0 := by
    have := (HomogeneousIdeal.mem_irrelevant_iff (CyclicGradRing.grade K H) x).mp hx
    simpa [GradedRing.proj_apply] using this
  have hx_sum : x = ∑ d ∈ (DirectSum.decompose (CyclicGradRing.grade K H) x).support,
      (DirectSum.decompose (CyclicGradRing.grade K H) x d : CyclicGradRing K H) :=
    (DirectSum.sum_support_decompose (CyclicGradRing.grade K H) x).symm
  rw [hx_sum]
  refine Ideal.sum_mem I fun d hd => ?_
  have hd_pos : 0 < d := by
    by_contra h0'; have hd0 : d = 0 := by omega
    subst hd0
    exact (DFinsupp.mem_support_iff.mp hd) (Subtype.ext h0)
  let y : CyclicGradRing K H := (DirectSum.decompose (CyclicGradRing.grade K H) x d : CyclicGradRing K H)
  have hy_mem : y ∈ CyclicGradRing.grade K H d := (DirectSum.decompose (CyclicGradRing.grade K H) x d).2
  have hy_decomp : y = CyclicGradRing.ofBase y.p0 +
      CyclicGradRing.ofBase y.p1 * CyclicGradRing.uGen +
      CyclicGradRing.ofBase y.p2 * CyclicGradRing.uGen ^ 2 := by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, CyclicGradRing.uGen, pow_two,
      CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2]
  change y ∈ I
  rw [hy_decomp]
  exact Ideal.add_mem I
    (Ideal.add_mem I (hbase hd_pos y.p0 hy_mem.1) (Ideal.mul_mem_left I _ hu))
    (Ideal.mul_mem_left I _ (by rw [pow_two]; exact Ideal.mul_mem_left I _ hu))

/-- The canonical 16-open smooth affine cover `cov16` of `T_H`:
`U_{i, k} = D_+(G_i · x_k)` for `(i, k) ∈ Fin 5 × Fin 4` with `i ≠ k`. -/
def cov16 (h6 : IsUnit (6 : K)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    FinAffineCover (THScheme hH) where
  m := 16
  open_ α :=
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H (idxI α) * Z_hom H (idxK α).castSucc)
  isAffine α := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    exact Proj.isAffineOpen_basicOpen (CyclicGradRing.grade K H) _ (gk_mem hH (idxI α) (idxK α))
      (gkDeg_pos (idxI α))
  covers := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
    -- First find `k : Fin 4` with `x_k ∉ x`:
    have hexK : ∃ k : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X k) ∉ x.asHomogeneousIdeal.toIdeal := by
      by_contra hall; push Not at hall
      have hu3 : CyclicGradRing.uGen ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [CyclicGradRing.uGen_cube]
        have hHmem : CyclicGradRing.ofBase (H := H) H ∈ x.asHomogeneousIdeal.toIdeal := by
          have := congrArg (CyclicGradRing.ofBase (H := H)) (mv_euler hH)
          rw [map_sum] at this
          have h6m : (6 : K) • CyclicGradRing.ofBase (H := H) H ∈ x.asHomogeneousIdeal.toIdeal := by
            have hsum_mem : ∑ j : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X j * MvPolynomial.pderiv j H) ∈
                x.asHomogeneousIdeal.toIdeal :=
              Ideal.sum_mem _ fun j _ => by rw [map_mul]; exact Ideal.mul_mem_right _ _ (hall j)
            rw [Nat.cast_ofNat] at this
            have h6eq : CyclicGradRing.ofBase (H := H) ((6 : K) • H) = (6 : K) • CyclicGradRing.ofBase H := by
              apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase]
            rw [← h6eq, ← this]; exact hsum_mem
          have hsm := Ideal.mul_mem_left x.asHomogeneousIdeal.toIdeal
            (algebraMap K (CyclicGradRing K H) h6.unit⁻¹.1) h6m
          rwa [← Algebra.smul_def, smul_smul, h6.val_inv_mul, one_smul] at hsm
        exact neg_mem hHmem
      have hu : CyclicGradRing.uGen ∈ x.asHomogeneousIdeal.toIdeal := x.isPrime.mem_of_pow_mem 3 hu3
      exact x.not_irrelevant_le (irrelevant_le_of_X_and_u_gen hH _ hall hu)
    obtain ⟨k, hk⟩ := hexK
    -- Next find `i : Fin 5` with `i ≠ k` and `G_i ∉ x`:
    have hexI : ∃ i : Fin 5, i.val ≠ k.val ∧ G_hom H i ∉ x.asHomogeneousIdeal.toIdeal := by
      by_contra hall; push Not at hall
      -- First deduce `G_k ∈ x` from Euler `∑_s w_s z_s G_s = 0` and `x_k ∉ x`:
      have hGk : G_hom H k.castSucc ∈ x.asHomogeneousIdeal.toIdeal := by
        have heul := euler_G_hom hH
        have hsplit : Z_hom H k.castSucc * G_hom H k.castSucc =
            -(∑ s ∈ Finset.univ.erase k.castSucc, ((wt5 s : ℕ) : K) • (Z_hom H s * G_hom H s)) := by
          have hsum := Finset.add_sum_erase Finset.univ
            (fun s : Fin 5 => ((wt5 s : ℕ) : K) • (Z_hom H s * G_hom H s)) (Finset.mem_univ k.castSucc)
          have hwk : wt5 k.castSucc = 1 := by fin_cases k <;> decide
          rw [hwk, Nat.cast_one, one_smul] at hsum
          rw [heul] at hsum
          exact eq_neg_of_add_eq_zero_left hsum
        have hmem_prod : Z_hom H k.castSucc * G_hom H k.castSucc ∈ x.asHomogeneousIdeal.toIdeal := by
          rw [hsplit]
          refine neg_mem (Ideal.sum_mem _ fun s hs => ?_)
          have hne : s.val ≠ k.val := fun heq => (Finset.ne_of_mem_erase hs) (Fin.ext heq)
          have hGs : G_hom H s ∈ x.asHomogeneousIdeal.toIdeal := hall s hne
          rw [Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hGs)
        rcases x.isPrime.mem_or_mem hmem_prod with hzk | hgk
        · rw [Z_hom_castSucc] at hzk; exact (hk hzk).elim
        · exact hgk
      -- So ALL FIVE `G_0, ..., G_4 ∈ x`!
      have hGall : ∀ i : Fin 5, G_hom H i ∈ x.asHomogeneousIdeal.toIdeal := fun i =>
        if h : i.val = k.val then (show i = k.castSucc from Fin.ext h) ▸ hGk else hall i h
      -- From `G_4 = 3 u^2 ∈ x`, get `u ∈ x`:
      have h3 : IsUnit (3 : K) :=
        isUnit_of_mul_isUnit_right (show IsUnit ((2 : K) * 3) by rw [show (2 : K) * 3 = 6 by ring]; exact h6)
      have hu : CyclicGradRing.uGen ∈ x.asHomogeneousIdeal.toIdeal := by
        have h4 : (3 : K) • CyclicGradRing.uGen ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := hGall 4
        have hu2 : CyclicGradRing.uGen ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := by
          have hsm := Ideal.mul_mem_left x.asHomogeneousIdeal.toIdeal
            (algebraMap K (CyclicGradRing K H) h3.unit⁻¹.1) h4
          rwa [← Algebra.smul_def, smul_smul, h3.val_inv_mul, one_smul] at hsm
        exact x.isPrime.mem_of_pow_mem 2 hu2
      -- From `hSmooth`, get `ofBase (X j) ∈ x` for all `j : Fin 4` (contradicting `hk`!):
      obtain ⟨N, hN⟩ := hSmooth k
      have hXK_pow : (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) ^ N ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [← map_pow]
        have hmap : Ideal.map (CyclicGradRing.ofBase (H := H))
            (Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) ≤
            x.asHomogeneousIdeal.toIdeal := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          have := hGall j.castSucc
          rwa [G_hom_castSucc] at this
        exact hmap (Ideal.mem_map_of_mem _ hN)
      exact hk (x.isPrime.mem_of_pow_mem N hXK_pow)
    obtain ⟨i, hne, hi⟩ := hexI
    refine ⟨idx16Equiv.symm ⟨(i, k), hne⟩, ?_⟩
    have hI : idxI (idx16Equiv.symm ⟨(i, k), hne⟩) = i := by
      simp [idxI]
    have hK : idxK (idx16Equiv.symm ⟨(i, k), hne⟩) = k := by
      simp [idxK]
    rw [hI, hK, Proj.mem_basicOpen]
    intro hmem
    rcases x.isPrime.mem_or_mem hmem with h1 | h2
    · exact hi h1
    · rw [Z_hom_castSucc] at h2; exact hk h2

/-! ### 2D: Local Section Coordinates `secOf`, `zSec`, `GSec`, `GInvSec` & `Ω⁴(U_{i,k}) = 0` -/

/-- Canonical ring map `(S_f)₀ →+* Sec (sTH hH) U` for any homogeneous `f` and `U ≤ D_+(f)`. -/
def awayToSec {f : CyclicGradRing K H} {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) f) :
    letI := CyclicGradRing.gradedRing hH
    HomogeneousLocalization.Away (CyclicGradRing.grade K H) f →+* Sec (sTH hH) U :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  (Proj.awayToSection (CyclicGradRing.grade K H) f ≫
    (THScheme hH).presheaf.map (homOfLE hU).op).hom

lemma awayToSec_res {f : CyclicGradRing K H} {U V : (THScheme hH).Opens}
    (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH; U ≤ Proj.basicOpen (CyclicGradRing.grade K H) f)
    (x : letI := CyclicGradRing.gradedRing hH; HomogeneousLocalization.Away (CyclicGradRing.grade K H) f) :
    secRes (sTH hH) hVU (awayToSec hH hU x) = awayToSec hH (hVU.trans hU) x := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  change ((Proj.awayToSection (CyclicGradRing.grade K H) f ≫
      (THScheme hH).presheaf.map (homOfLE hU).op) ≫
      (THScheme hH).presheaf.map (homOfLE hVU).op).hom x = _
  rw [Category.assoc, ← Functor.map_comp]
  rfl

lemma awayToSec_awayMap {f g y : CyclicGradRing K H} {dg : ℕ}
    (hg : g ∈ CyclicGradRing.grade K H dg) (_hg_pos : 0 < dg) (hy : y = f * g)
    {U : (THScheme hH).Opens}
    (hUy : letI := CyclicGradRing.gradedRing hH; U ≤ Proj.basicOpen (CyclicGradRing.grade K H) y)
    (x : letI := CyclicGradRing.gradedRing hH; HomogeneousLocalization.Away (CyclicGradRing.grade K H) f) :
    letI := CyclicGradRing.gradedRing hH
    awayToSec hH hUy (HomogeneousLocalization.awayMap (CyclicGradRing.grade K H) hg hy x) =
      awayToSec hH (hUy.trans (Proj.basicOpen_mono (CyclicGradRing.grade K H) f y ⟨g, hy⟩)) x := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  change ((CommRingCat.ofHom (HomogeneousLocalization.awayMap (CyclicGradRing.grade K H) hg hy) ≫
      Proj.awayToSection (CyclicGradRing.grade K H) y) ≫
      (THScheme hH).presheaf.map (homOfLE hUy).op).hom x = _
  rw [Proj.awayMap_awayToSection (CyclicGradRing.grade K H) hg hy, Category.assoc,
    ← Functor.map_comp]
  rfl

lemma awayToSec_fromZero {f : CyclicGradRing K H} {df : ℕ}
    (hf : f ∈ CyclicGradRing.grade K H df) (hdf : 0 < df)
    {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH; U ≤ Proj.basicOpen (CyclicGradRing.grade K H) f)
    (c : K) :
    letI := CyclicGradRing.gradedRing hH
    awayToSec hH hU (HomogeneousLocalization.fromZeroRingHom (CyclicGradRing.grade K H)
      (Submonoid.powers f) (gradZeroEquiv hH c)) = algebraMap K (Sec (sTH hH) U) c := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  -- Use `Proj.awayι_toSpecZero` + `Proj.basicOpenToSpec_app_top` on `D_+(f)`, then restrict to `U`:
  have htop : (Proj.awayToSection (CyclicGradRing.grade K H) f).hom
      (HomogeneousLocalization.fromZeroRingHom (CyclicGradRing.grade K H) (Submonoid.powers f)
        (gradZeroEquiv hH c)) =
      algebraMap K (Sec (sTH hH) (Proj.basicOpen (CyclicGradRing.grade K H) f)) c := by
    let 𝒜 := CyclicGradRing.grade K H
    have hcomp : Proj.awayι 𝒜 f hf hdf ≫ sTH hH =
        Spec.map (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp
          (gradZeroEquiv hH).toRingHom)) := by
      rw [sTH, Proj.awayι_toSpecZero_assoc 𝒜 f hf hdf, ← Spec.map_comp]
      rfl
    have happ := congrArg (fun φ => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ φ.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).hom) hcomp
    have hRHS : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (Spec.map (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp
          (gradZeroEquiv hH).toRingHom))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).hom =
        CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp
          (gradZeroEquiv hH).toRingHom) := by
      rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hRHS] at happ
    have hLHS : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (Proj.awayι 𝒜 f hf hdf ≫ sTH hH).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).hom ≫
        Proj.awayToSection 𝒜 f =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          (sTH hH).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top (sTH hH) (Proj.basicOpen 𝒜 f)) := by
      have hspec := Proj.basicOpenToSpec_app_top 𝒜 f
      have hiso : (Proj.basicOpenIsoSpec 𝒜 f hf hdf).inv.appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).hom ≫
          Proj.awayToSection 𝒜 f = (Proj.basicOpen 𝒜 f).topIso.hom := by
        rw [← cancel_mono (Proj.basicOpen 𝒜 f).topIso.inv, Category.assoc, Category.assoc,
          Iso.hom_inv_id]
        have h1 : (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).hom ≫
            Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv =
            (Proj.basicOpenIsoSpec 𝒜 f hf hdf).hom.appTop := by
          rw [Proj.basicOpenIsoSpec_hom, ← Proj.basicOpenToSpec_app_top 𝒜 f]
        rw [h1, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
        simp
      have hι : ((Proj.basicOpen 𝒜 f).ι ≫ sTH hH).appTop =
          (sTH hH).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top (sTH hH) (Proj.basicOpen 𝒜 f)) ≫
            (Proj.basicOpen 𝒜 f).topIso.inv := by
        rw [Scheme.Hom.comp_appTop, Scheme.Opens.ι_appTop, Scheme.Hom.appLE, Category.assoc]
        change (sTH hH).app ⊤ ≫ _ = (sTH hH).app ⊤ ≫ _
        congr 1
      rw [Proj.awayι, Category.assoc, Scheme.Hom.comp_appTop, Category.assoc,
        hiso, hι, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hfin := congrArg (fun g => (g ≫ Proj.awayToSection 𝒜 f).hom c) happ
    rw [Category.assoc, Category.assoc, hLHS] at hfin
    exact hfin.symm
  have hres := congrArg (secRes (sTH hH) hU) htop
  rw [AlgHom.commutes] at hres
  exact hres

lemma awayToSec_surjective {f : CyclicGradRing K H} {df : ℕ}
    (hf : f ∈ CyclicGradRing.grade K H df) (hdf : 0 < df) :
    letI := CyclicGradRing.gradedRing hH
    Function.Surjective (awayToSec hH (le_refl (Proj.basicOpen (CyclicGradRing.grade K H) f))) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  intro y
  let iso := Proj.basicOpenIsoAway (CyclicGradRing.grade K H) f hf hdf
  refine ⟨iso.inv.hom y, ?_⟩
  have h1 : Proj.awayToSection (CyclicGradRing.grade K H) f ≫
      (THScheme hH).presheaf.map (homOfLE (le_refl (Proj.basicOpen (CyclicGradRing.grade K H) f))).op =
      iso.hom := by
    have hid : (homOfLE (le_refl (Proj.basicOpen (CyclicGradRing.grade K H) f))).op = 𝟙 _ := rfl
    rw [hid, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  change (Proj.awayToSection (CyclicGradRing.grade K H) f ≫
      (THScheme hH).presheaf.map (homOfLE (le_refl _)).op).hom (iso.inv.hom y) = y
  rw [h1]
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom iso.inv_hom_id) y

/-- Dehomogenization section `f / x_k^d ∈ Sec (sTH hH) U` for any homogeneous `f ∈ grade d`
and any open `U ≤ D_+(x_k)`. -/
def secOf (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d) : Sec (sTH hH) U :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  awayToSec hH hU (HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
    (Z_hom_mem_one H k) d f (by rw [smul_eq_mul, mul_one]; exact hf))

lemma secOf_res (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d) :
    secRes (sTH hH) hVU (secOf hH k hU f hf) = secOf hH k (hVU.trans hU) f hf :=
  awayToSec_res hH hVU hU _

lemma secOf_zero (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (d : ℕ) :
    secOf hH k hU (d := d) (0 : CyclicGradRing K H) (zero_mem (CyclicGradRing.grade K H d)) = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold secOf
  have hz : HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
      (Z_hom_mem_one H k) d 0 (by rw [smul_eq_mul, mul_one]; exact zero_mem _) = 0 := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_zero, Localization.mk_zero]
  rw [hz, map_zero]

lemma secOf_one (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    secOf hH k hU (1 : CyclicGradRing K H) (letI := CyclicGradRing.gradedRing hH; SetLike.one_mem_graded _) = 1 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold secOf
  have h1 : HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
      (Z_hom_mem_one H k) 0 1 (by rw [smul_eq_mul, mul_one]; exact SetLike.one_mem_graded _) = 1 := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk]
  rw [h1, map_one]

lemma secOf_add (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} {f g : CyclicGradRing K H}
    (hf : f ∈ CyclicGradRing.grade K H d) (hg : g ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU (f + g) (add_mem hf hg) = secOf hH k hU f hf + secOf hH k hU g hg := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold secOf; rw [← map_add]; congr 1
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_add, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.val_mk, Localization.add_mk_self]

lemma secOf_mul (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d₁ d₂ : ℕ} {f g : CyclicGradRing K H}
    (hf : f ∈ CyclicGradRing.grade K H d₁) (hg : g ∈ CyclicGradRing.grade K H d₂) :
    secOf hH k hU (f * g) (letI := CyclicGradRing.gradedRing hH; SetLike.mul_mem_graded hf hg) =
      secOf hH k hU f hf * secOf hH k hU g hg := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold secOf; rw [← map_mul]; congr 1
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.val_mk, Localization.mk_mul]
  congr 1; apply Subtype.ext; simp [pow_add]

lemma secOf_pow (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} {f : CyclicGradRing K H} (hf : f ∈ CyclicGradRing.grade K H d) (n : ℕ) :
    secOf hH k hU (f ^ n) (letI := CyclicGradRing.gradedRing hH; SetLike.pow_mem_graded n hf) =
      (secOf hH k hU f hf) ^ n := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold secOf; rw [← map_pow]; congr 1
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_pow, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.val_mk, Localization.mk_pow]
  congr 1; apply Subtype.ext; simp [pow_mul, mul_comm]

lemma secOf_smul (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (c : K) {f : CyclicGradRing K H} (hf : f ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU (c • f) ((CyclicGradRing.grade K H d).smul_mem c hf) =
      c • secOf hH k hU f hf := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  conv_rhs => rw [Algebra.smul_def, ← awayToSec_fromZero hH (Z_hom_mem_one H k) Nat.zero_lt_one hU c]
  unfold secOf; rw [← map_mul]; congr 1
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul]
  have hfz : (HomogeneousLocalization.fromZeroRingHom (CyclicGradRing.grade K H)
      (Submonoid.powers (Z_hom H k.castSucc)) (gradZeroEquiv hH c)).val =
      Localization.mk (CyclicGradRing.ofBase (MvPolynomial.C c)) 1 := rfl
  rw [hfz]
  simp only [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk,
    Localization.mk_mul, one_mul]
  congr 1
  rw [Algebra.smul_def]; rfl

lemma secOf_congr (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} {f g : CyclicGradRing K H} (hfg : f = g)
    (hf : f ∈ CyclicGradRing.grade K H d) (hg : g ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU f hf = secOf hH k hU g hg := by
  subst hfg; rfl

lemma secOf_congr_deg (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) {f g : CyclicGradRing K H} (hfg : f = g)
    (hf : f ∈ CyclicGradRing.grade K H d₁) (hg : g ∈ CyclicGradRing.grade K H d₂) :
    secOf hH k hU f hf = secOf hH k hU g hg := by
  subst hd; subst hfg; rfl

lemma secOf_sum {ι : Type*} (s : Finset ι) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (f : ι → CyclicGradRing K H) (hf : ∀ a, f a ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU (∑ a ∈ s, f a) (sum_mem fun a _ => hf a) = ∑ a ∈ s, secOf hH k hU (f a) (hf a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change secOf hH k hU (∑ a ∈ ∅, f a) (sum_mem fun a _ => hf a) = 0
    exact (secOf_congr hH k hU Finset.sum_empty _ (zero_mem _)).trans (secOf_zero hH k hU d)
  | insert a s ha ih =>
    have hsum : ∑ b ∈ insert a s, f b = f a + ∑ b ∈ s, f b := Finset.sum_insert ha
    have heq : secOf hH k hU (∑ b ∈ insert a s, f b) (sum_mem fun b _ => hf b) =
        secOf hH k hU (f a + ∑ b ∈ s, f b) (add_mem (hf a) (sum_mem fun b _ => hf b)) :=
      secOf_congr hH k hU hsum _ _
    rw [heq, secOf_add hH k hU (hf a) (sum_mem fun b _ => hf b), ih, Finset.sum_insert ha]

lemma secOf_sum_mem {ι : Type*} (s : Finset ι) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (f : ι → CyclicGradRing K H) (hf : ∀ a ∈ s, f a ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU (∑ a ∈ s, f a) (sum_mem hf) =
      ∑ a ∈ s.attach, secOf hH k hU (f a.1) (hf a.1 a.2) := by
  classical
  have hf' : ∀ a : s, f a.1 ∈ CyclicGradRing.grade K H d := fun a => hf a.1 a.2
  have hsum : ∑ a ∈ s, f a = ∑ a ∈ s.attach, f a.1 := (Finset.sum_attach s f).symm
  have hmem : (∑ a ∈ s.attach, f a.1) ∈ CyclicGradRing.grade K H d := sum_mem fun a _ => hf' a
  have h1 : secOf hH k hU (∑ a ∈ s, f a) (sum_mem hf) =
      secOf hH k hU (∑ a ∈ s.attach, f a.1) hmem := secOf_congr hH k hU hsum _ _
  rw [h1]
  exact secOf_sum hH s.attach k hU (fun a : s => f a.1) hf'

lemma secOf_Z_self (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    secOf hH k hU (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc) = 1 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold secOf
  have h1 : HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
      (Z_hom_mem_one H k) (wt5 k.castSucc) (Z_hom H k.castSucc)
      (by rw [smul_eq_mul, mul_one]; exact Z_hom_mem H k.castSucc) = 1 := by
    apply HomogeneousLocalization.val_injective
    have hwk : wt5 k.castSucc = 1 := by fin_cases k <;> decide
    simp only [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_one]
    rw [← Localization.mk_self (1 : Submonoid.powers (Z_hom H k.castSucc))]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
      ⟨(1 : Submonoid.powers (Z_hom H k.castSucc)), ?_⟩)
    simp [hwk]
  rw [h1, map_one]

/-- **(P6) Chart-change law for `secOf`:** on `U ≤ D_+(x_k) ⊓ D_+(x_l)`,
`secOf l hUl f = (secOf l hUl (Z_hom k))^d * secOf k hUk f`. -/
theorem secOf_chart_change (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H l.castSucc))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d) :
    secOf hH l hUl f hf =
      (secOf hH l hUl (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)) ^ d * secOf hH k hUk f hf := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  have hwk : wt5 k.castSucc = 1 := by fin_cases k <;> decide
  have hZk : Z_hom H k.castSucc ∈ 𝒜 1 := Z_hom_mem_one H k
  have hZl : Z_hom H l.castSucc ∈ 𝒜 1 := Z_hom_mem_one H l
  have hUkl : U ≤ Proj.basicOpen 𝒜 (Z_hom H k.castSucc * Z_hom H l.castSucc) := by
    intro x hx
    rw [Proj.mem_basicOpen]
    intro hmem
    rcases x.isPrime.mem_or_mem hmem with h1 | h2
    · exact (Proj.mem_basicOpen 𝒜 _ x).mp (hUk hx) h1
    · exact (Proj.mem_basicOpen 𝒜 _ x).mp (hUl hx) h2
  unfold secOf
  rw [← awayToSec_awayMap hH hZk Nat.zero_lt_one (mul_comm _ _) hUkl,
      ← awayToSec_awayMap hH hZk Nat.zero_lt_one (mul_comm _ _) hUkl,
      ← awayToSec_awayMap hH hZl Nat.zero_lt_one rfl hUkl,
      ← map_pow, ← map_mul]
  congr 1
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
    HomogeneousLocalization.Away.mk]
  rw [HomogeneousLocalization.val_awayMap_mk 𝒜 hZk (mul_comm _ _) (d • 1) ⟨f, by simpa using hf⟩ d (SetLike.pow_mem_graded d hZl),
      HomogeneousLocalization.val_awayMap_mk 𝒜 hZk (mul_comm _ _) (wt5 k.castSucc • 1) ⟨Z_hom H k.castSucc, by simpa using Z_hom_mem H k.castSucc⟩ (wt5 k.castSucc) (SetLike.pow_mem_graded _ hZl),
      HomogeneousLocalization.val_awayMap_mk 𝒜 hZl rfl (d • 1) ⟨f, by simpa using hf⟩ d (SetLike.pow_mem_graded d hZk)]
  rw [Localization.mk_pow, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
    ⟨(1 : Submonoid.powers (Z_hom H k.castSucc * Z_hom H l.castSucc)), ?_⟩)
  simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, Submonoid.coe_mul, hwk, pow_one]
  ring

/-- Local 5-tuple of coordinates `z_s = Z_s / x_k^{w_s}` on `U ≤ D_+(x_k)`. -/
def zSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (s : Fin 5) :
    Sec (sTH hH) U :=
  secOf hH k hU (Z_hom H s) (Z_hom_mem H s)

lemma zSec_res (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (s : Fin 5) :
    secRes (sTH hH) hVU (zSec hH k hU s) = zSec hH k (hVU.trans hU) s :=
  secOf_res hH k hVU hU _ _

lemma zSec_self (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    zSec hH k hU k.castSucc = 1 :=
  secOf_Z_self hH k hU

/-- Dehomogenization of a homogeneous polynomial `p ∈ K[x₀..x₃]` equals `aeval (z_0, …, z_3) p`! -/
theorem secOf_ofBase_eq_aeval (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (p : MvPolynomial (Fin 4) K) (hp : p.IsHomogeneous d) :
    secOf hH k hU (CyclicGradRing.ofBase p)
      ⟨hp, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩ =
      MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) p := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hdeg_m : ∀ m : Fin 4 →₀ ℕ, Finsupp.degree m = m 0 + m 1 + m 2 + m 3 := fun m => by
    change ∑ i ∈ m.support, m i = m 0 + m 1 + m 2 + m 3
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_four]
  have hmem_ofBase : ∀ {m : ℕ} (q : MvPolynomial (Fin 4) K), q.IsHomogeneous m →
      CyclicGradRing.ofBase (H := H) q ∈ CyclicGradRing.grade K H m := fun q hq =>
    ⟨hq, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  have hmon : ∀ (m : Fin 4 →₀ ℕ) (c : K) (hm : m 0 + m 1 + m 2 + m 3 = d),
      secOf hH k hU (CyclicGradRing.ofBase (MvPolynomial.monomial m c))
        (hmem_ofBase _ (show (MvPolynomial.monomial m c).IsHomogeneous d from
          MvPolynomial.isHomogeneous_monomial (n := d) c (by rw [hdeg_m]; exact hm))) =
        MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) (MvPolynomial.monomial m c) := by
    intro m c hm
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
    have hprod_hom : CyclicGradRing.ofBase (H := H) (MvPolynomial.monomial m c) =
        c • (((Z_hom H 0) ^ (m 0) * (Z_hom H 1) ^ (m 1)) * ((Z_hom H 2) ^ (m 2) * (Z_hom H 3) ^ (m 3))) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
        map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      rw [Algebra.smul_def]
      change CyclicGradRing.ofBase (MvPolynomial.C c) * _ = CyclicGradRing.ofBase (MvPolynomial.C c) * _
      simp only [Z_hom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      ring
    have hm_deg : m 0 + m 1 + (m 2 + m 3) = d := by omega
    have h0 : Z_hom H 0 ^ m 0 ∈ CyclicGradRing.grade K H (m 0) := by
      simpa using SetLike.pow_mem_graded (m 0) (Z_hom_mem_one H 0)
    have h1 : Z_hom H 1 ^ m 1 ∈ CyclicGradRing.grade K H (m 1) := by
      simpa using SetLike.pow_mem_graded (m 1) (Z_hom_mem_one H 1)
    have h2 : Z_hom H 2 ^ m 2 ∈ CyclicGradRing.grade K H (m 2) := by
      simpa using SetLike.pow_mem_graded (m 2) (Z_hom_mem_one H 2)
    have h3 : Z_hom H 3 ^ m 3 ∈ CyclicGradRing.grade K H (m 3) := by
      simpa using SetLike.pow_mem_graded (m 3) (Z_hom_mem_one H 3)
    have hprod_mem : ((Z_hom H 0) ^ (m 0) * (Z_hom H 1) ^ (m 1)) *
        ((Z_hom H 2) ^ (m 2) * (Z_hom H 3) ^ (m 3)) ∈ CyclicGradRing.grade K H d := by
      rw [← hm_deg]
      exact SetLike.mul_mem_graded (SetLike.mul_mem_graded h0 h1) (SetLike.mul_mem_graded h2 h3)
    have hcongr1 := secOf_congr hH k hU hprod_hom
      (hmem_ofBase _ (show (MvPolynomial.monomial m c).IsHomogeneous d from
        MvPolynomial.isHomogeneous_monomial (n := d) c (by rw [hdeg_m]; exact hm)))
      ((CyclicGradRing.grade K H d).smul_mem c hprod_mem)
    rw [hcongr1, secOf_smul hH k hU c hprod_mem]
    have hsplit : secOf hH k hU (((Z_hom H 0) ^ (m 0) * (Z_hom H 1) ^ (m 1)) *
        ((Z_hom H 2) ^ (m 2) * (Z_hom H 3) ^ (m 3))) hprod_mem =
        (zSec hH k hU 0) ^ (m 0) * (zSec hH k hU 1) ^ (m 1) *
        (zSec hH k hU 2) ^ (m 2) * (zSec hH k hU 3) ^ (m 3) := by
      subst hm_deg
      rw [secOf_mul hH k hU (SetLike.mul_mem_graded h0 h1) (SetLike.mul_mem_graded h2 h3),
        secOf_mul hH k hU h0 h1, secOf_mul hH k hU h2 h3,
        secOf_congr_deg hH k hU (by simp [wt5]) rfl h0 (SetLike.pow_mem_graded (m 0) (Z_hom_mem H 0)), secOf_pow,
        secOf_congr_deg hH k hU (by simp [wt5]) rfl h1 (SetLike.pow_mem_graded (m 1) (Z_hom_mem H 1)), secOf_pow,
        secOf_congr_deg hH k hU (by simp [wt5]) rfl h2 (SetLike.pow_mem_graded (m 2) (Z_hom_mem H 2)), secOf_pow,
        secOf_congr_deg hH k hU (by simp [wt5]) rfl h3 (SetLike.pow_mem_graded (m 3) (Z_hom_mem H 3)), secOf_pow]
      change ((zSec hH k hU 0) ^ (m 0) * (zSec hH k hU 1) ^ (m 1)) *
        ((zSec hH k hU 2) ^ (m 2) * (zSec hH k hU 3) ^ (m 3)) = _
      ring
    rw [hsplit, Algebra.smul_def]
    change (algebraMap K (Sec (sTH hH) U)) c *
        (zSec hH k hU (Fin.castSucc 0) ^ m 0 * zSec hH k hU (Fin.castSucc 1) ^ m 1 *
          zSec hH k hU (Fin.castSucc 2) ^ m 2 * zSec hH k hU (Fin.castSucc 3) ^ m 3) = _
    rfl
  have hp_sum : CyclicGradRing.ofBase (H := H) p =
      ∑ m ∈ p.support, CyclicGradRing.ofBase (MvPolynomial.monomial m (p.coeff m)) := by
    conv_lhs => rw [p.as_sum]
    exact map_sum _ _ _
  have hm_deg_all : ∀ m ∈ p.support, m 0 + m 1 + m 2 + m 3 = d := fun m hm => by
    have hdeg := hp (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hdeg
  have hmem_all : ∀ m ∈ p.support, CyclicGradRing.ofBase (H := H) (MvPolynomial.monomial m (p.coeff m)) ∈
      CyclicGradRing.grade K H d := fun m hm =>
    hmem_ofBase _ (show (MvPolynomial.monomial m (p.coeff m)).IsHomogeneous d from
      MvPolynomial.isHomogeneous_monomial (n := d) (p.coeff m) (by rw [hdeg_m]; exact hm_deg_all m hm))
  trans secOf hH k hU (∑ m ∈ p.support, CyclicGradRing.ofBase (MvPolynomial.monomial m (p.coeff m))) (sum_mem hmem_all)
  · exact secOf_congr hH k hU hp_sum _ (sum_mem hmem_all)
  rw [secOf_sum_mem hH p.support k hU _ hmem_all]
  conv_rhs => rw [p.as_sum, map_sum, ← Finset.sum_attach p.support]
  exact Finset.sum_congr rfl fun m _ => hmon m.1 (p.coeff m.1) (hm_deg_all m.1 m.2)

/-- Local Jacobian partials `G_i / x_k^{6 - w_i}` on `U ≤ D_+(x_k)`. -/
def GSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5) :
    Sec (sTH hH) U :=
  secOf hH k hU (G_hom H i) (G_hom_mem hH i)

lemma GSec_res (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5) :
    secRes (sTH hH) hVU (GSec hH k hU i) = GSec hH k (hVU.trans hU) i :=
  secOf_res hH k hVU hU _ _

lemma GSec_castSucc (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (j : Fin 4) :
    GSec hH k hU j.castSucc =
      MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv j H) := by
  have h1 := secOf_ofBase_eq_aeval hH k hU (MvPolynomial.pderiv j H) (mv_pderiv_isHomogeneous hH j)
  have h2 : G_hom H j.castSucc = CyclicGradRing.ofBase (MvPolynomial.pderiv j H) := G_hom_castSucc H j
  have hdeg : 6 - wt5 j.castSucc = 5 := by fin_cases j <;> decide
  rw [← h1]
  unfold GSec
  exact secOf_congr_deg hH k hU hdeg h2 _ _

lemma GSec_last (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    GSec hH k hU 4 = (3 : K) • (zSec hH k hU 4) ^ 2 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  unfold GSec zSec
  have hdeg : 6 - wt5 (4 : Fin 5) = 2 • wt5 (4 : Fin 5) := by decide
  have hG4 : G_hom H 4 = (3 : K) • (Z_hom H 4) ^ 2 := by rw [G_hom_last, Z_hom_last]
  have hpow_mem : (Z_hom H 4) ^ 2 ∈ CyclicGradRing.grade K H (2 • wt5 (4 : Fin 5)) :=
    SetLike.pow_mem_graded 2 (Z_hom_mem H 4)
  have h3_mem : (3 : K) • (Z_hom H 4) ^ 2 ∈ CyclicGradRing.grade K H (2 • wt5 (4 : Fin 5)) :=
    (CyclicGradRing.grade K H _).smul_mem (3 : K) hpow_mem
  rw [secOf_congr_deg hH k hU hdeg hG4 (G_hom_mem hH 4) h3_mem,
    secOf_smul hH k hU (3 : K) hpow_mem, secOf_pow hH k hU (Z_hom_mem H 4) 2]

/-- Local weighted Euler identity `∑_s w_s z_s G_s = 0` on `U ≤ D_+(x_k)`. -/
theorem euler_GSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    ∑ s : Fin 5, (wt5 s : Sec (sTH hH) U) * zSec hH k hU s * GSec hH k hU s = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hprod_mem : ∀ s : Fin 5, Z_hom H s * G_hom H s ∈ CyclicGradRing.grade K H 6 := fun s => by
    have h1 := SetLike.mul_mem_graded (Z_hom_mem H s) (G_hom_mem hH s)
    have hsum : wt5 s + (6 - wt5 s) = 6 := by have := wt5_le_two s; omega
    rwa [hsum] at h1
  have hmem : ∀ s : Fin 5,
      ((wt5 s : ℕ) : K) • (Z_hom H s * G_hom H s) ∈ CyclicGradRing.grade K H 6 := fun s =>
    (CyclicGradRing.grade K H 6).smul_mem _ (hprod_mem s)
  have h0 := secOf_congr hH k hU (euler_G_hom hH) (sum_mem fun s _ => hmem s) (zero_mem _)
  rw [secOf_zero, secOf_sum (hf := hmem)] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [secOf_smul hH k hU ((wt5 s : ℕ) : K) (hprod_mem s)]
  have hsum : wt5 s + (6 - wt5 s) = 6 := by have := wt5_le_two s; omega
  have hmul : secOf hH k hU (Z_hom H s * G_hom H s) (hprod_mem s) =
      zSec hH k hU s * GSec hH k hU s :=
    (secOf_congr_deg hH k hU hsum.symm rfl (hprod_mem s)
      (SetLike.mul_mem_graded (Z_hom_mem H s) (G_hom_mem hH s))).trans
      (secOf_mul hH k hU (Z_hom_mem H s) (G_hom_mem hH s))
  rw [hmul, Algebra.smul_def, map_natCast, mul_assoc]

/-- Local hypersurface relation `z₄³ + H(z₀, z₁, z₂, z₃) = 0` on `U ≤ D_+(x_k)`. -/
theorem hypersurf_zSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    (zSec hH k hU 4) ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) H = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  rw [← secOf_ofBase_eq_aeval hH k hU H hH]
  have hu3_mem : (Z_hom H 4) ^ 3 ∈ CyclicGradRing.grade K H 6 := by
    have := SetLike.pow_mem_graded 3 (Z_hom_mem H 4)
    simpa [wt5] using this
  have hH_mem : CyclicGradRing.ofBase (H := H) H ∈ CyclicGradRing.grade K H 6 :=
    ⟨hH, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  have hpow : (zSec hH k hU 4) ^ 3 = secOf hH k hU ((Z_hom H 4) ^ 3) hu3_mem :=
    (secOf_pow hH k hU (Z_hom_mem H 4) 3).symm.trans (secOf_congr_deg hH k hU (by decide) rfl _ hu3_mem)
  have hH_eq : secOf hH k hU (CyclicGradRing.ofBase H)
      ⟨hH, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩ =
      secOf hH k hU (CyclicGradRing.ofBase H) hH_mem := rfl
  rw [hpow, hH_eq, ← secOf_add hH k hU hu3_mem hH_mem]
  have hzero : (Z_hom H 4) ^ 3 + CyclicGradRing.ofBase H = 0 := by
    rw [Z_hom_last, CyclicGradRing.uGen_cube, neg_add_cancel]
  exact (secOf_congr hH k hU hzero _ (zero_mem _)).trans (secOf_zero hH k hU 6)

/-- Fundamental differential relation `∑_s G_s • dz_s = 0` on `U ≤ D_+(x_k)`! -/
theorem sum_GSec_dzSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    ∑ s : Fin 5, GSec hH k hU s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU s) = 0 := by
  have hD := congrArg (KaehlerDifferential.D K (Sec (sTH hH) U)) (hypersurf_zSec hH k hU)
  rw [map_add, map_zero, kaehler_D_pow, kaehler_D_aeval] at hD
  rw [Fin.sum_univ_five]
  have h4 : GSec hH k hU 4 • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 4) =
      (((3 : ℕ) : Sec (sTH hH) U) * (zSec hH k hU 4) ^ (3 - 1)) •
        KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 4) := by
    rw [GSec_last, Algebra.smul_def, map_ofNat]
    simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 by decide]
  rw [Fin.sum_univ_four] at hD
  change GSec hH k hU (0 : Fin 4).castSucc • _ + GSec hH k hU (1 : Fin 4).castSucc • _ +
      GSec hH k hU (2 : Fin 4).castSucc • _ + GSec hH k hU (3 : Fin 4).castSucc • _ +
      GSec hH k hU 4 • _ = 0
  simp only [show (3 : ℕ) - 1 = 2 by decide] at hD h4
  simp only [GSec_castSucc, h4]
  have hD' :
      (((3 : ℕ) : Sec (sTH hH) U) * (zSec hH k hU 4) ^ 2) •
          KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 4) +
        (MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv 0 H) •
            KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 0) +
          MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv 1 H) •
            KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 1) +
          MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv 2 H) •
            KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 2) +
          MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv 3 H) •
            KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU 3)) = 0 := hD
  rw [← hD']
  abel

/-- Explicit inverse `G_i⁻¹ = x_k^{6 - w_i} / G_i` on any `U ≤ D_+(G_i · x_k)`. -/
def GInvSec (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    Sec (sTH hH) U :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hwk : wt5 k.castSucc = 1 := by fin_cases k <;> decide
  have hZk : Z_hom H k.castSucc ∈ CyclicGradRing.grade K H 1 := hwk ▸ Z_hom_mem H k.castSucc
  have hnum : (Z_hom H k.castSucc) ^ (gkDeg i) ∈ CyclicGradRing.grade K H (1 • gkDeg i) := by
    simpa using SetLike.pow_mem_graded (gkDeg i) hZk
  awayToSec hH hU (HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
    (gk_mem hH i k) 1 ((Z_hom H k.castSucc) ^ (gkDeg i)) hnum)

lemma GInvSec_res (i : Fin 5) (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    secRes (sTH hH) hVU (GInvSec hH i k hU) = GInvSec hH i k (hVU.trans hU) :=
  awayToSec_res hH hVU hU _

lemma basicOpen_gk_le_Z (i : Fin 5) (k : Fin 4) :
    letI := CyclicGradRing.gradedRing hH
    Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc) ≤
      Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc) :=
  letI := CyclicGradRing.gradedRing hH
  Proj.basicOpen_mono (CyclicGradRing.grade K H) _ _ ⟨G_hom H i, mul_comm _ _⟩

theorem GSec_mul_GInvSec (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    GSec hH k (hU.trans (basicOpen_gk_le_Z hH i k)) i * GInvSec hH i k hU = 1 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  have hZk : Z_hom H k.castSucc ∈ 𝒜 1 := Z_hom_mem_one H k
  have hGi_pos : 0 < 6 - wt5 i := by have := wt5_le_two i; omega
  unfold GSec secOf GInvSec
  rw [← awayToSec_awayMap hH (G_hom_mem hH i) hGi_pos (mul_comm _ _) hU, ← map_mul]
  have h1 : HomogeneousLocalization.awayMap 𝒜 (G_hom_mem hH i) (mul_comm _ _)
      (HomogeneousLocalization.Away.mk 𝒜 hZk (6 - wt5 i) (G_hom H i) (by simpa using G_hom_mem hH i)) *
      HomogeneousLocalization.Away.mk 𝒜 (gk_mem hH i k) 1 ((Z_hom H k.castSucc) ^ gkDeg i)
        (by simpa using SetLike.pow_mem_graded (gkDeg i) hZk) = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
      HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_awayMap_mk 𝒜 (G_hom_mem hH i) (mul_comm _ _)
        ((6 - wt5 i) • 1) ⟨G_hom H i, by simpa using G_hom_mem hH i⟩ (6 - wt5 i) (SetLike.pow_mem_graded _ hZk),
      Localization.mk_mul, ← Localization.mk_self (1 : Submonoid.powers (G_hom H i * Z_hom H k.castSucc))]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
      ⟨(1 : Submonoid.powers (G_hom H i * Z_hom H k.castSucc)), ?_⟩)
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, gkDeg, mul_pow, pow_succ]
    ring
  rw [h1, map_one]

theorem GInvSec_mul_GSec (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    GInvSec hH i k hU * GSec hH k (hU.trans (basicOpen_gk_le_Z hH i k)) i = 1 := by
  rw [mul_comm]; exact GSec_mul_GInvSec hH i k hU

/-- **(L5) Application:** On every open `U_α = D_+(G_i · x_k)` (`i ≠ k`) of `cov16`, `Ω⁴(U_α) = 0`! -/
theorem deRhamSec_four_eq_zero_on_cov16 (h6 : IsUnit (6 : K)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 16) (ω : deRhamSec (sTH hH) ((cov16 hH h6 hSmooth).open_ α) 4) : ω = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  let i := idxI α
  let k := idxK α
  let U := (cov16 hH h6 hSmooth).open_ α
  let A := Sec (sTH hH) U
  have hU_gk : U ≤ Proj.basicOpen 𝒜 (G_hom H i * Z_hom H k.castSucc) := le_refl _
  have hU_Z : U ≤ Proj.basicOpen 𝒜 (Z_hom H k.castSucc) := basicOpen_gk_le_Z hH i k
  -- Step 1: Every element of `A = Sec sTH U` lies in the `K`-subalgebra generated by
  -- `{zSec 0, ..., zSec 4, GInvSec i k}`!
  let Sgen : Set A := Set.range (zSec hH k hU_Z) ∪ {GInvSec hH i k hU_gk}
  have hgen_top : Algebra.adjoin K Sgen = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨q, rfl⟩ := awayToSec_surjective hH (gk_mem hH i k) (gkDeg_pos i) y
    obtain ⟨n, a, ha, rfl⟩ := q.mk_surjective _ (gk_mem hH i k)
    -- Express `a / (G_i * x_k)^n = secOf k a * (GInvSec i k)^n`!
    have hprod : awayToSec hH hU_gk (HomogeneousLocalization.Away.mk 𝒜 (gk_mem hH i k) n a ha) =
        secOf hH k hU_Z a (by simpa [smul_eq_mul] using ha) * (GInvSec hH i k hU_gk) ^ n := by
      have hGi_pos : 0 < 6 - wt5 i := by have := wt5_le_two i; omega
      have hZk : Z_hom H k.castSucc ∈ 𝒜 1 := Z_hom_mem_one H k
      unfold secOf GInvSec
      rw [← awayToSec_awayMap hH (G_hom_mem hH i) hGi_pos (mul_comm _ _) hU_gk,
        ← map_pow, ← map_mul]
      congr 1
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
        HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.mk,
        HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk,
        HomogeneousLocalization.val_mk,
        HomogeneousLocalization.val_awayMap_mk 𝒜 (G_hom_mem hH i) (mul_comm _ _)
          ((n * gkDeg i) • 1) ⟨a, by simpa [smul_eq_mul] using ha⟩ (n * gkDeg i) (SetLike.pow_mem_graded _ hZk),
        Localization.mk_pow, Localization.mk_mul]
      refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
        ⟨(1 : Submonoid.powers (G_hom H i * Z_hom H k.castSucc)), ?_⟩)
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
        pow_one, mul_pow, ← pow_mul]
      have hmul_comm : gkDeg i * n = n * gkDeg i := mul_comm _ _
      rw [hmul_comm]
      ring
    change awayToSec hH hU_gk (HomogeneousLocalization.Away.mk 𝒜 (gk_mem hH i k) n a ha) ∈ Algebra.adjoin K Sgen
    rw [hprod]
    refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (Set.mem_union_right _ rfl)) n)
    -- Show `secOf k a ∈ adjoin K Sgen` by decomposing `a = ofBase a.p0 + ofBase a.p1 * u + ofBase a.p2 * u²`:
    have ha_mem : a ∈ 𝒜 (n * gkDeg i) := by simpa [smul_eq_mul] using ha
    have haeval_mem : ∀ p : MvPolynomial (Fin 4) K,
        MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU_Z j.castSucc) p ∈ Algebra.adjoin K Sgen := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ c
      | add u v hu hv => rw [map_add]; exact add_mem hu hv
      | mul_X u j hu =>
        rw [map_mul, MvPolynomial.aeval_X]
        exact mul_mem hu (Algebra.subset_adjoin (Set.mem_union_left _ ⟨j.castSucc, rfl⟩))
    have hu_mem : zSec hH k hU_Z 4 ∈ Algebra.adjoin K Sgen :=
      Algebra.subset_adjoin (Set.mem_union_left _ ⟨4, rfl⟩)
    have ha_decomp : a = CyclicGradRing.ofBase a.p0 +
        (CyclicGradRing.ofBase a.p1 * Z_hom H 4 + CyclicGradRing.ofBase a.p2 * (Z_hom H 4) ^ 2) := by
      apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, Z_hom_last, CyclicGradRing.uGen,
        pow_two, CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2]
    have hp0_mem : CyclicGradRing.ofBase (H := H) a.p0 ∈ 𝒜 (n * gkDeg i) :=
      ⟨ha_mem.1, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
    have hp1_mem : CyclicGradRing.ofBase (H := H) a.p1 * Z_hom H 4 ∈ 𝒜 (n * gkDeg i) := by
      have h1 := ha_mem.2.1
      by_cases h2 : 2 ≤ n * gkDeg i
      · simp only [h2, ↓reduceIte] at h1
        have hmul := SetLike.mul_mem_graded
          (show CyclicGradRing.ofBase (H := H) a.p1 ∈ 𝒜 (n * gkDeg i - 2) from
            ⟨h1, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
              by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩)
          (Z_hom_mem H 4)
        have heq : n * gkDeg i - 2 + wt5 4 = n * gkDeg i := by
          change n * gkDeg i - 2 + 2 = n * gkDeg i; omega
        rwa [heq] at hmul
      · simp only [h2, ↓reduceIte] at h1
        rw [h1, map_zero, zero_mul]; exact zero_mem _
    have hp2_mem : CyclicGradRing.ofBase (H := H) a.p2 * (Z_hom H 4) ^ 2 ∈ 𝒜 (n * gkDeg i) := by
      have h2 := ha_mem.2.2
      by_cases h4 : 4 ≤ n * gkDeg i
      · simp only [h4, ↓reduceIte] at h2
        have hmul := SetLike.mul_mem_graded
          (show CyclicGradRing.ofBase (H := H) a.p2 ∈ 𝒜 (n * gkDeg i - 4) from
            ⟨h2, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
              by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩)
          (SetLike.pow_mem_graded 2 (Z_hom_mem H 4))
        have heq : n * gkDeg i - 4 + 2 • wt5 4 = n * gkDeg i := by
          change n * gkDeg i - 4 + 4 = n * gkDeg i; omega
        rwa [heq] at hmul
      · simp only [h4, ↓reduceIte] at h2
        rw [h2, map_zero, zero_mul]; exact zero_mem _
    rw [secOf_congr hH k hU_Z ha_decomp _ (add_mem hp0_mem (add_mem hp1_mem hp2_mem)),
      secOf_add hH k hU_Z hp0_mem (add_mem hp1_mem hp2_mem),
      secOf_add hH k hU_Z hp1_mem hp2_mem, secOf_ofBase_eq_aeval hH k hU_Z a.p0 ha_mem.1]
    refine add_mem (haeval_mem a.p0) (add_mem ?_ ?_)
    · have h1 := ha_mem.2.1
      by_cases h2 : 2 ≤ n * gkDeg i
      · simp only [h2, ↓reduceIte] at h1
        have heq : n * gkDeg i - 2 + wt5 4 = n * gkDeg i := by
          change n * gkDeg i - 2 + 2 = n * gkDeg i; omega
        have hmul := secOf_mul hH k hU_Z
          (show CyclicGradRing.ofBase (H := H) a.p1 ∈ 𝒜 (n * gkDeg i - 2) from
            ⟨h1, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
              by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩)
          (Z_hom_mem H 4)
        have hsec : secOf hH k hU_Z (CyclicGradRing.ofBase a.p1 * Z_hom H 4) hp1_mem =
            MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU_Z j.castSucc) a.p1 * zSec hH k hU_Z 4 := by
          rw [← secOf_ofBase_eq_aeval hH k hU_Z a.p1 h1]
          exact (secOf_congr_deg hH k hU_Z heq.symm rfl _ _).trans hmul
        rw [hsec]; exact mul_mem (haeval_mem a.p1) hu_mem
      · simp only [h2, ↓reduceIte] at h1
        have hz : CyclicGradRing.ofBase (H := H) a.p1 * Z_hom H 4 = 0 := by rw [h1, map_zero, zero_mul]
        rw [secOf_congr hH k hU_Z hz _ (zero_mem _), secOf_zero]; exact zero_mem _
    · have h2 := ha_mem.2.2
      by_cases h4 : 4 ≤ n * gkDeg i
      · simp only [h4, ↓reduceIte] at h2
        have heq : n * gkDeg i - 4 + 2 • wt5 4 = n * gkDeg i := by
          change n * gkDeg i - 4 + 4 = n * gkDeg i; omega
        have hmul := secOf_mul hH k hU_Z
          (show CyclicGradRing.ofBase (H := H) a.p2 ∈ 𝒜 (n * gkDeg i - 4) from
            ⟨h2, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
              by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩)
          (SetLike.pow_mem_graded 2 (Z_hom_mem H 4))
        have hsec : secOf hH k hU_Z (CyclicGradRing.ofBase a.p2 * (Z_hom H 4) ^ 2) hp2_mem =
            MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU_Z j.castSucc) a.p2 * (zSec hH k hU_Z 4) ^ 2 := by
          change _ = _ * (secOf hH k hU_Z (Z_hom H 4) (Z_hom_mem H 4)) ^ 2
          rw [← secOf_ofBase_eq_aeval hH k hU_Z a.p2 h2, ← secOf_pow (hf := Z_hom_mem H 4)]
          exact (secOf_congr_deg hH k hU_Z heq.symm rfl _ _).trans hmul
        rw [hsec]; exact mul_mem (haeval_mem a.p2) (pow_mem hu_mem 2)
      · simp only [h4, ↓reduceIte] at h2
        have hz : CyclicGradRing.ofBase (H := H) a.p2 * (Z_hom H 4) ^ 2 = 0 := by rw [h2, map_zero, zero_mul]
        rw [secOf_congr hH k hU_Z hz _ (zero_mem _), secOf_zero]; exact zero_mem _
  -- Step 2: Construct the 3 surviving generators `{D(z_s) : s ≠ i, s ≠ k}`!
  have hcard3 : Fintype.card { s : Fin 5 // s ≠ i ∧ s ≠ k.castSucc } = 3 := by
    have hne := idxI_ne_idxK_castSucc α
    have : ∀ (a b : Fin 5), a ≠ b → Fintype.card { s : Fin 5 // s ≠ a ∧ s ≠ b } = 3 := by decide
    exact this i k.castSucc hne
  let e3 : Fin 3 → KaehlerDifferential K A := fun t =>
    KaehlerDifferential.D K A (zSec hH k hU_Z ((Fintype.equivFinOfCardEq hcard3).symm t).1)
  have hDz_span : ∀ s : Fin 5,
      KaehlerDifferential.D K A (zSec hH k hU_Z s) ∈ Submodule.span A (Set.range e3) := by
    have hother : ∀ s : Fin 5, s ≠ i →
        KaehlerDifferential.D K A (zSec hH k hU_Z s) ∈ Submodule.span A (Set.range e3) := by
      intro s hsi
      by_cases hsk : s = k.castSucc
      · subst hsk
        rw [zSec_self, Derivation.map_one_eq_zero]; exact zero_mem _
      · exact Submodule.subset_span ⟨Fintype.equivFinOfCardEq hcard3 ⟨s, hsi, hsk⟩, by
          simp [e3]⟩
    intro s
    by_cases hsi : s = i
    · subst hsi
      -- Express `D(z_i) = -(GInvSec i k) • ∑_{s ≠ i} G_s • D(z_s)` using `sum_GSec_dzSec`!
      have hrel := sum_GSec_dzSec hH k hU_Z
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun s : Fin 5 => GSec hH k hU_Z s • KaehlerDifferential.D K A (zSec hH k hU_Z s))
        (Finset.mem_univ i)
      rw [hrel] at hsplit
      have hGiD : GSec hH k hU_Z i • KaehlerDifferential.D K A (zSec hH k hU_Z i) =
          -(∑ s ∈ Finset.univ.erase i, GSec hH k hU_Z s • KaehlerDifferential.D K A (zSec hH k hU_Z s)) :=
        eq_neg_of_add_eq_zero_left hsplit
      have hDzi : KaehlerDifferential.D K A (zSec hH k hU_Z i) =
          -(GInvSec hH i k hU_gk • ∑ s ∈ Finset.univ.erase i,
              GSec hH k hU_Z s • KaehlerDifferential.D K A (zSec hH k hU_Z s)) := by
        rw [← smul_neg, ← hGiD, smul_smul, GInvSec_mul_GSec hH i k hU_gk, one_smul]
      rw [hDzi]
      exact neg_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s hs =>
        Submodule.smul_mem _ _ (hother s (Finset.ne_of_mem_erase hs))))
    · exact hother s hsi
  have hD_GInv : KaehlerDifferential.D K A (GInvSec hH i k hU_gk) ∈ Submodule.span A (Set.range e3) := by
    have hprod := congrArg (KaehlerDifferential.D K A) (GSec_mul_GInvSec hH i k hU_gk)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at hprod
    have hDgi : GSec hH k hU_Z i • KaehlerDifferential.D K A (GInvSec hH i k hU_gk) =
        -(GInvSec hH i k hU_gk • KaehlerDifferential.D K A (GSec hH k hU_Z i)) :=
      eq_neg_of_add_eq_zero_left hprod
    have hDGinv : KaehlerDifferential.D K A (GInvSec hH i k hU_gk) =
        -(GInvSec hH i k hU_gk ^ 2 • KaehlerDifferential.D K A (GSec hH k hU_Z i)) := by
      rw [pow_two, mul_smul, ← smul_neg, ← hDgi, smul_smul, GInvSec_mul_GSec hH i k hU_gk, one_smul]
    rw [hDGinv]
    refine neg_mem (Submodule.smul_mem _ _ ?_)
    -- `D(G_i)` is in the span of `{D(z_s)}`!
    by_cases hi4 : i.val < 4
    · have hi_eq : i = (⟨i.val, hi4⟩ : Fin 4).castSucc := Fin.ext rfl
      rw [hi_eq, GSec_castSucc, kaehler_D_aeval]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hDz_span j.castSucc)
    · have hi4' : i = 4 := Fin.ext (by omega)
      rw [hi4', GSec_last, (KaehlerDifferential.D K A).map_smul, kaehler_D_pow]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hDz_span 4))
  have hspan_top : Submodule.span A (Set.range e3) = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation]
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have ha_mem : a ∈ Algebra.adjoin K Sgen := by rw [hgen_top]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha_mem
    · rintro x (⟨s, rfl⟩ | rfl)
      · exact hDz_span s
      · exact hD_GInv
    · intro c; rw [Derivation.map_algebraMap]; exact zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro x y _ _ hx hy; rw [Derivation.leibniz]; exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  exact deRhamModule_four_eq_zero_of_three_gens e3 hspan_top ω

/-! ### 2E: Local `R`, `∂_s R`, `∂_s G_i`, Chain Rules & Closed Čech–de Rham 3-Cocycle -/

section Cocycle

variable {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)

/-- Local numerator `R_sec = R / x_k^6` on `U ≤ D_+(x_k)`. -/
def RSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) : Sec (sTH hH) U :=
  secOf hH k hU (R_hom H P4) (R_hom_mem H hP4)

/-- Local partial derivatives `(∂_s R)_sec = (∂_s R) / x_k^{6 - w_s}` on `U ≤ D_+(x_k)`. -/
def dRSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (s : Fin 5) :
    Sec (sTH hH) U :=
  secOf hH k hU (R_deriv H P4 s) (R_deriv_mem H hP4 s)

/-- Local second partial derivatives `(∂_s G_i)_sec = (∂_s G_i) / x_k^{6 - w_i - w_s}` on `U ≤ D_+(x_k)`. -/
def dGSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i s : Fin 5) :
    Sec (sTH hH) U :=
  secOf hH k hU (G_deriv H i s) (G_deriv_mem hH i s)

lemma dGSec_symm (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i s : Fin 5) :
    dGSec hH k hU i s = dGSec hH k hU s i := by
  unfold dGSec
  have hdeg : 6 - wt5 i - wt5 s = 6 - wt5 s - wt5 i := by omega
  exact secOf_congr_deg hH k hU hdeg (G_deriv_symm H i s) _ _

lemma RSec_eq_aeval_mul (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    RSec hH hP4 k hU =
      MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) P4 * zSec hH k hU 4 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  rw [← secOf_ofBase_eq_aeval hH k hU P4 hP4]
  have hmul := secOf_mul hH k hU
    (show CyclicGradRing.ofBase (H := H) P4 ∈ CyclicGradRing.grade K H 4 from
      ⟨hP4, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩)
    (Z_hom_mem H 4)
  exact hmul

lemma dRSec_castSucc (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (j : Fin 4) :
    dRSec hH hP4 k hU j.castSucc =
      MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv j P4) *
        zSec hH k hU 4 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  rw [← secOf_ofBase_eq_aeval hH k hU (MvPolynomial.pderiv j P4) (mv_pderiv_isHomogeneous hP4 j)]
  have hmul := secOf_mul hH k hU
    (show CyclicGradRing.ofBase (H := H) (MvPolynomial.pderiv j P4) ∈ CyclicGradRing.grade K H 3 from
      ⟨mv_pderiv_isHomogeneous hP4 j,
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩)
    (Z_hom_mem H 4)
  unfold dRSec
  have hdeg : 6 - wt5 j.castSucc = 3 + wt5 4 := by fin_cases j <;> decide
  exact (secOf_congr_deg hH k hU hdeg (R_deriv_castSucc H P4 j) _ _).trans hmul

lemma dRSec_last (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    dRSec hH hP4 k hU 4 =
      MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) P4 := by
  rw [← secOf_ofBase_eq_aeval hH k hU P4 hP4]
  unfold dRSec
  exact secOf_congr hH k hU (R_deriv_last H P4) _ _

theorem kaehler_D_RSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    KaehlerDifferential.D K (Sec (sTH hH) U) (RSec hH hP4 k hU) =
      ∑ s : Fin 5, dRSec hH hP4 k hU s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU s) := by
  rw [RSec_eq_aeval_mul, Derivation.leibniz, kaehler_D_aeval, Finset.smul_sum, Fin.sum_univ_five,
    Fin.sum_univ_four]
  change _ = dRSec hH hP4 k hU (0 : Fin 4).castSucc • _ + dRSec hH hP4 k hU (1 : Fin 4).castSucc • _ +
      dRSec hH hP4 k hU (2 : Fin 4).castSucc • _ + dRSec hH hP4 k hU (3 : Fin 4).castSucc • _ +
      dRSec hH hP4 k hU 4 • _
  simp only [dRSec_castSucc, dRSec_last, smul_smul, mul_comm (zSec hH k hU 4)]
  abel

theorem kaehler_D_GSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5) :
    KaehlerDifferential.D K (Sec (sTH hH) U) (GSec hH k hU i) =
      ∑ s : Fin 5, dGSec hH k hU i s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU s) := by
  by_cases hi : i.val < 4
  · let i' : Fin 4 := ⟨i.val, hi⟩
    have hi_eq : i = i'.castSucc := Fin.ext rfl
    rw [hi_eq, GSec_castSucc, kaehler_D_aeval, Fin.sum_univ_five, Fin.sum_univ_four]
    have h4 : dGSec hH k hU i'.castSucc 4 = 0 := by
      unfold dGSec
      have hz : G_deriv H i'.castSucc 4 = 0 := by simp [G_deriv, i'.isLt]
      exact (secOf_congr hH k hU hz _ (zero_mem _)).trans (secOf_zero hH k hU _)
    have hcs : ∀ j : Fin 4, dGSec hH k hU i'.castSucc j.castSucc =
        MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc)
          (MvPolynomial.pderiv j (MvPolynomial.pderiv i' H)) := fun j => by
      rw [← secOf_ofBase_eq_aeval hH k hU _ (mv_pderiv_isHomogeneous (mv_pderiv_isHomogeneous hH i') j)]
      unfold dGSec
      have hwt_cs : ∀ t : Fin 4, wt5 t.castSucc = 1 := by decide
      have hdeg : 6 - wt5 i'.castSucc - wt5 j.castSucc = 4 := by
        rw [hwt_cs i', hwt_cs j]
      have heq : G_deriv H i'.castSucc j.castSucc =
          CyclicGradRing.ofBase (MvPolynomial.pderiv j (MvPolynomial.pderiv i' H)) := by
        simp [G_deriv, i'.isLt, j.isLt]
      exact secOf_congr_deg hH k hU hdeg heq _ _
    change _ = dGSec hH k hU i'.castSucc (0 : Fin 4).castSucc • _ +
        dGSec hH k hU i'.castSucc (1 : Fin 4).castSucc • _ +
        dGSec hH k hU i'.castSucc (2 : Fin 4).castSucc • _ +
        dGSec hH k hU i'.castSucc (3 : Fin 4).castSucc • _ +
        dGSec hH k hU i'.castSucc 4 • _
    rw [h4, zero_smul, add_zero, hcs 0, hcs 1, hcs 2, hcs 3]
    rfl
  · have hi4 : i = 4 := Fin.ext (by omega)
    subst hi4
    rw [GSec_last, (KaehlerDifferential.D K (Sec (sTH hH) U)).map_smul, kaehler_D_pow, Fin.sum_univ_five]
    have hz : ∀ j : Fin 4, dGSec hH k hU 4 j.castSucc = 0 := fun j => by
      unfold dGSec
      have hne : j.castSucc ≠ 4 := Fin.castSucc_ne_last j
      have h0 : G_deriv H 4 j.castSucc = 0 := by simp [G_deriv, hne]
      exact (secOf_congr hH k hU h0 _ (zero_mem _)).trans (secOf_zero hH k hU _)
    have h4 : dGSec hH k hU 4 4 = (6 : K) • zSec hH k hU 4 := by
      let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
      unfold dGSec zSec
      have hdeg : 6 - wt5 (4 : Fin 5) - wt5 (4 : Fin 5) = wt5 (4 : Fin 5) := by decide
      have heq : G_deriv H 4 4 = (6 : K) • Z_hom H 4 := by simp [G_deriv, Z_hom_last]
      exact (secOf_congr_deg hH k hU hdeg heq _ ((CyclicGradRing.grade K H _).smul_mem 6 (Z_hom_mem H 4))).trans
        (secOf_smul hH k hU (6 : K) (Z_hom_mem H 4))
    change _ = dGSec hH k hU 4 (0 : Fin 4).castSucc • _ + dGSec hH k hU 4 (1 : Fin 4).castSucc • _ +
        dGSec hH k hU 4 (2 : Fin 4).castSucc • _ + dGSec hH k hU 4 (3 : Fin 4).castSucc • _ +
        dGSec hH k hU 4 4 • _
    have hcoeff : (3 : K) • (((2 : ℕ) : Sec (sTH hH) U) * zSec hH k hU 4) = (6 : K) • zSec hH k hU 4 := by
      rw [Nat.cast_ofNat, Algebra.smul_def, Algebra.smul_def, map_ofNat, map_ofNat]; ring
    rw [hz 0, hz 1, hz 2, hz 3, h4, zero_smul, zero_smul, zero_smul, zero_smul,
      zero_add, zero_add, zero_add, zero_add, show (2 : ℕ) - 1 = 1 by decide, pow_one,
      ← IsScalarTower.smul_assoc, hcoeff]

theorem euler_RSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    ∑ s : Fin 5, (wt5 s : Sec (sTH hH) U) * zSec hH k hU s * dRSec hH hP4 k hU s =
      (6 : Sec (sTH hH) U) * RSec hH hP4 k hU := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hprod_mem : ∀ s : Fin 5, Z_hom H s * R_deriv H P4 s ∈ CyclicGradRing.grade K H 6 := fun s => by
    have h1 := SetLike.mul_mem_graded (Z_hom_mem H s) (R_deriv_mem H hP4 s)
    have hsum : wt5 s + (6 - wt5 s) = 6 := by have := wt5_le_two s; omega
    rwa [hsum] at h1
  have hmem : ∀ s : Fin 5,
      ((wt5 s : ℕ) : K) • (Z_hom H s * R_deriv H P4 s) ∈ CyclicGradRing.grade K H 6 := fun s =>
    (CyclicGradRing.grade K H 6).smul_mem _ (hprod_mem s)
  have h6 := secOf_congr hH k hU (euler_R_hom H hP4) (sum_mem fun s _ => hmem s)
    ((CyclicGradRing.grade K H 6).smul_mem (6 : K) (R_hom_mem H hP4))
  rw [secOf_sum (hf := hmem), secOf_smul hH k hU (6 : K) (R_hom_mem H hP4), Algebra.smul_def, map_ofNat] at h6
  change _ = (6 : Sec (sTH hH) U) * secOf hH k hU (R_hom H P4) (R_hom_mem H hP4)
  rw [← h6]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [secOf_smul hH k hU ((wt5 s : ℕ) : K) (hprod_mem s)]
  have hsum : wt5 s + (6 - wt5 s) = 6 := by have := wt5_le_two s; omega
  have hmul : secOf hH k hU (Z_hom H s * R_deriv H P4 s) (hprod_mem s) =
      zSec hH k hU s * dRSec hH hP4 k hU s :=
    (secOf_congr_deg hH k hU hsum.symm rfl (hprod_mem s)
      (SetLike.mul_mem_graded (Z_hom_mem H s) (R_deriv_mem H hP4 s))).trans
      (secOf_mul hH k hU (Z_hom_mem H s) (R_deriv_mem H hP4 s))
  rw [hmul, Algebra.smul_def, map_natCast, mul_assoc]

theorem euler_dGSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5) :
    ∑ s : Fin 5, (wt5 s : Sec (sTH hH) U) * zSec hH k hU s * dGSec hH k hU i s =
      ((6 - wt5 i : ℕ) : Sec (sTH hH) U) * GSec hH k hU i := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hprod_mem : ∀ s : Fin 5, Z_hom H s * G_deriv H i s ∈ CyclicGradRing.grade K H (6 - wt5 i) := fun s => by
    have h1 := SetLike.mul_mem_graded (Z_hom_mem H s) (G_deriv_mem hH i s)
    have hsum : wt5 s + (6 - wt5 i - wt5 s) = 6 - wt5 i := by
      have := wt5_le_two i; have := wt5_le_two s; omega
    rwa [hsum] at h1
  have hmem : ∀ s : Fin 5,
      ((wt5 s : ℕ) : K) • (Z_hom H s * G_deriv H i s) ∈ CyclicGradRing.grade K H (6 - wt5 i) := fun s =>
    (CyclicGradRing.grade K H (6 - wt5 i)).smul_mem _ (hprod_mem s)
  have hE := secOf_congr hH k hU (euler_G_deriv hH i) (sum_mem fun s _ => hmem s)
    ((CyclicGradRing.grade K H (6 - wt5 i)).smul_mem _ (G_hom_mem hH i))
  rw [secOf_sum (hf := hmem), secOf_smul hH k hU ((6 - wt5 i : ℕ) : K) (G_hom_mem hH i), Algebra.smul_def, map_natCast] at hE
  change _ = ((6 - wt5 i : ℕ) : Sec (sTH hH) U) * secOf hH k hU (G_hom H i) (G_hom_mem hH i)
  rw [← hE]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [secOf_smul hH k hU ((wt5 s : ℕ) : K) (hprod_mem s)]
  have hsum : wt5 s + (6 - wt5 i - wt5 s) = 6 - wt5 i := by
    have := wt5_le_two i; have := wt5_le_two s; omega
  have hmul : secOf hH k hU (Z_hom H s * G_deriv H i s) (hprod_mem s) =
      zSec hH k hU s * dGSec hH k hU i s :=
    (secOf_congr_deg hH k hU hsum.symm rfl (hprod_mem s)
      (SetLike.mul_mem_graded (Z_hom_mem H s) (G_deriv_mem hH i s))).trans
      (secOf_mul hH k hU (Z_hom_mem H s) (G_deriv_mem hH i s))
  rw [hmul, Algebra.smul_def, map_natCast, mul_assoc]

/-- Local `(3, 0)`-form `τ_i` on `U ≤ D_+(G_i · x_k)`:
`τ_i = -((∂_i R) G_i^{-2} - R (∂_i G_i) G_i^{-3}) • Φ_i(z, dz)`. -/
def tauSec (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    deRhamSec (sTH hH) U 3 :=
  let hUZ := hU.trans (basicOpen_gk_le_Z hH i k)
  let gi := GInvSec hH i k hU
  let coeff : Sec (sTH hH) U :=
    -(dRSec hH hP4 k hUZ i * gi ^ 2 - RSec hH hP4 k hUZ * dGSec hH k hUZ i i * gi ^ 3)
  coeff • PhiForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZ s)) i

/-- Local `(2, 1)`-form `ω_{ij}` on `U ≤ D_+(G_i · x_k) ⊓ D_+(G_j · x_k)`:
`ω_{ij} = -(R G_i^{-1} G_j^{-1}) • Θ_{ij}(z, dz)`. -/
def omegaSec (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc)) :
    deRhamSec (sTH hH) U 2 :=
  let hUZ := hUi.trans (basicOpen_gk_le_Z hH i k)
  let coeff : Sec (sTH hH) U := -(RSec hH hP4 k hUZ * GInvSec hH i k hUi * GInvSec hH j k hUj)
  coeff • ThetaForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZ s)) i j

lemma tauSec_res (i : Fin 5) (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    deRhamSecRes (sTH hH) hVU 3 (tauSec hH hP4 i k hU) = tauSec hH hP4 i k (hVU.trans hU) := by
  unfold tauSec
  rw [deRhamSecRes, deRhamMap_smul, deRhamMap_PhiForm]
  have hres_z : (secRes (sTH hH) hVU) ∘ zSec hH k (hU.trans (basicOpen_gk_le_Z hH i k)) =
      zSec hH k ((hVU.trans hU).trans (basicOpen_gk_le_Z hH i k)) :=
    funext fun s => zSec_res hH k hVU _ s
  have hres_Dz : (kaehlerMap (secRes (sTH hH) hVU)) ∘
      (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k (hU.trans (basicOpen_gk_le_Z hH i k)) s)) =
      fun s => KaehlerDifferential.D K (Sec (sTH hH) V) (zSec hH k ((hVU.trans hU).trans (basicOpen_gk_le_Z hH i k)) s) :=
    funext fun s => by simp only [Function.comp_apply, kaehlerMap_D, zSec_res]
  rw [hres_z, hres_Dz]
  congr 1

lemma omegaSec_res (i j : Fin 5) (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc)) :
    deRhamSecRes (sTH hH) hVU 2 (omegaSec hH hP4 i j k hUi hUj) =
      omegaSec hH hP4 i j k (hVU.trans hUi) (hVU.trans hUj) := by
  unfold omegaSec
  rw [deRhamSecRes, deRhamMap_smul, deRhamMap_ThetaForm]
  have hres_z : (secRes (sTH hH) hVU) ∘ zSec hH k (hUi.trans (basicOpen_gk_le_Z hH i k)) =
      zSec hH k ((hVU.trans hUi).trans (basicOpen_gk_le_Z hH i k)) :=
    funext fun s => zSec_res hH k hVU _ s
  have hres_Dz : (kaehlerMap (secRes (sTH hH) hVU)) ∘
      (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k (hUi.trans (basicOpen_gk_le_Z hH i k)) s)) =
      fun s => KaehlerDifferential.D K (Sec (sTH hH) V) (zSec hH k ((hVU.trans hUi).trans (basicOpen_gk_le_Z hH i k)) s) :=
    funext fun s => by simp only [Function.comp_apply, kaehlerMap_D, zSec_res]
  rw [hres_z, hres_Dz]
  congr 1

/-- Helper: chart change of `GInvSec i k` vs `GInvSec i l`:
`GInvSec i k = λ^{6 - w_i} * GInvSec i l` where `λ = x_k / x_l`. -/
lemma GInvSec_chart_change (i : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H l.castSucc)) :
    GInvSec hH i k hUk =
      (secOf hH l (hUl.trans (basicOpen_gk_le_Z hH i l)) (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)) ^ (6 - wt5 i) *
        GInvSec hH i l hUl := by
  let hUZk := hUk.trans (basicOpen_gk_le_Z hH i k)
  let hUZl := hUl.trans (basicOpen_gk_le_Z hH i l)
  let lam := secOf hH l hUZl (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)
  have hG : GSec hH l hUZl i = lam ^ (6 - wt5 i) * GSec hH k hUZk i :=
    secOf_chart_change hH k l hUZk hUZl (G_hom H i) (G_hom_mem hH i)
  calc
    GInvSec hH i k hUk
      = GInvSec hH i k hUk * (GSec hH l hUZl i * GInvSec hH i l hUl) := by
          rw [GSec_mul_GInvSec hH i l hUl, mul_one]
    _ = GInvSec hH i k hUk * (lam ^ (6 - wt5 i) * GSec hH k hUZk i * GInvSec hH i l hUl) := by
          rw [hG]
    _ = (GInvSec hH i k hUk * GSec hH k hUZk i) * (lam ^ (6 - wt5 i) * GInvSec hH i l hUl) := by
          ring
    _ = lam ^ (6 - wt5 i) * GInvSec hH i l hUl := by
          rw [GInvSec_mul_GSec hH i k hUk, one_mul]

/-- Helper: chart change of `D(zSec l s)` in terms of `D(zSec k s)` and `D(lam)`. -/
private lemma DzSec_chart_change (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H l.castSucc)) (s : Fin 5) :
    let lam := secOf hH l hUl (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)
    KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH l hUl s) =
      lam ^ wt5 s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUk s) +
        ((wt5 s : Sec (sTH hH) U) * zSec hH k hUk s * lam ^ (wt5 s - 1)) •
          KaehlerDifferential.D K (Sec (sTH hH) U) lam := by
  intro lam
  have hz : zSec hH l hUl s = lam ^ wt5 s * zSec hH k hUk s :=
    secOf_chart_change hH k l hUk hUl (Z_hom H s) (Z_hom_mem H s)
  rw [hz, Derivation.leibniz, kaehler_D_pow, smul_smul]
  congr 1
  congr 1; ring

/-- Chart-change invariance of `tauSec` via **(L1a)**! -/
theorem tauSec_chart_change (i : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H l.castSucc)) :
    tauSec hH hP4 i l hUl = tauSec hH hP4 i k hUk := by
  let hUZk := hUk.trans (basicOpen_gk_le_Z hH i k)
  let hUZl := hUl.trans (basicOpen_gk_le_Z hH i l)
  let lam := secOf hH l hUZl (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)
  have hPhi : PhiForm (zSec hH l hUZl)
        (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH l hUZl s)) i =
      lam ^ (6 - wt5 i) • PhiForm (zSec hH k hUZk)
        (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZk s)) i := by
    have hz : zSec hH l hUZl = fun s => lam ^ wt5 s * zSec hH k hUZk s :=
      funext fun s => secOf_chart_change hH k l hUZk hUZl (Z_hom H s) (Z_hom_mem H s)
    have hDz : (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH l hUZl s)) =
        fun s => lam ^ wt5 s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZk s) +
          ((wt5 s : Sec (sTH hH) U) * zSec hH k hUZk s * lam ^ (wt5 s - 1)) •
            KaehlerDifferential.D K (Sec (sTH hH) U) lam :=
      funext fun s => DzSec_chart_change hH k l hUZk hUZl s
    rw [hDz, hz]
    exact PhiForm_scale _ _ lam _ i
  have hR : RSec hH hP4 l hUZl = lam ^ 6 * RSec hH hP4 k hUZk :=
    secOf_chart_change hH k l hUZk hUZl (R_hom H P4) (R_hom_mem H hP4)
  have hdR : dRSec hH hP4 l hUZl i = lam ^ (6 - wt5 i) * dRSec hH hP4 k hUZk i :=
    secOf_chart_change hH k l hUZk hUZl (R_deriv H P4 i) (R_deriv_mem H hP4 i)
  have hdG : dGSec hH l hUZl i i = lam ^ (6 - wt5 i - wt5 i) * dGSec hH k hUZk i i :=
    secOf_chart_change hH k l hUZk hUZl (G_deriv H i i) (G_deriv_mem hH i i)
  have hGi := GInvSec_chart_change hH i k l hUk hUl
  -- Note `lam` is invertible on `U`, and in fact ALL powers of `lam` group into `(lam^{6-w_i} * GInv_l)^n = GInv_k^n`!
  unfold tauSec
  dsimp only
  rw [hPhi, smul_smul, hR, hdR, hdG, hGi]
  congr 1
  have hwi := wt5_le_two i
  have hexp : 6 + (6 - wt5 i - wt5 i) + (6 - wt5 i) = 3 * (6 - wt5 i) := by omega
  have h1 : lam ^ 6 * lam ^ (6 - wt5 i - wt5 i) * lam ^ (6 - wt5 i) = (lam ^ (6 - wt5 i)) ^ 3 := by
    rw [← pow_add, ← pow_add, hexp, ← pow_mul, mul_comm]
  linear_combination (RSec hH hP4 k hUZk * dGSec hH k hUZk i i * GInvSec hH i l hUl ^ 3) * h1

/-- Chart-change invariance of `omegaSec` via **(L1b)**! -/
theorem omegaSec_chart_change (i j : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUik : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUjk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
    (hUil : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H l.castSucc))
    (hUjl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H l.castSucc)) :
    omegaSec hH hP4 i j l hUil hUjl = omegaSec hH hP4 i j k hUik hUjk := by
  let hUZk := hUik.trans (basicOpen_gk_le_Z hH i k)
  let hUZl := hUil.trans (basicOpen_gk_le_Z hH i l)
  let lam := secOf hH l hUZl (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)
  have hTheta : ThetaForm (zSec hH l hUZl)
        (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH l hUZl s)) i j =
      lam ^ (6 - wt5 i - wt5 j) • ThetaForm (zSec hH k hUZk)
        (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZk s)) i j := by
    have hz : zSec hH l hUZl = fun s => lam ^ wt5 s * zSec hH k hUZk s :=
      funext fun s => secOf_chart_change hH k l hUZk hUZl (Z_hom H s) (Z_hom_mem H s)
    have hDz : (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH l hUZl s)) =
        fun s => lam ^ wt5 s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZk s) +
          ((wt5 s : Sec (sTH hH) U) * zSec hH k hUZk s * lam ^ (wt5 s - 1)) •
            KaehlerDifferential.D K (Sec (sTH hH) U) lam :=
      funext fun s => DzSec_chart_change hH k l hUZk hUZl s
    rw [hDz, hz]
    exact ThetaForm_scale _ _ lam _ i j
  have hR : RSec hH hP4 l hUZl = lam ^ 6 * RSec hH hP4 k hUZk :=
    secOf_chart_change hH k l hUZk hUZl (R_hom H P4) (R_hom_mem H hP4)
  have hGi := GInvSec_chart_change hH i k l hUik hUil
  have hGj := GInvSec_chart_change hH j k l hUjk hUjl
  unfold omegaSec
  dsimp only
  rw [hTheta, smul_smul, hR, hGi, hGj]
  congr 1
  have hwi := wt5_le_two i; have hwj := wt5_le_two j
  have hexp : 6 + (6 - wt5 i - wt5 j) = (6 - wt5 i) + (6 - wt5 j) := by omega
  have h1 : lam ^ 6 * lam ^ (6 - wt5 i - wt5 j) = lam ^ (6 - wt5 i) * lam ^ (6 - wt5 j) := by
    rw [← pow_add, hexp, pow_add]
  linear_combination -(RSec hH hP4 k hUZk * GInvSec hH i l hUil * GInvSec hH j l hUjl) * h1

/-- Helper: `U ≤ D_+(G_j * x_l) ⊓ D_+(x_k) ⟹ U ≤ D_+(G_j * x_k)`! -/
lemma le_basicOpen_gk_of_le (j : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUjl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H l.castSucc))
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    letI := CyclicGradRing.gradedRing hH
    U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  intro x hx
  rw [Proj.mem_basicOpen]
  intro hmem
  rcases x.isPrime.mem_or_mem hmem with h1 | h2
  · exact (Proj.mem_basicOpen _ _ x).mp (hUjl hx) (Ideal.mul_mem_right _ _ h1)
  · exact (Proj.mem_basicOpen _ _ x).mp (hUk hx) h2

/-- **The Carlson–Griffiths Čech–de Rham 3-cochain** `omegaR_cochain = (ω_{ij}, τ_i)` on `cov16`! -/
def omegaR_cochain (h6 : IsUnit (6 : K)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    (cechDeRhamBicomplex (sTH hH) (cov16 hH h6 hSmooth)).totObj 3 :=
  fun p q _ =>
    match p, q with
    | 3, 0 => fun α =>
        tauSec hH hP4 (idxI (α 0)) (idxK (α 0)) (opensInter_le _ α 0)
    | 2, 1 => fun α =>
        have h0 := opensInter_le (cov16 hH h6 hSmooth).open_ α 0
        have h1 := opensInter_le (cov16 hH h6 hSmooth).open_ α 1
        have h1k := le_basicOpen_gk_of_le hH (idxI (α 1)) (idxK (α 0)) (idxK (α 1)) h1
          (h0.trans (basicOpen_gk_le_Z hH (idxI (α 0)) (idxK (α 0))))
        omegaSec hH hP4 (idxI (α 0)) (idxI (α 1)) (idxK (α 0)) h0 h1k
    | _, _ => 0

/-- Abstract commutative-algebra identity for the `(2, 2)` cocycle condition `dV(ω) = 0`. -/
private lemma omega_cocycle_alg {A : Type*} [CommRing A] [Algebra K A]
    {z G : Fin 5 → A} (heuler : ∑ s : Fin 5, (wt5 s : A) * z s * G s = 0)
    (hd : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (i j r : Fin 5) (R gi gj gr : A)
    (hi : gi * G i = 1) (hj : gj * G j = 1) (hr : gr * G r = 1) :
    (-(R * gj * gr)) • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) j r +
    -((-(R * gi * gr)) • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i r) +
    (-(R * gi * gj)) • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j = 0 := by
  have hcoc := ThetaForm_cocycle (K := K) heuler hd i j r
  have hscaled := congrArg (fun x => (-(R * gi * gj * gr)) • x) hcoc
  rw [smul_zero, smul_add, smul_sub, smul_smul, smul_smul, smul_smul] at hscaled
  have hmul_i : -(R * gi * gj * gr) * G i = -(R * gj * gr) := by
    linear_combination -(R * gj * gr) * hi
  have hmul_j : -(R * gi * gj * gr) * G j = -(R * gi * gr) := by
    linear_combination -(R * gi * gr) * hj
  have hmul_r : -(R * gi * gj * gr) * G r = -(R * gi * gj) := by
    linear_combination -(R * gi * gj) * hr
  rw [hmul_i, hmul_j, hmul_r] at hscaled
  rwa [← sub_eq_add_neg]

/-- Abstract commutative-algebra identity for the `(3, 1)` cocycle condition `d(ω_{ij}) = τ_j - τ_i`. -/
private lemma omega_dH_tau_alg {A : Type*} [CommRing A] [Algebra K A]
    {z G : Fin 5 → A} (heuler : ∑ s : Fin 5, (wt5 s : A) * z s * G s = 0)
    (hd : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (i j : Fin 5) (R gi gj : A) (dR : Fin 5 → A) (dG : Fin 5 → Fin 5 → A)
    (hgi : G i * gi = 1) (hgj : G j * gj = 1)
    (hDR : KaehlerDifferential.D K A R = ∑ s : Fin 5, dR s • KaehlerDifferential.D K A (z s))
    (hDGi : KaehlerDifferential.D K A (G i) = ∑ s : Fin 5, dG i s • KaehlerDifferential.D K A (z s))
    (hDGj : KaehlerDifferential.D K A (G j) = ∑ s : Fin 5, dG j s • KaehlerDifferential.D K A (z s))
    (heuler_R : ∑ s : Fin 5, (wt5 s : A) * z s * dR s = (6 : A) * R)
    (heuler_Gi : ∑ s : Fin 5, (wt5 s : A) * z s * dG i s = ((6 - wt5 i : ℕ) : A) * G i)
    (heuler_Gj : ∑ s : Fin 5, (wt5 s : A) * z s * dG j s = ((6 - wt5 j : ℕ) : A) * G j)
    (hsymm : dG i j = dG j i) :
    deRhamDiff K A 2 ((-(R * gi * gj)) • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j) =
    (-(dR j * gj ^ 2 - R * dG j j * gj ^ 3)) • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) j -
    (-(dR i * gi ^ 2 - R * dG i i * gi ^ 3)) • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i := by
  have hgi' : gi * G i = 1 := by rwa [mul_comm]
  have hgj' : gj * G j = 1 := by rwa [mul_comm]
  let f : A := -(R * gi * gj)
  let fs : Fin 5 → A := fun s =>
    -(dR s * gi * gj - R * dG i s * gi ^ 2 * gj - R * dG j s * gi * gj ^ 2)
  have hDgi : KaehlerDifferential.D K A gi =
      -(gi ^ 2 • ∑ s : Fin 5, dG i s • KaehlerDifferential.D K A (z s)) := by
    have hprod := congrArg (KaehlerDifferential.D K A) hgi
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hDGi] at hprod
    have h1' : G i • KaehlerDifferential.D K A gi =
        -(gi • ∑ s : Fin 5, dG i s • KaehlerDifferential.D K A (z s)) :=
      eq_neg_of_add_eq_zero_left hprod
    rw [pow_two, mul_smul, ← smul_neg, ← h1', smul_smul, hgi', one_smul]
  have hDgj : KaehlerDifferential.D K A gj =
      -(gj ^ 2 • ∑ s : Fin 5, dG j s • KaehlerDifferential.D K A (z s)) := by
    have hprod := congrArg (KaehlerDifferential.D K A) hgj
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hDGj] at hprod
    have h1' : G j • KaehlerDifferential.D K A gj =
        -(gj • ∑ s : Fin 5, dG j s • KaehlerDifferential.D K A (z s)) :=
      eq_neg_of_add_eq_zero_left hprod
    rw [pow_two, mul_smul, ← smul_neg, ← h1', smul_smul, hgj', one_smul]
  have hdf : KaehlerDifferential.D K A f = ∑ s : Fin 5, fs s • KaehlerDifferential.D K A (z s) := by
    dsimp only [f]
    rw [map_neg, Derivation.leibniz, Derivation.leibniz, hDgi, hDgj, hDR]
    simp only [smul_add, smul_neg, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [fs]
    simp only [← neg_smul, ← add_smul]
    exact congrArg (· • KaehlerDifferential.D K A (z s)) (by ring)
  have heuler_f : ((6 - wt5 i - wt5 j : ℕ) : A) * f +
      ∑ s : Fin 5, (wt5 s : A) * z s * fs s = 0 := by
    have hsplit : ∑ s : Fin 5, (wt5 s : A) * z s * fs s =
        -( (∑ s : Fin 5, (wt5 s : A) * z s * dR s) * gi * gj -
           R * (∑ s : Fin 5, (wt5 s : A) * z s * dG i s) * gi ^ 2 * gj -
           R * (∑ s : Fin 5, (wt5 s : A) * z s * dG j s) * gi * gj ^ 2 ) := by
      simp only [fs, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, heuler_R, heuler_Gi, heuler_Gj]
    have hwi := wt5_le_two i; have hwj := wt5_le_two j
    have hcast : ((6 - wt5 i - wt5 j : ℕ) : A) + 6 = ((6 - wt5 i : ℕ) : A) + ((6 - wt5 j : ℕ) : A) := by
      have hnat' : (6 - wt5 i - wt5 j) + 6 = (6 - wt5 i) + (6 - wt5 j) := by omega
      have h1 := congrArg (Nat.cast (R := A)) hnat'
      push_cast at h1; exact h1
    have hgi2 : G i * gi ^ 2 = gi := by linear_combination gi * hgi
    have hgj2 : G j * gj ^ 2 = gj := by linear_combination gj * hgj
    linear_combination (-(R * gi * gj)) * hcast + (R * ((6 - wt5 i : ℕ) : A) * gj) * hgi2 +
      (R * ((6 - wt5 j : ℕ) : A) * gi) * hgj2
  rw [deRhamDiff_smul_ThetaForm z i j f fs hdf heuler_f]
  have hglue : gi • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i =
      gj • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) j := by
    have hg0 := PhiForm_glue (K := K) heuler hd i j
    have h1' := congrArg (fun x => (gi * gj) • x) hg0
    simp only [smul_smul] at h1'
    have hL : gi * gj * G j = gi := by linear_combination gi * hgj'
    have hR : gi * gj * G i = gj := by linear_combination gj * hgi'
    rw [hL, hR] at h1'; exact h1'
  let Φi := PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i
  let Φj := PhiForm z (fun s => KaehlerDifferential.D K A (z s)) j
  let Ω := gi • Φi
  have hΩj : gj • Φj = Ω := hglue.symm
  have h1 : fs j • Φi = (-(dR j * gj - R * dG i j * gi * gj - R * dG j j * gj ^ 2)) • Ω := by
    dsimp only [fs, Ω]; rw [smul_smul]; exact congrArg (· • Φi) (by ring)
  have h2 : fs i • Φj = (-(dR i * gi - R * dG i i * gi ^ 2 - R * dG j i * gi * gj)) • Ω := by
    dsimp only [fs]; rw [← hΩj, smul_smul]; exact congrArg (· • Φj) (by ring)
  have hτj : (-(dR j * gj ^ 2 - R * dG j j * gj ^ 3)) • Φj =
      (-(dR j * gj - R * dG j j * gj ^ 2)) • Ω := by
    rw [← hΩj, smul_smul]; exact congrArg (· • Φj) (by ring)
  have hτi : (-(dR i * gi ^ 2 - R * dG i i * gi ^ 3)) • Φi =
      (-(dR i * gi - R * dG i i * gi ^ 2)) • Ω := by
    dsimp only [Ω]; rw [smul_smul]; exact congrArg (· • Φi) (by ring)
  rw [h1, h2, hτj, hτi]
  have hcoeff :
      -(dR j * gj - R * dG i j * gi * gj - R * dG j j * gj ^ 2) -
      -(dR i * gi - R * dG i i * gi ^ 2 - R * dG j i * gi * gj) =
      -(dR j * gj - R * dG j j * gj ^ 2) -
      -(dR i * gi - R * dG i i * gi ^ 2) := by
    rw [hsymm]; ring
  exact (sub_smul _ _ Ω).symm.trans ((congrArg (· • Ω) hcoeff).trans (sub_smul _ _ Ω))

lemma omegaSec_eq_with_hUZ (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
    (hUZ : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    (omegaSec hH hP4 i j k hUi hUj : deRhamModule K (Sec (sTH hH) U) 2) =
      (-(RSec hH hP4 k hUZ * GInvSec hH i k hUi * GInvSec hH j k hUj)) •
        ThetaForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZ s)) i j := rfl

private lemma tauSec_eq_with_hUZ (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUZ : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    (tauSec hH hP4 i k hUi : deRhamModule K (Sec (sTH hH) U) 3) =
      (-(dRSec hH hP4 k hUZ i * GInvSec hH i k hUi ^ 2 -
        RSec hH hP4 k hUZ * dGSec hH k hUZ i i * GInvSec hH i k hUi ^ 3)) •
        PhiForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZ s)) i := rfl

private lemma cechDeRham_totD_zero_succ_apply {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (n q : ℕ) (h : PLift (0 + (q + 1) = n + 1))
    (x : (cechDeRhamBicomplex sX cov).totObj n) (α : Fin (q + 1 + 1) → Fin cov.m) :
    (cechDeRhamBicomplex sX cov).totD n x 0 (q + 1) h α =
      ∑ m : Fin (q + 1 + 1), (-1 : ℤ) ^ m.1 •
        deRhamSecRes sX (opensInter_le_face cov.open_ α m) 0
          (x 0 q ⟨by have := h.down; omega⟩ (α ∘ m.succAbove)) := by
  rw [KBicomplex.totD_zero_succ]; rfl

private lemma cechDeRham_totD_succ_succ_apply {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (n p q : ℕ) (h : PLift ((p + 1) + (q + 1) = n + 1))
    (x : (cechDeRhamBicomplex sX cov).totObj n) (α : Fin (q + 1 + 1) → Fin cov.m) :
    (cechDeRhamBicomplex sX cov).totD n x (p + 1) (q + 1) h α =
      deRhamDiff K (Sec sX (cov.inter α)) p (x p (q + 1) ⟨by have := h.down; omega⟩ α) +
      (-1 : ℤ) ^ (p + 1) •
        (∑ m : Fin (q + 1 + 1), (-1 : ℤ) ^ m.1 •
          deRhamSecRes sX (opensInter_le_face cov.open_ α m) (p + 1)
            (x (p + 1) q ⟨by have := h.down; omega⟩ (α ∘ m.succAbove))) := by
  rw [KBicomplex.totD_succ_succ]; rfl

private lemma cechDeRham_totD_succ_zero_apply {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (n p : ℕ) (h : PLift ((p + 1) + 0 = n + 1))
    (x : (cechDeRhamBicomplex sX cov).totObj n) (α : Fin 1 → Fin cov.m) :
    (cechDeRhamBicomplex sX cov).totD n x (p + 1) 0 h α =
      deRhamDiff K (Sec sX (cov.inter α)) p (x p 0 ⟨by have := h.down; omega⟩ α) := by
  rw [KBicomplex.totD_succ_zero]; rfl

private lemma cechDeRham_totD_0_4_eq_zero {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX cov).totObj 3) (α : Fin 5 → Fin cov.m)
    (h03 : ∀ β, x 0 3 ⟨by omega⟩ β = 0) :
    (cechDeRhamBicomplex sX cov).totD 3 x 0 4 ⟨rfl⟩ α = 0 := by
  rw [cechDeRham_totD_zero_succ_apply sX cov 3 3 ⟨rfl⟩ x α]
  exact Finset.sum_eq_zero fun m _ => by rw [h03, map_zero, zsmul_zero]

private lemma cechDeRham_totD_1_3_eq_zero {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX cov).totObj 3) (α : Fin 4 → Fin cov.m)
    (h03 : x 0 3 ⟨by omega⟩ α = 0) (h12 : ∀ β, x 1 2 ⟨by omega⟩ β = 0) :
    (cechDeRhamBicomplex sX cov).totD 3 x 1 3 ⟨rfl⟩ α = 0 := by
  rw [cechDeRham_totD_succ_succ_apply sX cov 3 0 2 ⟨rfl⟩ x α, h03, map_zero, zero_add]
  have hs : (∑ m : Fin 4, (-1 : ℤ) ^ m.1 •
      deRhamSecRes sX (opensInter_le_face cov.open_ α m) 1 (x 1 2 ⟨by omega⟩ (α ∘ m.succAbove))) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [h12, map_zero, zsmul_zero]
  rw [hs, zsmul_zero]

private lemma cechDeRham_totD_2_2_eq_zero {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX cov).totObj 3) (α : Fin 3 → Fin cov.m)
    (h12 : x 1 2 ⟨by omega⟩ α = 0)
    (v0 v1 v2 : deRhamSec sX (cov.inter α) 2)
    (hf0 : deRhamSecRes sX (opensInter_le_face cov.open_ α 0) 2 (x 2 1 ⟨rfl⟩ (α ∘ (0 : Fin 3).succAbove)) = v0)
    (hf1 : deRhamSecRes sX (opensInter_le_face cov.open_ α 1) 2 (x 2 1 ⟨rfl⟩ (α ∘ (1 : Fin 3).succAbove)) = v1)
    (hf2 : deRhamSecRes sX (opensInter_le_face cov.open_ α 2) 2 (x 2 1 ⟨rfl⟩ (α ∘ (2 : Fin 3).succAbove)) = v2)
    (hsum : v0 + (-v1) + v2 = 0) :
    (cechDeRhamBicomplex sX cov).totD 3 x 2 2 ⟨rfl⟩ α = 0 := by
  rw [cechDeRham_totD_succ_succ_apply sX cov 3 1 1 ⟨rfl⟩ x α, h12, map_zero, zero_add,
    show (-1 : ℤ) ^ (1 + 1) = 1 by decide, one_zsmul, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, show (-1 : ℤ) ^ 2 = 1 by decide]
  rw [hf0, hf1, hf2, hsum]

private lemma cechDiff_2_1_eq_zero_of_totD {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX cov).totObj 3)
    (h12 : ∀ α, x 1 2 ⟨by omega⟩ α = 0)
    (h22 : ∀ α, (cechDeRhamBicomplex sX cov).totD 3 x 2 2 ⟨rfl⟩ α = 0) :
    cechDiff sX cov.open_ 2 1 (x 2 1 ⟨rfl⟩) = 0 := by
  funext α
  have h := h22 α
  rw [cechDeRham_totD_succ_succ_apply sX cov 3 1 1 ⟨rfl⟩ x α, h12 α, map_zero, zero_add,
    show (-1 : ℤ) ^ (1 + 1) = 1 by decide, one_zsmul] at h
  exact h

private lemma cechDeRham_totD_3_1_eq_zero {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX cov).totObj 3) (α : Fin 2 → Fin cov.m)
    (w : deRhamSec sX (cov.inter α) 2) (t0 t1 : deRhamSec sX (cov.inter α) 3)
    (hw : x 2 1 ⟨rfl⟩ α = w)
    (ht0 : deRhamSecRes sX (opensInter_le_face cov.open_ α 0) 3 (x 3 0 ⟨rfl⟩ (α ∘ (0 : Fin 2).succAbove)) = t0)
    (ht1 : deRhamSecRes sX (opensInter_le_face cov.open_ α 1) 3 (x 3 0 ⟨rfl⟩ (α ∘ (1 : Fin 2).succAbove)) = t1)
    (heq : deRhamDiff K (Sec sX (cov.inter α)) 2 w = t0 - t1) :
    (cechDeRhamBicomplex sX cov).totD 3 x 3 1 ⟨rfl⟩ α = 0 := by
  rw [cechDeRham_totD_succ_succ_apply sX cov 3 2 0 ⟨rfl⟩ x α,
    show (-1 : ℤ) ^ (2 + 1) = -1 by decide, neg_one_zsmul, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, ← sub_eq_add_neg]
  rw [hw, ht0, ht1, heq, sub_self]

private lemma omegaSec_cocycle_on_open (i j r : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (h0 : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (h1k : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
    (h2k : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H r * Z_hom H k.castSucc)) :
    omegaSec hH hP4 j r k h1k h2k + -(omegaSec hH hP4 i r k h0 h2k) + omegaSec hH hP4 i j k h0 h1k = 0 := by
  have hUZ := h0.trans (basicOpen_gk_le_Z hH i k)
  rw [omegaSec_eq_with_hUZ hH hP4 j r k h1k h2k hUZ,
      omegaSec_eq_with_hUZ hH hP4 i r k h0 h2k hUZ,
      omegaSec_eq_with_hUZ hH hP4 i j k h0 h1k hUZ]
  exact omega_cocycle_alg (euler_GSec hH k hUZ) (sum_GSec_dzSec hH k hUZ) i j r
    (RSec hH hP4 k hUZ) (GInvSec hH i k h0) (GInvSec hH j k h1k) (GInvSec hH r k h2k)
    (GInvSec_mul_GSec hH i k h0) (GInvSec_mul_GSec hH j k h1k) (GInvSec_mul_GSec hH r k h2k)

private lemma omegaSec_dH_tau_on_open (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (h0 : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (h1k : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc)) :
    deRhamDiff K (Sec (sTH hH) U) 2 (omegaSec hH hP4 i j k h0 h1k) =
      tauSec hH hP4 j k h1k - tauSec hH hP4 i k h0 := by
  have hUZ := h0.trans (basicOpen_gk_le_Z hH i k)
  rw [omegaSec_eq_with_hUZ hH hP4 i j k h0 h1k hUZ,
      tauSec_eq_with_hUZ hH hP4 j k h1k hUZ,
      tauSec_eq_with_hUZ hH hP4 i k h0 hUZ]
  exact omega_dH_tau_alg (euler_GSec hH k hUZ) (sum_GSec_dzSec hH k hUZ) i j
    (RSec hH hP4 k hUZ) (GInvSec hH i k h0) (GInvSec hH j k h1k)
    (dRSec hH hP4 k hUZ) (dGSec hH k hUZ)
    (GSec_mul_GInvSec hH i k h0) (GSec_mul_GInvSec hH j k h1k)
    (kaehler_D_RSec hH hP4 k hUZ) (kaehler_D_GSec hH k hUZ i) (kaehler_D_GSec hH k hUZ j)
    (euler_RSec hH hP4 k hUZ) (euler_dGSec hH k hUZ i) (euler_dGSec hH k hUZ j)
    (dGSec_symm hH k hUZ i j)

lemma omegaR_cochain_0_3 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 4 → Fin (cov16 hH h6 hSmooth).m) :
    omegaR_cochain hH hP4 h6 hSmooth 0 3 ⟨by omega⟩ α = 0 := rfl

lemma omegaR_cochain_1_2 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 3 → Fin (cov16 hH h6 hSmooth).m) :
    omegaR_cochain hH hP4 h6 hSmooth 1 2 ⟨by omega⟩ α = 0 := rfl

lemma omegaR_cochain_2_1 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 2 → Fin (cov16 hH h6 hSmooth).m) :
    let h0 := opensInter_le (cov16 hH h6 hSmooth).open_ α 0
    let h1 := opensInter_le (cov16 hH h6 hSmooth).open_ α 1
    let h1k := le_basicOpen_gk_of_le hH (idxI (α 1)) (idxK (α 0)) (idxK (α 1)) h1
      (h0.trans (basicOpen_gk_le_Z hH (idxI (α 0)) (idxK (α 0))))
    omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩ α =
      omegaSec hH hP4 (idxI (α 0)) (idxI (α 1)) (idxK (α 0)) h0 h1k := rfl

lemma omegaR_cochain_3_0 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 1 → Fin (cov16 hH h6 hSmooth).m) :
    omegaR_cochain hH hP4 h6 hSmooth 3 0 ⟨rfl⟩ α =
      tauSec hH hP4 (idxI (α 0)) (idxK (α 0)) (opensInter_le _ α 0) := rfl

private theorem omegaR_cochain_closed_2_2 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 3 → Fin (cov16 hH h6 hSmooth).m) :
    (cechDeRhamBicomplex (sTH hH) (cov16 hH h6 hSmooth)).totD 3
      (omegaR_cochain hH hP4 h6 hSmooth) 2 2 ⟨rfl⟩ α = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let cov := cov16 hH h6 hSmooth
  let a := α 0; let b := α 1; let c := α 2
  let i := idxI a; let j := idxI b; let r := idxI c; let k := idxK a
  have h0 : cov.inter α ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc) :=
    opensInter_le cov.open_ α 0
  have h1 : cov.inter α ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H (idxK b).castSucc) :=
    opensInter_le cov.open_ α 1
  have h2 : cov.inter α ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H r * Z_hom H (idxK c).castSucc) :=
    opensInter_le cov.open_ α 2
  have hUZ := h0.trans (basicOpen_gk_le_Z hH i k)
  have h1k := le_basicOpen_gk_of_le hH j k (idxK b) h1 hUZ
  have h2k := le_basicOpen_gk_of_le hH r k (idxK c) h2 hUZ
  refine cechDeRham_totD_2_2_eq_zero (sTH hH) cov (omegaR_cochain hH hP4 h6 hSmooth) α
    (omegaR_cochain_1_2 hH hP4 h6 hSmooth α)
    (omegaSec hH hP4 j r k h1k h2k) (omegaSec hH hP4 i r k h0 h2k) (omegaSec hH hP4 i j k h0 h1k)
    ?_ ?_ ?_ (omegaSec_cocycle_on_open hH hP4 i j r k h0 h1k h2k)
  · exact (congrArg (deRhamSecRes (sTH hH) (opensInter_le_face cov.open_ α 0) 2)
      (omegaR_cochain_2_1 hH hP4 h6 hSmooth (α ∘ (0 : Fin 3).succAbove))).trans
      ((omegaSec_res hH hP4 j r (idxK b) (opensInter_le_face cov.open_ α 0) _ _).trans
        (omegaSec_chart_change hH hP4 j r k (idxK b) h1k h2k _ _))
  · exact (congrArg (deRhamSecRes (sTH hH) (opensInter_le_face cov.open_ α 1) 2)
      (omegaR_cochain_2_1 hH hP4 h6 hSmooth (α ∘ (1 : Fin 3).succAbove))).trans
      (omegaSec_res hH hP4 i r k (opensInter_le_face cov.open_ α 1) _ _)
  · exact (congrArg (deRhamSecRes (sTH hH) (opensInter_le_face cov.open_ α 2) 2)
      (omegaR_cochain_2_1 hH hP4 h6 hSmooth (α ∘ (2 : Fin 3).succAbove))).trans
      (omegaSec_res hH hP4 i j k (opensInter_le_face cov.open_ α 2) _ _)

/-- The `(2, 1)` component of `omegaR_cochain` is a Čech 1-cocycle in `Z¹(cov16, Ω²)`. -/
theorem cechDiff_omegaR_cochain_2_1 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    cechDiff (sTH hH) (cov16 hH h6 hSmooth).open_ 2 1
      (omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩) = 0 :=
  cechDiff_2_1_eq_zero_of_totD (sTH hH) (cov16 hH h6 hSmooth) (omegaR_cochain hH hP4 h6 hSmooth)
    (omegaR_cochain_1_2 hH hP4 h6 hSmooth) (omegaR_cochain_closed_2_2 hH hP4 h6 hSmooth)

private theorem omegaR_cochain_closed_3_1 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 2 → Fin (cov16 hH h6 hSmooth).m) :
    (cechDeRhamBicomplex (sTH hH) (cov16 hH h6 hSmooth)).totD 3
      (omegaR_cochain hH hP4 h6 hSmooth) 3 1 ⟨rfl⟩ α = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let cov := cov16 hH h6 hSmooth
  let a := α 0; let b := α 1; let i := idxI a; let j := idxI b; let k := idxK a
  have h0 : cov.inter α ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc) :=
    opensInter_le cov.open_ α 0
  have h1 : cov.inter α ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H (idxK b).castSucc) :=
    opensInter_le cov.open_ α 1
  have hUZ := h0.trans (basicOpen_gk_le_Z hH i k)
  have h1k := le_basicOpen_gk_of_le hH j k (idxK b) h1 hUZ
  refine cechDeRham_totD_3_1_eq_zero (sTH hH) cov (omegaR_cochain hH hP4 h6 hSmooth) α
    (omegaSec hH hP4 i j k h0 h1k) (tauSec hH hP4 j k h1k) (tauSec hH hP4 i k h0)
    (omegaR_cochain_2_1 hH hP4 h6 hSmooth α) ?_ ?_ (omegaSec_dH_tau_on_open hH hP4 i j k h0 h1k)
  · exact (congrArg (deRhamSecRes (sTH hH) (opensInter_le_face cov.open_ α 0) 3)
      (omegaR_cochain_3_0 hH hP4 h6 hSmooth (α ∘ (0 : Fin 2).succAbove))).trans
      ((tauSec_res hH hP4 j (idxK b) (opensInter_le_face cov.open_ α 0) _).trans
        (tauSec_chart_change hH hP4 j k (idxK b) h1k _))
  · exact (congrArg (deRhamSecRes (sTH hH) (opensInter_le_face cov.open_ α 1) 3)
      (omegaR_cochain_3_0 hH hP4 h6 hSmooth (α ∘ (1 : Fin 2).succAbove))).trans
      (tauSec_res hH hP4 i k (opensInter_le_face cov.open_ α 1) _)

/-- **Main Cocycle Theorem:** `totD 3 (omegaR_cochain) = 0`!
Proved purely algebraically from (L1)–(L5):
- `(2, 2)`: `dV(ω) = 0` via **(L3)** (`ThetaForm_cocycle`),
- `(3, 1)`: `d(ω) - dV(τ) = 0` via **(L4)** (`deRhamDiff_smul_ThetaForm`) + **(L2)** (`PhiForm_glue`) + `dGSec_symm`,
- `(4, 0)`: `d(τ) = 0` via **(L5)** (`deRhamSec_four_eq_zero_on_cov16`). -/
theorem omegaR_cochain_closed (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    (cechDeRhamBicomplex (sTH hH) (cov16 hH h6 hSmooth)).totD 3 (omegaR_cochain hH hP4 h6 hSmooth) = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let cov := cov16 hH h6 hSmooth
  funext p q h α
  have hsum : p + q = 4 := h.down
  have hp4 : p ≤ 4 := by omega
  interval_cases p
  · have hq4 : q = 4 := by omega
    subst hq4
    exact cechDeRham_totD_0_4_eq_zero (sTH hH) cov (omegaR_cochain hH hP4 h6 hSmooth) α
      (omegaR_cochain_0_3 hH hP4 h6 hSmooth)
  · have hq3 : q = 3 := by omega
    subst hq3
    exact cechDeRham_totD_1_3_eq_zero (sTH hH) cov (omegaR_cochain hH hP4 h6 hSmooth) α
      (omegaR_cochain_0_3 hH hP4 h6 hSmooth α) (omegaR_cochain_1_2 hH hP4 h6 hSmooth)
  · have hq2 : q = 2 := by omega
    subst hq2
    exact omegaR_cochain_closed_2_2 hH hP4 h6 hSmooth α
  · have hq1 : q = 1 := by omega
    subst hq1
    exact omegaR_cochain_closed_3_1 hH hP4 h6 hSmooth α
  · have hq0 : q = 0 := by omega
    subst hq0
    have hUeq : cov.inter α = cov.open_ (α 0) := by
      apply Opens.ext; ext x
      change x ∈ opensInter cov.open_ α ↔ x ∈ cov.open_ (α 0)
      rw [mem_opensInter]
      exact ⟨fun hx => hx 0, fun hx m => by fin_cases m; exact hx⟩
    have hvan : ∀ ω : deRhamSec (sTH hH) (cov.inter α) 4, ω = 0 := by
      rw [hUeq]; exact deRhamSec_four_eq_zero_on_cov16 hH h6 hSmooth (α 0)
    exact hvan _

/-- Abstract degree-3 Čech–de Rham cohomology class constructor (keeps `omegaR_class` terms tiny!). -/
def mkH_dR_three {X : Scheme.{0}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (cov : FinAffineCover X) (hcov : Nonempty (FinAffineCover X))
    (x : (cechDeRhamBicomplex sX cov).totObj 3)
    (hx : (cechDeRhamBicomplex sX cov).totD 3 x = 0) : H_dR sX hcov 3 :=
  H_dR_equiv sX hcov cov 3 ((cechDeRhamComplex sX cov).mkH 3 x hx)

/-- Canonical algebraic de Rham cohomology class `[ω_R] ∈ H³_{dR}(T_H / K)`! -/
def omegaR_class (h6 : IsUnit (6 : K)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    H_dR (sTH hH) ⟨cov16 hH h6 hSmooth⟩ 3 :=
  mkH_dR_three (sTH hH) (cov16 hH h6 hSmooth) ⟨cov16 hH h6 hSmooth⟩
    (omegaR_cochain hH hP4 h6 hSmooth) (omegaR_cochain_closed hH hP4 h6 hSmooth)

end Cocycle

/-! ## Part 3: `G₆` Eigenvalues & Exact Restriction to `π⁻¹(U_H) = D_+(H)` -/

section EigenvaluesAndRestriction

variable {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)

/-- Any bijective graded endomorphism `φ` of `CyclicGradRing.grade K H` satisfies
`𝒜₊ ≤ 𝒜₊.map φ` (so `Proj.map φ` is globally defined on `T_H`). -/
theorem irrelevant_le_map_of_bij {φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H}
    (hφ : Function.Bijective φ) :
    letI := CyclicGradRing.gradedRing hH
    HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
      (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ := by
  classical
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  intro y hy
  obtain ⟨x, rfl⟩ := hφ.2 y
  refine Ideal.mem_map_of_mem φ.toRingHom ?_
  have hy' : GradedRing.proj 𝒜 0 (φ x) = 0 := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 (φ x)).mp hy
  change x ∈ HomogeneousIdeal.irrelevant 𝒜
  rw [HomogeneousIdeal.mem_irrelevant_iff]
  have hdec : DirectSum.decompose 𝒜 (φ x) 0 =
      ⟨φ (DirectSum.decompose 𝒜 x 0 : CyclicGradRing K H),
        φ.map_mem (DirectSum.decompose 𝒜 x 0).2⟩ := by
    have hsum : φ x = ∑ d ∈ (DirectSum.decompose 𝒜 x).support,
        φ (DirectSum.decompose 𝒜 x d : CyclicGradRing K H) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
      exact map_sum φ _ _
    have hds_sum : ∀ (s : Finset ℕ) (g : ℕ → DirectSum ℕ fun i => 𝒜 i),
        (∑ d ∈ s, g d) 0 = ∑ d ∈ s, g d 0 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    have hp0 : DirectSum.decompose 𝒜 (φ x) 0 =
        ∑ d ∈ (DirectSum.decompose 𝒜 x).support,
          DirectSum.decompose 𝒜 (φ (DirectSum.decompose 𝒜 x d : CyclicGradRing K H)) 0 := by
      have h1 := congrArg (DirectSum.decomposeAddEquiv 𝒜) hsum
      rw [map_sum] at h1
      have h2 := congrFun (congrArg DFunLike.coe h1) 0
      rw [DirectSum.decomposeAddEquiv_apply] at h2
      rw [h2, hds_sum]; rfl
    rw [hp0]
    by_cases h0 : 0 ∈ (DirectSum.decompose 𝒜 x).support
    · rw [Finset.sum_eq_single 0]
      · exact Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 (φ.map_mem (DirectSum.decompose 𝒜 x 0).2))
      · intro d _ hd0
        exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 (φ.map_mem (DirectSum.decompose 𝒜 x d).2) hd0)
      · intro hnot; exact (hnot h0).elim
    · have hx0 : (DirectSum.decompose 𝒜 x 0 : CyclicGradRing K H) = 0 := by
        have h0' : DirectSum.decompose 𝒜 x 0 = 0 :=
          (DFinsupp.notMem_support_iff (f := DirectSum.decompose 𝒜 x) (i := 0)).mp h0
        exact congrArg Subtype.val h0'
      apply Subtype.ext
      change (∑ d ∈ (DirectSum.decompose 𝒜 x).support,
          DirectSum.decompose 𝒜 (φ (DirectSum.decompose 𝒜 x d : CyclicGradRing K H)) 0 : 𝒜 0).1 =
        φ (DirectSum.decompose 𝒜 x 0 : CyclicGradRing K H)
      rw [hx0, map_zero]
      have hsum0 : (∑ d ∈ (DirectSum.decompose 𝒜 x).support,
          DirectSum.decompose 𝒜 (φ (DirectSum.decompose 𝒜 x d : CyclicGradRing K H)) 0 : 𝒜 0) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
        exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 (φ.map_mem (DirectSum.decompose 𝒜 x d).2) hd0)
      rw [hsum0]; rfl
  have h0eq : φ (DirectSum.decompose 𝒜 x 0 : CyclicGradRing K H) = 0 := by
    have hval : (DirectSum.decompose 𝒜 (φ x) 0 : CyclicGradRing K H) =
        φ (DirectSum.decompose 𝒜 x 0 : CyclicGradRing K H) := congrArg Subtype.val hdec
    rw [← hval]; simpa [GradedRing.proj_apply] using hy'
  have hx0 : (DirectSum.decompose 𝒜 x 0 : CyclicGradRing K H) = 0 :=
    hφ.1 (h0eq.trans (map_zero φ).symm)
  simpa [GradedRing.proj_apply] using hx0

/-- The `Proj.map` endomorphism of `THScheme hH` induced by a graded endomorphism `φ`. -/
def projMapTH (φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H)
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ) :
    THScheme hH ⟶ THScheme hH :=
  letI := CyclicGradRing.gradedRing hH
  Proj.map φ hφ_irr

/-- Any graded endomorphism `φ` fixing `K` induces a `K`-morphism `projMapTH hH φ : T_H ⟶ T_H`. -/
theorem projMap_comp_sTH {φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H}
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ c : K, φ (CyclicGradRing.ofBase (MvPolynomial.C c)) =
      CyclicGradRing.ofBase (MvPolynomial.C c)) :
    projMapTH hH φ hφ_irr ≫ sTH hH = sTH hH := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  change Proj.map φ hφ_irr ≫ sTH hH = sTH hH
  refine (Proj.mapAffineOpenCover φ hφ_irr).openCover.hom_ext _ _ fun s => ?_
  let n : ℕ := s.1.1
  have hn : 0 < n := s.1.2
  let x : CyclicGradRing K H := s.2.1
  have hx : x ∈ CyclicGradRing.grade K H n := s.2.2
  change Proj.awayι (CyclicGradRing.grade K H) (φ x) (φ.map_mem hx) hn ≫ Proj.map φ hφ_irr ≫ sTH hH =
    Proj.awayι (CyclicGradRing.grade K H) (φ x) (φ.map_mem hx) hn ≫ sTH hH
  rw [Proj.awayι_comp_map_assoc φ hφ_irr hn x hx,
    sTH, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg (fun g => Spec.map g) ?_
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  apply HomogeneousLocalization.val_injective
  have h1 : (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x)) (gradZeroEquiv hH c) =
      HomogeneousLocalization.mk { deg := 0, num := gradZeroEquiv hH c, den := 1, den_mem := one_mem _ } := rfl
  have h2 : (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (φ x))) (gradZeroEquiv hH c) =
      HomogeneousLocalization.mk { deg := 0, num := gradZeroEquiv hH c, den := 1, den_mem := one_mem _ } := rfl
  change (HomogeneousLocalization.Away.map φ x
      ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x)) (gradZeroEquiv hH c))).val =
    ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (φ x))) (gradZeroEquiv hH c)).val
  rw [h1, h2, HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  simp only [gradZeroEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, hφ_K c]
  congr 1
  exact Subtype.ext (by change φ 1 = 1; exact map_one φ)

private lemma basicOpen_smul_eq (s : CyclicGradRing K H) (c : K) (hc : IsUnit c) :
    letI := CyclicGradRing.gradedRing hH
    Proj.basicOpen (CyclicGradRing.grade K H) (c • s) =
      Proj.basicOpen (CyclicGradRing.grade K H) s := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  ext x
  simp only [Proj.mem_basicOpen, SetLike.mem_coe]
  constructor
  · intro hcs hs
    exact hcs (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hs)
  · intro hs hcs
    apply hs
    have hsm := Ideal.mul_mem_left x.asHomogeneousIdeal.toIdeal
      (algebraMap K (CyclicGradRing K H) hc.unit⁻¹.1) hcs
    rwa [← Algebra.smul_def, smul_smul, hc.val_inv_mul, one_smul] at hsm

/-- Pullback of `secOf k hV g hg` under a diagonal graded endomorphism `φ` scaling `Z_k ↦ c_k • Z_k`
and `g ↦ λ_g • g`. -/
private lemma secPullback_secOf_diag {φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H}
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ c : K, φ (CyclicGradRing.ofBase (MvPolynomial.C c)) =
      CyclicGradRing.ofBase (MvPolynomial.C c))
    (k : Fin 4) (ck ckinv : K) (hck : ck * ckinv = 1) (hZk : φ (Z_hom H k.castSucc) = ck • Z_hom H k.castSucc)
    {d : ℕ} (g : CyclicGradRing K H) (hg : g ∈ CyclicGradRing.grade K H d)
    (lg : K) (hφg : φ g = lg • g)
    {U V : (THScheme hH).Opens}
    (hUV : U ≤ projMapTH hH φ hφ_irr ⁻¹ᵁ V)
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    (hVk : letI := CyclicGradRing.gradedRing hH
      V ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    secPullback (projMap_comp_sTH hH hφ_irr hφ_K) hUV (secOf hH k hVk g hg) =
      (lg * ckinv ^ d) • secOf hH k hUk g hg := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  let f := Proj.map φ hφ_irr
  have hZk_mem : Z_hom H k.castSucc ∈ 𝒜 1 := Z_hom_mem_one H k
  have hU_pre : U ≤ Proj.basicOpen 𝒜 (φ (Z_hom H k.castSucc)) := by
    rw [hZk, basicOpen_smul_eq hH _ ck (isUnit_iff_exists_inv.mpr ⟨ckinv, hck⟩)]; exact hUk
  have hLHS : secPullback (projMap_comp_sTH hH hφ_irr hφ_K) hUV (secOf hH k hVk g hg) =
      ((THScheme hH).presheaf.map (homOfLE hU_pre).op).hom
        ((Proj.awayToSection 𝒜 (φ (Z_hom H k.castSucc))).hom
          (HomogeneousLocalization.Away.map φ (Z_hom H k.castSucc)
            (HomogeneousLocalization.Away.mk 𝒜 hZk_mem d g (by rw [smul_eq_mul, mul_one]; exact hg)))) := by
    have hUV' : U ≤ f ⁻¹ᵁ V := hUV
    change (Proj.awayToSection 𝒜 (Z_hom H k.castSucc) ≫
      (THScheme hH).presheaf.map (homOfLE hVk).op ≫ f.appLE V U hUV').hom _ = _
    rw [Scheme.Hom.map_appLE]
    have hUle : U ≤ f ⁻¹ᵁ Proj.basicOpen 𝒜 (Z_hom H k.castSucc) := fun x hx => hVk (hUV hx)
    have hcomp : f.appLE (Proj.basicOpen 𝒜 (Z_hom H k.castSucc)) U hUle =
        f.appLE (Proj.basicOpen 𝒜 (Z_hom H k.castSucc)) (Proj.basicOpen 𝒜 (φ (Z_hom H k.castSucc))) le_rfl ≫
          (THScheme hH).presheaf.map (homOfLE hU_pre).op :=
      (Scheme.Hom.appLE_map _ _ _).symm
    rw [hcomp, ← Category.assoc, Proj.awayToSection_comp_appLE φ hφ_irr hZk_mem, Category.assoc]
    rfl
  rw [hLHS, HomogeneousLocalization.Away.map_mk]
  have hscalar : (lg * ckinv ^ d) • secOf hH k hUk g hg =
      awayToSec hH hUk (HomogeneousLocalization.fromZeroRingHom 𝒜 _ (gradZeroEquiv hH (lg * ckinv ^ d)) *
        HomogeneousLocalization.Away.mk 𝒜 hZk_mem d g (by rw [smul_eq_mul, mul_one]; exact hg)) := by
    rw [Algebra.smul_def, ← awayToSec_fromZero hH hZk_mem Nat.zero_lt_one hUk, map_mul]
    rfl
  rw [hscalar]
  unfold awayToSec
  apply Subtype.ext
  funext ⟨p, hp⟩
  apply HomogeneousLocalization.val_injective
  have h1 : (((((THScheme hH).presheaf.map (homOfLE hU_pre).op).hom
        ((Proj.awayToSection 𝒜 (φ (Z_hom H k.castSucc))).hom
          (HomogeneousLocalization.Away.mk 𝒜 (φ.map_mem hZk_mem) d (φ g)
            (φ.map_mem (by rw [smul_eq_mul, mul_one]; exact hg))))).val)
        ⟨p, hp⟩).val =
      IsLocalization.map (M := Submonoid.powers (φ (Z_hom H k.castSucc))) (T := p.1.toIdeal.primeCompl) _
        (RingHom.id _) (Submonoid.powers_le.mpr (hU_pre hp))
        (HomogeneousLocalization.Away.mk 𝒜 (φ.map_mem hZk_mem) d (φ g)
          (φ.map_mem (by rw [smul_eq_mul, mul_one]; exact hg))).val :=
    ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 (φ (Z_hom H k.castSucc)) _ ⟨p, hU_pre hp⟩
  have h2 : (((((THScheme hH).presheaf.map (homOfLE hUk).op).hom
        ((Proj.awayToSection 𝒜 (Z_hom H k.castSucc)).hom
          (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (Z_hom H k.castSucc))
              (gradZeroEquiv hH (lg * ckinv ^ d)) *
            HomogeneousLocalization.Away.mk 𝒜 hZk_mem d g (by rw [smul_eq_mul, mul_one]; exact hg)))).val)
        ⟨p, hp⟩).val =
      IsLocalization.map (M := Submonoid.powers (Z_hom H k.castSucc)) (T := p.1.toIdeal.primeCompl) _
        (RingHom.id _) (Submonoid.powers_le.mpr (hUk hp))
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (Z_hom H k.castSucc))
            (gradZeroEquiv hH (lg * ckinv ^ d)) *
          HomogeneousLocalization.Away.mk 𝒜 hZk_mem d g (by rw [smul_eq_mul, mul_one]; exact hg)).val :=
    ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 (Z_hom H k.castSucc) _ ⟨p, hUk hp⟩
  have hmid :
      IsLocalization.map (M := Submonoid.powers (φ (Z_hom H k.castSucc))) (T := p.1.toIdeal.primeCompl)
        (Localization p.1.toIdeal.primeCompl) (RingHom.id _) (Submonoid.powers_le.mpr (hU_pre hp))
        (HomogeneousLocalization.Away.mk 𝒜 (φ.map_mem hZk_mem) d (φ g)
          (φ.map_mem (by rw [smul_eq_mul, mul_one]; exact hg))).val =
      IsLocalization.map (M := Submonoid.powers (Z_hom H k.castSucc)) (T := p.1.toIdeal.primeCompl)
        (Localization p.1.toIdeal.primeCompl) (RingHom.id _) (Submonoid.powers_le.mpr (hUk hp))
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (Z_hom H k.castSucc))
            (gradZeroEquiv hH (lg * ckinv ^ d)) *
          HomogeneousLocalization.Away.mk 𝒜 hZk_mem d g (by rw [smul_eq_mul, mul_one]; exact hg)).val := by
    have hfz : (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (Z_hom H k.castSucc))
        (gradZeroEquiv hH (lg * ckinv ^ d))).val =
        Localization.mk (CyclicGradRing.ofBase (MvPolynomial.C (lg * ckinv ^ d))) 1 := rfl
    rw [HomogeneousLocalization.val_mul, hfz]
    let d1 : Submonoid.powers (φ (Z_hom H k.castSucc)) := ⟨(φ (Z_hom H k.castSucc)) ^ d, d, rfl⟩
    let d2 : Submonoid.powers (Z_hom H k.castSucc) := ⟨(Z_hom H k.castSucc) ^ d, d, rfl⟩
    change IsLocalization.map (Localization p.1.toIdeal.primeCompl) (RingHom.id _) _ (Localization.mk (φ g) d1) =
      IsLocalization.map (Localization p.1.toIdeal.primeCompl) (RingHom.id _) _
        (Localization.mk (CyclicGradRing.ofBase (MvPolynomial.C (lg * ckinv ^ d))) (1 : Submonoid.powers (Z_hom H k.castSucc)) *
          Localization.mk g d2)
    rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk', Localization.mk_eq_mk',
      IsLocalization.map_mk', IsLocalization.map_mk',
      ← Localization.mk_eq_mk']
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
      ⟨(1 : p.1.toIdeal.primeCompl), ?_⟩)
    simp only [OneMemClass.coe_one, one_mul, d1, d2, RingHom.id_apply, hφg, hZk, smul_pow]
    have halg : CyclicGradRing.ofBase (H := H) (MvPolynomial.C (lg * ckinv ^ d)) * g =
        (lg * ckinv ^ d) • g := by
      rw [Algebra.smul_def]; rfl
    have hpow1 : ckinv ^ d * ck ^ d = 1 := by rw [← mul_pow, mul_comm ckinv ck, hck, one_pow]
    rw [halg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul,
      show ck ^ d * (lg * ckinv ^ d) = lg * (ckinv ^ d * ck ^ d) by ring, hpow1, mul_one]
  exact (h1.trans hmid).trans h2.symm

private lemma GInvSec_pullback_diag
    (φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H)
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ a : K, φ (CyclicGradRing.ofBase (MvPolynomial.C a)) =
      CyclicGradRing.ofBase (MvPolynomial.C a))
    (c cinv : Fin 5 → K) (hc : ∀ s, c s * cinv s = 1)
    (hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s)
    (hG : ∀ i, φ (G_hom H i) = cinv i • G_hom H i)
    (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUU : U ≤ projMapTH hH φ hφ_irr ⁻¹ᵁ U) :
    secPullback (projMap_comp_sTH hH hφ_irr hφ_K) hUU (GInvSec hH i k hU) =
      (c i * c k.castSucc ^ (6 - wt5 i)) • GInvSec hH i k hU := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hf_sTH := projMap_comp_sTH hH hφ_irr hφ_K
  have hUZ := hU.trans (basicOpen_gk_le_Z hH i k)
  have hG_pull : secPullback hf_sTH hUU (GSec hH k hUZ i) =
      (cinv i * cinv k.castSucc ^ (6 - wt5 i)) • GSec hH k hUZ i :=
    secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (G_hom H i) (G_hom_mem hH i) (cinv i) (hG i) hUU hUZ hUZ
  have hmul1 := congrArg (secPullback hf_sTH hUU) (GSec_mul_GInvSec hH i k hU)
  rw [map_mul, map_one, hG_pull] at hmul1
  have hinv_s : (cinv i * cinv k.castSucc ^ (6 - wt5 i)) * (c i * c k.castSucc ^ (6 - wt5 i)) = 1 := by
    calc (cinv i * cinv k.castSucc ^ (6 - wt5 i)) * (c i * c k.castSucc ^ (6 - wt5 i))
        = (c i * cinv i) * (c k.castSucc * cinv k.castSucc) ^ (6 - wt5 i) := by rw [mul_pow]; ring
      _ = 1 := by rw [hc i, hc k.castSucc, one_pow, mul_one]
  calc
    secPullback hf_sTH hUU (GInvSec hH i k hU)
      = (GInvSec hH i k hU * GSec hH k hUZ i) * secPullback hf_sTH hUU (GInvSec hH i k hU) := by
          rw [GInvSec_mul_GSec hH i k hU, one_mul]
    _ = (c i * c k.castSucc ^ (6 - wt5 i)) •
          (GInvSec hH i k hU * ((cinv i * cinv k.castSucc ^ (6 - wt5 i)) • GSec hH k hUZ i *
            secPullback hf_sTH hUU (GInvSec hH i k hU))) := by
          rw [smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm (c i * _), hinv_s, one_smul, mul_assoc]
    _ = (c i * c k.castSucc ^ (6 - wt5 i)) • GInvSec hH i k hU := by
          rw [hmul1, mul_one]

private lemma diagAut_omega_alg {A : Type} [CommRing A] [Algebra K A]
    (ψ : A →ₐ[K] A) (z : Fin 5 → A) (d dinv : Fin 5 → K) (hd : ∀ s, d s * dinv s = 1)
    (hz : ∀ s, ψ (z s) = d s • z s) (i j : Fin 5)
    (R Gi Gj : A) (lR lGi lGj lam : K)
    (hR : ψ R = lR • R) (hGi : ψ Gi = lGi • Gi) (hGj : ψ Gj = lGj • Gj)
    (hlam : lR * lGi * lGj * ((dinv i * dinv j) * ∏ s : Fin 5, d s) = lam) :
    deRhamMap ψ 2 ((-(R * Gi * Gj)) • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j) =
      lam • ((-(R * Gi * Gj)) • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j) := by
  rw [deRhamMap_smul, deRhamMap_ThetaForm]
  have hz' : ψ ∘ z = fun s => algebraMap K A (d s) * z s := funext fun s => by
    change ψ (z s) = _; rw [hz s, Algebra.smul_def]
  have hDz' : (kaehlerMap ψ) ∘ (fun s => KaehlerDifferential.D K A (z s)) =
      fun s => algebraMap K A (d s) • KaehlerDifferential.D K A (z s) := funext fun s => by
    change kaehlerMap ψ (KaehlerDifferential.D K A (z s)) = _
    rw [kaehlerMap_D, hz s, Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  rw [hz', hDz']
  have hTh_diag := ThetaForm_diag_scale z (fun s => KaehlerDifferential.D K A (z s)) (fun s => algebraMap K A (d s)) i j
  have hTh : ThetaForm (fun s => algebraMap K A (d s) * z s)
      (fun s => algebraMap K A (d s) • KaehlerDifferential.D K A (z s)) i j =
      ((dinv i * dinv j) * ∏ s : Fin 5, d s) •
        ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j := by
    have h1' := congrArg (fun x => (algebraMap K A (dinv i * dinv j)) • x) hTh_diag
    have hinv : (dinv i * dinv j) * (d i * d j) = 1 := by
      calc (dinv i * dinv j) * (d i * d j) = (d i * dinv i) * (d j * dinv j) := by ring
        _ = 1 := by rw [hd i, hd j, mul_one]
    simp only [smul_smul, ← map_mul, hinv, map_one, one_smul, ← map_prod] at h1'
    simpa only [← map_mul, algebraMap_smul A] using h1'
  rw [hTh, map_neg, map_mul, map_mul, hR, hGi, hGj, smul_mul_smul_comm, smul_mul_smul_comm,
    ← smul_neg, smul_comm, smul_assoc, smul_smul, mul_comm ((dinv i * dinv j) * _), hlam]

private lemma diagAut_tau_alg {A : Type} [CommRing A] [Algebra K A]
    (ψ : A →ₐ[K] A) (z : Fin 5 → A) (d dinv : Fin 5 → K) (hd : ∀ s, d s * dinv s = 1)
    (hz : ∀ s, ψ (z s) = d s • z s) (i : Fin 5)
    (R dR dG Gi : A) (lR ldR ldG lGi lam : K)
    (hR : ψ R = lR • R) (hdR : ψ dR = ldR • dR) (hdG : ψ dG = ldG • dG) (hGi : ψ Gi = lGi • Gi)
    (hs1 : ldR * lGi ^ 2 * (dinv i * ∏ s : Fin 5, d s) = lam)
    (hs2 : lR * ldG * lGi ^ 3 * (dinv i * ∏ s : Fin 5, d s) = lam) :
    deRhamMap ψ 3 ((-(dR * Gi ^ 2 - R * dG * Gi ^ 3)) • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i) =
      lam • ((-(dR * Gi ^ 2 - R * dG * Gi ^ 3)) • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i) := by
  rw [deRhamMap_smul, deRhamMap_PhiForm]
  have hz' : ψ ∘ z = fun s => algebraMap K A (d s) * z s := funext fun s => by
    change ψ (z s) = _; rw [hz s, Algebra.smul_def]
  have hDz' : (kaehlerMap ψ) ∘ (fun s => KaehlerDifferential.D K A (z s)) =
      fun s => algebraMap K A (d s) • KaehlerDifferential.D K A (z s) := funext fun s => by
    change kaehlerMap ψ (KaehlerDifferential.D K A (z s)) = _
    rw [kaehlerMap_D, hz s, Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  rw [hz', hDz']
  have hPh_diag := PhiForm_diag_scale z (fun s => KaehlerDifferential.D K A (z s)) (fun s => algebraMap K A (d s)) i
  have hPh : PhiForm (fun s => algebraMap K A (d s) * z s)
      (fun s => algebraMap K A (d s) • KaehlerDifferential.D K A (z s)) i =
      (dinv i * ∏ s : Fin 5, d s) •
        PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i := by
    have h1' := congrArg (fun x => (algebraMap K A (dinv i)) • x) hPh_diag
    have hinv : dinv i * d i = 1 := by rw [mul_comm, hd i]
    simp only [smul_smul, ← map_mul, hinv, map_one, one_smul, ← map_prod] at h1'
    simpa only [← map_mul, algebraMap_smul A] using h1'
  rw [hPh, map_neg, map_sub, map_mul, map_mul, map_mul, map_pow, map_pow,
    hR, hdR, hdG, hGi, smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_comm, ← smul_assoc, smul_neg, smul_sub, smul_smul, smul_smul,
    mul_comm (dinv i * _), hs1, mul_comm (dinv i * _), hs2, ← smul_sub, ← smul_neg, smul_assoc]

private lemma diagAut_pullback_omegaSec
    (φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H)
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ a : K, φ (CyclicGradRing.ofBase (MvPolynomial.C a)) =
      CyclicGradRing.ofBase (MvPolynomial.C a))
    (c cinv : Fin 5 → K) (hc : ∀ s, c s * cinv s = 1) (μ : K)
    (hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s)
    (hG : ∀ i, φ (G_hom H i) = cinv i • G_hom H i)
    (hR : φ (R_hom H P4) = μ • R_hom H P4)
    (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
    (hUU : U ≤ projMapTH hH φ hφ_irr ⁻¹ᵁ U) :
    deRhamMap (secPullback (projMap_comp_sTH hH hφ_irr hφ_K) hUU) 2 (omegaSec hH hP4 i j k hUi hUj) =
      (μ * ∏ s : Fin 5, c s) • omegaSec hH hP4 i j k hUi hUj := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hf_sTH := projMap_comp_sTH hH hφ_irr hφ_K
  have hUZ := hUi.trans (basicOpen_gk_le_Z hH i k)
  let d : Fin 5 → K := fun s => c s * cinv k.castSucc ^ wt5 s
  let dinv : Fin 5 → K := fun s => cinv s * c k.castSucc ^ wt5 s
  have hd : ∀ s, d s * dinv s = 1 := fun s => by
    calc (c s * cinv k.castSucc ^ wt5 s) * (cinv s * c k.castSucc ^ wt5 s)
        = (c s * cinv s) * (c k.castSucc * cinv k.castSucc) ^ wt5 s := by rw [mul_pow]; ring
      _ = 1 := by rw [hc s, hc k.castSucc, one_pow, mul_one]
  have hprod_d : ∏ s : Fin 5, d s = (∏ s : Fin 5, c s) * cinv k.castSucc ^ 6 := by
    simp only [d, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_wt5]
  have hscalar_eq : (μ * cinv k.castSucc ^ 6) * (c i * c k.castSucc ^ (6 - wt5 i)) *
      (c j * c k.castSucc ^ (6 - wt5 j)) * ((dinv i * dinv j) * ∏ s : Fin 5, d s) =
      μ * ∏ s : Fin 5, c s := by
    rw [hprod_d]; dsimp only [dinv]
    have hwi := wt5_le_two i; have hwj := wt5_le_two j
    have hck12 : c k.castSucc ^ (6 - wt5 i) * c k.castSucc ^ (6 - wt5 j) *
        c k.castSucc ^ wt5 i * c k.castSucc ^ wt5 j * (cinv k.castSucc ^ 6 * cinv k.castSucc ^ 6) = 1 := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
        show 6 - wt5 i + (6 - wt5 j) + wt5 i + wt5 j = 12 by omega,
        show (6 : ℕ) + 6 = 12 by decide, ← mul_pow, hc k.castSucc, one_pow]
    calc (μ * cinv k.castSucc ^ 6) * (c i * c k.castSucc ^ (6 - wt5 i)) *
          (c j * c k.castSucc ^ (6 - wt5 j)) *
          ((cinv i * c k.castSucc ^ wt5 i * (cinv j * c k.castSucc ^ wt5 j)) *
            ((∏ s : Fin 5, c s) * cinv k.castSucc ^ 6))
        = (μ * ∏ s : Fin 5, c s) * (c i * cinv i) * (c j * cinv j) *
          (c k.castSucc ^ (6 - wt5 i) * c k.castSucc ^ (6 - wt5 j) *
           c k.castSucc ^ wt5 i * c k.castSucc ^ wt5 j * (cinv k.castSucc ^ 6 * cinv k.castSucc ^ 6)) := by ring
      _ = μ * ∏ s : Fin 5, c s := by rw [hc i, hc j, hck12, mul_one, mul_one, mul_one]
  exact diagAut_omega_alg (secPullback hf_sTH hUU) (zSec hH k hUZ) d dinv hd
    (fun s => secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (Z_hom H s) (Z_hom_mem H s) (c s) (hZ s) hUU hUZ hUZ)
    i j (RSec hH hP4 k hUZ) (GInvSec hH i k hUi) (GInvSec hH j k hUj)
    (μ * cinv k.castSucc ^ 6) (c i * c k.castSucc ^ (6 - wt5 i)) (c j * c k.castSucc ^ (6 - wt5 j))
    (μ * ∏ s : Fin 5, c s)
    (secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (R_hom H P4) (R_hom_mem H hP4) μ hR hUU hUZ hUZ)
    (GInvSec_pullback_diag hH φ hφ_irr hφ_K c cinv hc hZ hG i k hUi hUU)
    (GInvSec_pullback_diag hH φ hφ_irr hφ_K c cinv hc hZ hG j k hUj hUU)
    hscalar_eq

private lemma diagAut_pullback_tauSec
    (φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H)
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ a : K, φ (CyclicGradRing.ofBase (MvPolynomial.C a)) =
      CyclicGradRing.ofBase (MvPolynomial.C a))
    (c cinv : Fin 5 → K) (hc : ∀ s, c s * cinv s = 1) (μ : K)
    (hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s)
    (hG : ∀ i, φ (G_hom H i) = cinv i • G_hom H i)
    (hR : φ (R_hom H P4) = μ • R_hom H P4)
    (hdR : ∀ s, φ (R_deriv H P4 s) = (μ * cinv s) • R_deriv H P4 s)
    (hdG : ∀ i, φ (G_deriv H i i) = (cinv i * cinv i) • G_deriv H i i)
    (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUU : U ≤ projMapTH hH φ hφ_irr ⁻¹ᵁ U) :
    deRhamMap (secPullback (projMap_comp_sTH hH hφ_irr hφ_K) hUU) 3 (tauSec hH hP4 i k hUi) =
      (μ * ∏ s : Fin 5, c s) • tauSec hH hP4 i k hUi := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hf_sTH := projMap_comp_sTH hH hφ_irr hφ_K
  have hUZ := hUi.trans (basicOpen_gk_le_Z hH i k)
  let d : Fin 5 → K := fun s => c s * cinv k.castSucc ^ wt5 s
  let dinv : Fin 5 → K := fun s => cinv s * c k.castSucc ^ wt5 s
  have hd : ∀ s, d s * dinv s = 1 := fun s => by
    calc (c s * cinv k.castSucc ^ wt5 s) * (cinv s * c k.castSucc ^ wt5 s)
        = (c s * cinv s) * (c k.castSucc * cinv k.castSucc) ^ wt5 s := by rw [mul_pow]; ring
      _ = 1 := by rw [hc s, hc k.castSucc, one_pow, mul_one]
  have hprod_d : ∏ s : Fin 5, d s = (∏ s : Fin 5, c s) * cinv k.castSucc ^ 6 := by
    simp only [d, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_wt5]
  have hwi := wt5_le_two i
  have hs1 : (μ * cinv i * cinv k.castSucc ^ (6 - wt5 i)) *
      (c i * c k.castSucc ^ (6 - wt5 i)) ^ 2 * (dinv i * ∏ s : Fin 5, d s) =
      μ * ∏ s : Fin 5, c s := by
    rw [hprod_d]; dsimp only [dinv]
    have hck : (c k.castSucc ^ (6 - wt5 i)) ^ 2 * c k.castSucc ^ wt5 i *
        (cinv k.castSucc ^ (6 - wt5 i) * cinv k.castSucc ^ 6) = 1 := by
      rw [← pow_mul, ← pow_add, ← pow_add,
        show (6 - wt5 i) * 2 + wt5 i = 6 - wt5 i + 6 by omega, ← mul_pow, hc k.castSucc, one_pow]
    calc (μ * cinv i * cinv k.castSucc ^ (6 - wt5 i)) *
          (c i * c k.castSucc ^ (6 - wt5 i)) ^ 2 *
          ((cinv i * c k.castSucc ^ wt5 i) * ((∏ s : Fin 5, c s) * cinv k.castSucc ^ 6))
        = (μ * ∏ s : Fin 5, c s) * (c i * cinv i) ^ 2 *
          ((c k.castSucc ^ (6 - wt5 i)) ^ 2 * c k.castSucc ^ wt5 i *
           (cinv k.castSucc ^ (6 - wt5 i) * cinv k.castSucc ^ 6)) := by ring
      _ = μ * ∏ s : Fin 5, c s := by rw [hc i, one_pow, hck, mul_one, mul_one]
  have hs2 : (μ * cinv k.castSucc ^ 6) * (cinv i * cinv i * cinv k.castSucc ^ (6 - wt5 i - wt5 i)) *
      (c i * c k.castSucc ^ (6 - wt5 i)) ^ 3 * (dinv i * ∏ s : Fin 5, d s) =
      μ * ∏ s : Fin 5, c s := by
    rw [hprod_d]; dsimp only [dinv]
    have hck : (c k.castSucc ^ (6 - wt5 i)) ^ 3 * c k.castSucc ^ wt5 i *
        (cinv k.castSucc ^ 6 * cinv k.castSucc ^ (6 - wt5 i - wt5 i) * cinv k.castSucc ^ 6) = 1 := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add,
        show (6 - wt5 i) * 3 + wt5 i = 6 + (6 - wt5 i - wt5 i) + 6 by omega,
        ← mul_pow, hc k.castSucc, one_pow]
    calc (μ * cinv k.castSucc ^ 6) * (cinv i * cinv i * cinv k.castSucc ^ (6 - wt5 i - wt5 i)) *
          (c i * c k.castSucc ^ (6 - wt5 i)) ^ 3 *
          ((cinv i * c k.castSucc ^ wt5 i) * ((∏ s : Fin 5, c s) * cinv k.castSucc ^ 6))
        = (μ * ∏ s : Fin 5, c s) * (c i * cinv i) ^ 3 *
          ((c k.castSucc ^ (6 - wt5 i)) ^ 3 * c k.castSucc ^ wt5 i *
           (cinv k.castSucc ^ 6 * cinv k.castSucc ^ (6 - wt5 i - wt5 i) * cinv k.castSucc ^ 6)) := by ring
      _ = μ * ∏ s : Fin 5, c s := by rw [hc i, one_pow, hck, mul_one, mul_one]
  exact diagAut_tau_alg (secPullback hf_sTH hUU) (zSec hH k hUZ) d dinv hd
    (fun s => secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (Z_hom H s) (Z_hom_mem H s) (c s) (hZ s) hUU hUZ hUZ)
    i (RSec hH hP4 k hUZ) (dRSec hH hP4 k hUZ i) (dGSec hH k hUZ i i) (GInvSec hH i k hUi)
    (μ * cinv k.castSucc ^ 6) (μ * cinv i * cinv k.castSucc ^ (6 - wt5 i))
    (cinv i * cinv i * cinv k.castSucc ^ (6 - wt5 i - wt5 i))
    (c i * c k.castSucc ^ (6 - wt5 i)) (μ * ∏ s : Fin 5, c s)
    (secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (R_hom H P4) (R_hom_mem H hP4) μ hR hUU hUZ hUZ)
    (secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (R_deriv H P4 i) (R_deriv_mem H hP4 i) (μ * cinv i) (hdR i) hUU hUZ hUZ)
    (secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (G_deriv H i i) (G_deriv_mem hH i i) (cinv i * cinv i) (hdG i) hUU hUZ hUZ)
    (GInvSec_pullback_diag hH φ hφ_irr hφ_K c cinv hc hZ hG i k hUi hUU)
    hs1 hs2

private lemma mapH_mkH_eq_smul {C : KComplex.{0, 0} K} (f : KChainMap C C) (n : ℤ)
    (x : C.obj n) (hx : C.d n x = 0) (r : K) (hfx : f.f n x = r • x) :
    f.mapH n (C.mkH n x hx) = r • C.mkH n x hx := by
  rw [KChainMap.mapH_mkH]
  have hsub : (⟨f.f n x, by rw [KComplex.cycles, LinearMap.mem_ker, f.comm_apply, hx, map_zero]⟩ :
      C.cycles n) = r • ⟨x, hx⟩ := Subtype.ext hfx
  change (C.boundariesInCycles n).mkQ ⟨f.f n x, _⟩ = r • (C.boundariesInCycles n).mkQ ⟨x, hx⟩
  rw [hsub, map_smul]

private lemma pullbackChainMap_f_apply {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (covX : FinAffineCover X) (covY : FinAffineCover Y)
    (ρ : Fin covX.m → Fin covY.m)
    (hf_cov : ∀ i : Fin covX.m, covX.open_ i ≤ f ⁻¹ᵁ covY.open_ (ρ i))
    (n p q : ℕ) (h : PLift (p + q = n))
    (x : (cechDeRhamBicomplex sY covY).totObj n) (α : Fin (q + 1) → Fin covX.m)
    (hinter : covX.inter α ≤ f ⁻¹ᵁ covY.inter (ρ ∘ α)) :
    let x' : (cechDeRhamComplex sY covY).obj (Int.ofNat n) := x
    ((pullbackChainMap hf covX covY ρ hf_cov).f (Int.ofNat n) x' : (cechDeRhamBicomplex sX covX).totObj n) p q h α =
      deRhamMap (secPullback hf hinter) p (x p q h (ρ ∘ α)) := rfl

private lemma pullbackChainMap_f_three_eq_smul {X : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ X} (hf : f ≫ sX = sX)
    (cov : FinAffineCover X) (hf_cov : ∀ i : Fin cov.m, cov.open_ i ≤ f ⁻¹ᵁ cov.open_ (id i))
    (x : (cechDeRhamBicomplex sX cov).totObj 3) (lam : K)
    (h03 : ∀ α, x 0 3 ⟨rfl⟩ α = 0)
    (h12 : ∀ α, x 1 2 ⟨rfl⟩ α = 0)
    (v21 : ∀ α : Fin 2 → Fin cov.m, deRhamSec sX (cov.inter α) 2)
    (v30 : ∀ α : Fin 1 → Fin cov.m, deRhamSec sX (cov.inter α) 3)
    (hx21 : ∀ α, x 2 1 ⟨rfl⟩ α = v21 α)
    (hx30 : ∀ α, x 3 0 ⟨rfl⟩ α = v30 α)
    (h21 : ∀ α (hUU : cov.inter α ≤ f ⁻¹ᵁ cov.inter α),
      deRhamMap (secPullback hf hUU) 2 (v21 α) = lam • v21 α)
    (h30 : ∀ α (hUU : cov.inter α ≤ f ⁻¹ᵁ cov.inter α),
      deRhamMap (secPullback hf hUU) 3 (v30 α) = lam • v30 α) :
    let x' : (cechDeRhamComplex sX cov).obj 3 := x
    (pullbackChainMap hf cov cov id hf_cov).f 3 x' = lam • x' := by
  intro x'
  funext p q h α
  have hsum : p + q = 3 := h.down
  have hp3 : p ≤ 3 := by omega
  have hinter : cov.inter α ≤ f ⁻¹ᵁ cov.inter α := fun z hz => by
    rw [Scheme.Hom.mem_preimage]; simp only [FinAffineCover.inter, mem_opensInter] at hz ⊢
    intro m; exact hf_cov (α m) (hz m)
  have hstep : ((pullbackChainMap hf cov cov id hf_cov).f 3 x' : (cechDeRhamBicomplex sX cov).totObj 3) p q h α =
      deRhamMap (secPullback hf hinter) p (x p q h α) :=
    pullbackChainMap_f_apply hf cov cov id hf_cov 3 p q h x α hinter
  have hrhs : ((lam • x' : (cechDeRhamComplex sX cov).obj 3) : (cechDeRhamBicomplex sX cov).totObj 3) p q h α =
      lam • x p q h α := rfl
  change ((pullbackChainMap hf cov cov id hf_cov).f 3 x' : (cechDeRhamBicomplex sX cov).totObj 3) p q h α =
    ((lam • x' : (cechDeRhamComplex sX cov).obj 3) : (cechDeRhamBicomplex sX cov).totObj 3) p q h α
  rw [hstep, hrhs]
  interval_cases p
  · have hq3 : q = 3 := by omega
    subst hq3
    rw [h03, map_zero, smul_zero]
  · have hq2 : q = 2 := by omega
    subst hq2
    rw [h12, map_zero, smul_zero]
  · have hq1 : q = 1 := by omega
    subst hq1
    rw [hx21]
    exact h21 α hinter
  · have hq0 : q = 0 := by omega
    subst hq0
    rw [hx30]
    exact h30 α hinter

private lemma pullback_omegaR_cochain_abs (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (f : THScheme hH ⟶ THScheme hH) (hf : f ≫ sTH hH = sTH hH)
    (hf_cov : ∀ i : Fin (cov16 hH h6 hSmooth).m,
      (cov16 hH h6 hSmooth).open_ i ≤ f ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ (id i))
    (lam : K)
    (h21 : ∀ (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
      (hUi : letI := CyclicGradRing.gradedRing hH
        U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
      (hUj : letI := CyclicGradRing.gradedRing hH
        U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
      (hUU : U ≤ f ⁻¹ᵁ U),
      deRhamMap (secPullback hf hUU) 2 (omegaSec hH hP4 i j k hUi hUj) = lam • omegaSec hH hP4 i j k hUi hUj)
    (h30 : ∀ (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
      (hUi : letI := CyclicGradRing.gradedRing hH
        U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
      (hUU : U ≤ f ⁻¹ᵁ U),
      deRhamMap (secPullback hf hUU) 3 (tauSec hH hP4 i k hUi) = lam • tauSec hH hP4 i k hUi) :
    let x' : (cechDeRhamComplex (sTH hH) (cov16 hH h6 hSmooth)).obj 3 := omegaR_cochain hH hP4 h6 hSmooth
    (pullbackChainMap hf (cov16 hH h6 hSmooth) (cov16 hH h6 hSmooth) id hf_cov).f 3 x' = lam • x' :=
  pullbackChainMap_f_three_eq_smul hf (cov16 hH h6 hSmooth) hf_cov
    (omegaR_cochain hH hP4 h6 hSmooth) lam
    (omegaR_cochain_0_3 hH hP4 h6 hSmooth)
    (omegaR_cochain_1_2 hH hP4 h6 hSmooth)
    (fun α =>
      let h0 := opensInter_le (cov16 hH h6 hSmooth).open_ α 0
      let h1 := opensInter_le (cov16 hH h6 hSmooth).open_ α 1
      let h1k := le_basicOpen_gk_of_le hH (idxI (α 1)) (idxK (α 0)) (idxK (α 1)) h1
        (h0.trans (basicOpen_gk_le_Z hH (idxI (α 0)) (idxK (α 0))))
      omegaSec hH hP4 (idxI (α 0)) (idxI (α 1)) (idxK (α 0)) h0 h1k)
    (fun α => tauSec hH hP4 (idxI (α 0)) (idxK (α 0)) (opensInter_le (cov16 hH h6 hSmooth).open_ α 0))
    (fun α => omegaR_cochain_2_1 hH hP4 h6 hSmooth α)
    (omegaR_cochain_3_0 hH hP4 h6 hSmooth)
    (fun α hUU => h21 (idxI (α 0)) (idxI (α 1)) (idxK (α 0)) _ _ hUU)
    (fun α hUU => h30 (idxI (α 0)) (idxK (α 0)) _ hUU)

private lemma H_dR_pullback_mkH_three_eq_smul {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ X} (hf : f ≫ sX = sX)
    (cov : FinAffineCover X) (hcov : Nonempty (FinAffineCover X))
    (hf_cov : ∀ i : Fin cov.m, cov.open_ i ≤ f ⁻¹ᵁ cov.open_ (id i))
    (x : (cechDeRhamBicomplex sX cov).totObj 3)
    (hx : (cechDeRhamBicomplex sX cov).totD 3 x = 0) (r : K)
    (hfx : let x' : (cechDeRhamComplex sX cov).obj 3 := x
      (pullbackChainMap hf cov cov id hf_cov).f 3 x' = r • x') :
    H_dR_pullback hf hcov hcov 3 (mkH_dR_three sX cov hcov x hx) =
      r • mkH_dR_three sX cov hcov x hx := by
  unfold mkH_dR_three
  rw [H_dR_pullback_eq_pullbackChainMap hf hcov hcov cov cov id hf_cov 3,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, ← map_smul]
  exact congrArg (H_dR_equiv sX hcov cov 3)
    (mapH_mkH_eq_smul (pullbackChainMap hf cov cov id hf_cov) 3 x hx r hfx)

private theorem H_dR_pullback_omegaR_eq_smul (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (f : THScheme hH ⟶ THScheme hH) (hf : f ≫ sTH hH = sTH hH)
    (hf_cov : ∀ i : Fin (cov16 hH h6 hSmooth).m,
      (cov16 hH h6 hSmooth).open_ i ≤ f ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ (id i))
    (lam : K)
    (h21 : ∀ (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
      (hUi : letI := CyclicGradRing.gradedRing hH
        U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
      (hUj : letI := CyclicGradRing.gradedRing hH
        U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
      (hUU : U ≤ f ⁻¹ᵁ U),
      deRhamMap (secPullback hf hUU) 2 (omegaSec hH hP4 i j k hUi hUj) = lam • omegaSec hH hP4 i j k hUi hUj)
    (h30 : ∀ (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
      (hUi : letI := CyclicGradRing.gradedRing hH
        U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
      (hUU : U ≤ f ⁻¹ᵁ U),
      deRhamMap (secPullback hf hUU) 3 (tauSec hH hP4 i k hUi) = lam • tauSec hH hP4 i k hUi) :
    H_dR_pullback hf ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3
      (omegaR_class hH hP4 h6 hSmooth) =
    lam • omegaR_class hH hP4 h6 hSmooth :=
  H_dR_pullback_mkH_three_eq_smul (X := THScheme hH) (sX := sTH hH) (f := f) hf
    (cov16 hH h6 hSmooth) ⟨cov16 hH h6 hSmooth⟩ hf_cov
    (omegaR_cochain hH hP4 h6 hSmooth) (omegaR_cochain_closed hH hP4 h6 hSmooth) lam
    (pullback_omegaR_cochain_abs hH hP4 h6 hSmooth f hf hf_cov lam h21 h30)

/-- **Unified Diagonal-Automorphism Eigenvalue Theorem:**
If `φ : 𝒜 →+*ᵍ 𝒜` is a bijective `K`-linear graded automorphism scaling
`Z_s ↦ c_s Z_s`, `G_i ↦ cinv_i G_i`, `R ↦ μ R`, `∂_s R ↦ μ cinv_s ∂_s R`, `∂_i G_i ↦ cinv_i² ∂_i G_i`,
then `(Proj.map φ)^* [ω_R] = (μ * ∏ s, c_s) • [ω_R]` in `H³_{dR}(T_H / K)`! -/
theorem diagAut_pullback_omegaR (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H)
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ a : K, φ (CyclicGradRing.ofBase (MvPolynomial.C a)) =
      CyclicGradRing.ofBase (MvPolynomial.C a))
    (c cinv : Fin 5 → K) (hc : ∀ s, c s * cinv s = 1) (μ : K)
    (hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s)
    (hG : ∀ i, φ (G_hom H i) = cinv i • G_hom H i)
    (hR : φ (R_hom H P4) = μ • R_hom H P4)
    (hdR : ∀ s, φ (R_deriv H P4 s) = (μ * cinv s) • R_deriv H P4 s)
    (hdG : ∀ i, φ (G_deriv H i i) = (cinv i * cinv i) • G_deriv H i i) :
    H_dR_pullback (projMap_comp_sTH hH hφ_irr hφ_K) ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3
      (omegaR_class hH hP4 h6 hSmooth) =
    (μ * ∏ s : Fin 5, c s) • omegaR_class hH hP4 h6 hSmooth := by
  have hf_cov : ∀ i : Fin (cov16 hH h6 hSmooth).m,
      (cov16 hH h6 hSmooth).open_ i ≤ projMapTH hH φ hφ_irr ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ (id i) := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    intro α
    change Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H (idxI α) * Z_hom H (idxK α).castSucc) ≤
      Proj.basicOpen (CyclicGradRing.grade K H) (φ (G_hom H (idxI α) * Z_hom H (idxK α).castSucc))
    have hu : IsUnit (cinv (idxI α) * c (idxK α).castSucc) :=
      isUnit_iff_exists_inv.mpr ⟨c (idxI α) * cinv (idxK α).castSucc, by
        calc (cinv (idxI α) * c (idxK α).castSucc) * (c (idxI α) * cinv (idxK α).castSucc)
            = (c (idxI α) * cinv (idxI α)) * (c (idxK α).castSucc * cinv (idxK α).castSucc) := by ring
          _ = 1 := by rw [hc _, hc _, mul_one]⟩
    rw [map_mul, hG, hZ, smul_mul_smul_comm, basicOpen_smul_eq hH _ _ hu]
  exact H_dR_pullback_omegaR_eq_smul hH hP4 h6 hSmooth (projMapTH hH φ hφ_irr)
    (projMap_comp_sTH hH hφ_irr hφ_K) hf_cov (μ * ∏ s : Fin 5, c s)
    (fun i j k _ hUi hUj hUU => diagAut_pullback_omegaSec hH hP4 φ hφ_irr hφ_K c cinv hc μ hZ hG hR i j k hUi hUj hUU)
    (fun i k _ hUi hUU => diagAut_pullback_tauSec hH hP4 φ hφ_irr hφ_K c cinv hc μ hZ hG hR hdR hdG i k hUi hUU)

/-- Graded ring automorphism `ω_T` on `CyclicGradRing.grade K H` sending `u ↦ ζ u`. -/
def omegaAutGraded (ζ : K) (hζ : ζ ^ 3 = 1) :
    CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H where
  __ := (CyclicGradRing.omegaAut (K := K) (H := H) ζ hζ).toRingHom
  map_mem := fun {d x} hx => by
    refine ⟨hx.1, ?_, ?_⟩
    · have hx1 := hx.2.1; split_ifs at hx1 ⊢
      · change (ζ • x.p1).IsHomogeneous (d - 2)
        rw [MvPolynomial.smul_eq_C_mul]
        have hm := (MvPolynomial.isHomogeneous_C (Fin 4) ζ).mul hx1
        rwa [zero_add] at hm
      · change ζ • x.p1 = 0; rw [hx1, smul_zero]
    · have hx2 := hx.2.2; split_ifs at hx2 ⊢
      · change (ζ ^ 2 • x.p2).IsHomogeneous (d - 4)
        rw [MvPolynomial.smul_eq_C_mul]
        have hm := (MvPolynomial.isHomogeneous_C (Fin 4) (ζ ^ 2)).mul hx2
        rwa [zero_add] at hm
      · change ζ ^ 2 • x.p2 = 0; rw [hx2, smul_zero]

private lemma omegaAutGraded_ofBase (ζ : K) (hζ : ζ ^ 3 = 1) (p : MvPolynomial (Fin 4) K) :
    omegaAutGraded (H := H) ζ hζ (CyclicGradRing.ofBase p) = CyclicGradRing.ofBase p :=
  CyclicGradRing.ext rfl (smul_zero _) (smul_zero _)

private lemma omegaAutGraded_uGen (ζ : K) (hζ : ζ ^ 3 = 1) :
    omegaAutGraded (H := H) ζ hζ CyclicGradRing.uGen = ζ • CyclicGradRing.uGen :=
  CyclicGradRing.ext (smul_zero _).symm (by change ζ • (1 : MvPolynomial (Fin 4) K) = ζ • 1; rfl)
    (by change (ζ ^ 2) • (0 : MvPolynomial (Fin 4) K) = ζ • 0; rw [smul_zero, smul_zero])

/-- **`μ₃`-Eigenvalue Theorem:** `ω_T^* [ω_R] = ζ² • [ω_R]`! -/
theorem omegaAutTH_pullback_omegaR (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (ζ : K) (hζ : ζ ^ 3 = 1) :
    H_dR_pullback (projMap_comp_sTH hH
        (irrelevant_le_map_of_bij hH (φ := omegaAutGraded (H := H) ζ hζ)
          (CyclicGradRing.omegaAut (K := K) (H := H) ζ hζ).bijective)
        (fun a => omegaAutGraded_ofBase (H := H) ζ hζ (MvPolynomial.C a)))
      ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3 (omegaR_class hH hP4 h6 hSmooth) =
    (ζ ^ 2) • omegaR_class hH hP4 h6 hSmooth := by
  let φ := omegaAutGraded (H := H) ζ hζ
  have hφ_irr := irrelevant_le_map_of_bij hH (φ := φ)
    (CyclicGradRing.omegaAut (K := K) (H := H) ζ hζ).bijective
  have hφ_base : ∀ p, φ (CyclicGradRing.ofBase p) = CyclicGradRing.ofBase p :=
    omegaAutGraded_ofBase (H := H) ζ hζ
  have hφ_u : φ CyclicGradRing.uGen = ζ • CyclicGradRing.uGen :=
    omegaAutGraded_uGen (H := H) ζ hζ
  have hζ3 : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ]
  have hζ4 : ζ ^ 2 * ζ ^ 2 = ζ := by
    calc ζ ^ 2 * ζ ^ 2 = ζ ^ 3 * ζ := by ring
      _ = ζ := by rw [hζ, one_mul]
  let c : Fin 5 → K := ![1, 1, 1, 1, ζ]
  let cinv : Fin 5 → K := ![1, 1, 1, 1, ζ ^ 2]
  have hc : ∀ s, c s * cinv s = 1 := fun s => by fin_cases s <;> simp [c, cinv, hζ3]
  have hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s := fun s => by
    refine Fin.lastCases ?_ (fun j => ?_) s
    · change φ CyclicGradRing.uGen = ζ • CyclicGradRing.uGen; exact hφ_u
    · have hcj : c j.castSucc = 1 := by fin_cases j <;> rfl
      rw [Z_hom_castSucc, hcj, hφ_base, one_smul]
  have hG : ∀ i, φ (G_hom H i) = cinv i • G_hom H i := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change φ ((3 : K) • CyclicGradRing.uGen ^ 2) = (ζ ^ 2) • ((3 : K) • CyclicGradRing.uGen ^ 2)
      rw [show (3 : K) • (CyclicGradRing.uGen (H := H) ^ 2) =
        CyclicGradRing.ofBase (MvPolynomial.C (3 : K)) * CyclicGradRing.uGen ^ 2 from (Algebra.smul_def _ _),
        map_mul, map_pow, hφ_base, hφ_u, smul_pow, Algebra.mul_smul_comm]
    · have hcj : cinv j.castSucc = 1 := by fin_cases j <;> rfl
      rw [G_hom_castSucc, hcj, hφ_base, one_smul]
  have hR : φ (R_hom H P4) = ζ • R_hom H P4 := by
    change φ (CyclicGradRing.ofBase P4 * CyclicGradRing.uGen) = ζ • (CyclicGradRing.ofBase P4 * CyclicGradRing.uGen)
    rw [map_mul, hφ_base, hφ_u, Algebra.mul_smul_comm]
  have hdR : ∀ s, φ (R_deriv H P4 s) = (ζ * cinv s) • R_deriv H P4 s := fun s => by
    refine Fin.lastCases ?_ (fun j => ?_) s
    · change φ (CyclicGradRing.ofBase P4) = (ζ * ζ ^ 2) • CyclicGradRing.ofBase P4
      rw [hφ_base, hζ3, one_smul]
    · have hcj : cinv j.castSucc = 1 := by fin_cases j <;> rfl
      rw [R_deriv_castSucc, hcj, mul_one, map_mul, hφ_base, hφ_u, Algebra.mul_smul_comm]
  have hdG : ∀ i, φ (G_deriv H i i) = (cinv i * cinv i) • G_deriv H i i := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change φ ((6 : K) • CyclicGradRing.uGen) = (ζ ^ 2 * ζ ^ 2) • ((6 : K) • CyclicGradRing.uGen)
      rw [show (6 : K) • CyclicGradRing.uGen (H := H) =
        CyclicGradRing.ofBase (MvPolynomial.C (6 : K)) * CyclicGradRing.uGen from (Algebra.smul_def _ _),
        map_mul, hφ_base, hφ_u, hζ4, Algebra.mul_smul_comm]
    · have hcj : cinv j.castSucc = 1 := by fin_cases j <;> rfl
      have hGjj : G_deriv H j.castSucc j.castSucc = CyclicGradRing.ofBase (MvPolynomial.pderiv j (MvPolynomial.pderiv j H)) := by
        simp [G_deriv]
      rw [hGjj, hcj, mul_one, hφ_base, one_smul]
  have heig := diagAut_pullback_omegaR hH hP4 h6 hSmooth φ hφ_irr
    (fun a => omegaAutGraded_ofBase (H := H) ζ hζ (MvPolynomial.C a))
    c cinv hc ζ hZ hG hR hdR hdG
  have hprod : ζ * ∏ s : Fin 5, c s = ζ ^ 2 := by
    rw [Fin.prod_univ_five]; simp [c, sq]
  rwa [hprod] at heig

private lemma pderiv_sigmaPoly {K : Type*} [CommRing K] (j : Fin 4) (p : MvPolynomial (Fin 4) K) :
    MvPolynomial.pderiv j (CyclicGradRing.sigmaPoly K p) =
      (if j.val < 2 then (1 : K) else (-1 : K)) • CyclicGradRing.sigmaPoly K (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : CyclicGradRing.sigmaPoly K (MvPolynomial.C a) = MvPolynomial.C a :=
      (CyclicGradRing.sigmaPoly K).commutes a
    simp [hC]
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | mul_X u i ih =>
    have hXi : CyclicGradRing.sigmaPoly K (MvPolynomial.X i) =
        (if i.val < 2 then (1 : K) else (-1 : K)) • MvPolynomial.X i := by
      change MvPolynomial.aeval _ (MvPolynomial.X i) = _
      rw [MvPolynomial.aeval_X]
      by_cases hi : i.val < 2 <;> simp [hi]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hXi, ih,
      MvPolynomial.pderiv_X, (MvPolynomial.pderiv j).map_smul, MvPolynomial.pderiv_X]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, mul_one, map_one, smul_add]
      by_cases hi : i.val < 2 <;> simp [hi]
    · simp only [Pi.single_eq_of_ne hij, mul_zero, map_zero, zero_add, smul_zero]
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;> simp [hi, hj]

/-- Graded ring automorphism `σ_T` on `CyclicGradRing.grade K H` negating `x₂, x₃`. -/
def sigmaAutGraded (hH_even : CyclicGradRing.sigmaPoly K H = H) :
    CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H where
  __ := (CyclicGradRing.sigmaAut (K := K) (H := H) hH_even).toRingHom
  map_mem := fun {d x} hx => by
    have hsig_hom : ∀ (n : ℕ) (p : MvPolynomial (Fin 4) K), p.IsHomogeneous n →
        (CyclicGradRing.sigmaPoly K p).IsHomogeneous n := by
      intro n p hp
      rw [p.as_sum, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
      have hmon : CyclicGradRing.sigmaPoly K (MvPolynomial.monomial m (p.coeff m)) =
          MvPolynomial.monomial m (((-1 : K) ^ (m 2 + m 3)) * p.coeff m) := by
        change MvPolynomial.aeval _ (MvPolynomial.monomial m (p.coeff m)) = _
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
        simp only [show (0 : Fin 4).val < 2 by decide, show (1 : Fin 4).val < 2 by decide,
          show ¬((2 : Fin 4).val < 2) by decide, show ¬((3 : Fin 4).val < 2) by decide, ↓reduceIte]
        rw [neg_pow, neg_pow, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
          MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_neg, MvPolynomial.C_1, pow_add]
        ring
      rw [hmon]
      apply MvPolynomial.isHomogeneous_monomial
      have hdeg := hp (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
      change ∑ i ∈ m.support, m i = n
      rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hdeg
    refine ⟨hsig_hom d x.p0 hx.1, ?_, ?_⟩
    · have hx1 := hx.2.1; split_ifs at hx1 ⊢
      · exact hsig_hom (d - 2) x.p1 hx1
      · change CyclicGradRing.sigmaPoly K x.p1 = 0; rw [hx1, map_zero]
    · have hx2 := hx.2.2; split_ifs at hx2 ⊢
      · exact hsig_hom (d - 4) x.p2 hx2
      · change CyclicGradRing.sigmaPoly K x.p2 = 0; rw [hx2, map_zero]

private lemma sigmaAutGraded_ofBase (hH_even : CyclicGradRing.sigmaPoly K H = H)
    (p : MvPolynomial (Fin 4) K) :
    sigmaAutGraded (H := H) hH_even (CyclicGradRing.ofBase p) =
      CyclicGradRing.ofBase (CyclicGradRing.sigmaPoly K p) :=
  CyclicGradRing.ext rfl (map_zero _) (map_zero _)

private lemma sigmaAutGraded_uGen (hH_even : CyclicGradRing.sigmaPoly K H = H) :
    sigmaAutGraded (H := H) hH_even CyclicGradRing.uGen = CyclicGradRing.uGen :=
  CyclicGradRing.ext (map_zero _) (map_one _) (map_zero _)

/-- **`μ₂`-Eigenvalue Theorem:** when `σ(H) = H` and `σ(P₄) = -P₄`, `σ_T^* [ω_R] = -[ω_R]`! -/
theorem sigmaAutTH_pullback_omegaR (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (hH_even : CyclicGradRing.sigmaPoly K H = H)
    (hP4_odd : CyclicGradRing.sigmaPoly K P4 = -P4) :
    H_dR_pullback (projMap_comp_sTH hH
        (irrelevant_le_map_of_bij hH (φ := sigmaAutGraded (H := H) hH_even)
          (CyclicGradRing.sigmaAut (K := K) (H := H) hH_even).bijective)
        (fun a => (sigmaAutGraded_ofBase (H := H) hH_even (MvPolynomial.C a)).trans
          (congrArg CyclicGradRing.ofBase ((CyclicGradRing.sigmaPoly K).commutes a))))
      ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3 (omegaR_class hH hP4 h6 hSmooth) =
    -(omegaR_class hH hP4 h6 hSmooth) := by
  let φ := sigmaAutGraded (H := H) hH_even
  have hφ_irr := irrelevant_le_map_of_bij hH (φ := φ)
    (CyclicGradRing.sigmaAut (K := K) (H := H) hH_even).bijective
  have hφ_base : ∀ p, φ (CyclicGradRing.ofBase p) = CyclicGradRing.ofBase (CyclicGradRing.sigmaPoly K p) :=
    sigmaAutGraded_ofBase (H := H) hH_even
  have hφ_u : φ CyclicGradRing.uGen = CyclicGradRing.uGen :=
    sigmaAutGraded_uGen (H := H) hH_even
  have hofBase_smul : ∀ (a : K) (p : MvPolynomial (Fin 4) K),
      CyclicGradRing.ofBase (H := H) (a • p) = a • CyclicGradRing.ofBase (H := H) p := fun a p =>
    CyclicGradRing.ext rfl (smul_zero _).symm (smul_zero _).symm
  have hofBase_neg : ∀ (p : MvPolynomial (Fin 4) K),
      CyclicGradRing.ofBase (H := H) (-p) = (-1 : K) • CyclicGradRing.ofBase (H := H) p := fun p => by
    rw [← neg_one_smul K p, hofBase_smul]
  let c : Fin 5 → K := ![1, 1, -1, -1, 1]
  have hc : ∀ s, c s * c s = 1 := fun s => by fin_cases s <;> simp [c]
  have hsig_X : ∀ j : Fin 4, CyclicGradRing.sigmaPoly K (MvPolynomial.X j) =
      c j.castSucc • MvPolynomial.X j := fun j => by
    change MvPolynomial.aeval _ (MvPolynomial.X j) = _
    rw [MvPolynomial.aeval_X]
    fin_cases j <;> simp [c]
  have hsig_pderiv : ∀ (j : Fin 4) (p : MvPolynomial (Fin 4) K),
      CyclicGradRing.sigmaPoly K (MvPolynomial.pderiv j p) =
        c j.castSucc • MvPolynomial.pderiv j (CyclicGradRing.sigmaPoly K p) := fun j p => by
    have h1 := pderiv_sigmaPoly j p
    have hc_eq : (if j.val < 2 then (1 : K) else (-1 : K)) = c j.castSucc := by fin_cases j <;> simp [c]
    have hsq : c j.castSucc * c j.castSucc = 1 := hc j.castSucc
    rw [hc_eq] at h1
    have h2 := congrArg (fun q => c j.castSucc • q) h1
    rw [smul_smul, hsq, one_smul] at h2
    exact h2.symm
  have hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s := fun s => by
    refine Fin.lastCases ?_ (fun j => ?_) s
    · change φ CyclicGradRing.uGen = (1 : K) • CyclicGradRing.uGen; rw [hφ_u, one_smul]
    · rw [Z_hom_castSucc, hφ_base, hsig_X j, hofBase_smul]
  have hG : ∀ i, φ (G_hom H i) = c i • G_hom H i := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change φ ((3 : K) • CyclicGradRing.uGen ^ 2) = (1 : K) • ((3 : K) • CyclicGradRing.uGen ^ 2)
      rw [show (3 : K) • (CyclicGradRing.uGen (H := H) ^ 2) =
        CyclicGradRing.ofBase (MvPolynomial.C (3 : K)) * CyclicGradRing.uGen ^ 2 from (Algebra.smul_def _ _),
        map_mul, map_pow, hφ_base,
        show CyclicGradRing.sigmaPoly K (MvPolynomial.C (3 : K)) = MvPolynomial.C 3 from (CyclicGradRing.sigmaPoly K).commutes 3,
        hφ_u, one_smul]
    · rw [G_hom_castSucc, hφ_base, hsig_pderiv j H, hH_even, hofBase_smul]
  have hR : φ (R_hom H P4) = (-1 : K) • R_hom H P4 := by
    change φ (CyclicGradRing.ofBase P4 * CyclicGradRing.uGen) =
      (-1 : K) • (CyclicGradRing.ofBase P4 * CyclicGradRing.uGen)
    rw [map_mul, hφ_base, hP4_odd, hofBase_neg, hφ_u, Algebra.smul_mul_assoc]
  have hdR : ∀ s, φ (R_deriv H P4 s) = ((-1 : K) * c s) • R_deriv H P4 s := fun s => by
    refine Fin.lastCases ?_ (fun j => ?_) s
    · change φ (CyclicGradRing.ofBase P4) = ((-1 : K) * 1) • CyclicGradRing.ofBase P4
      rw [hφ_base, hP4_odd, hofBase_neg, mul_one]
    · rw [R_deriv_castSucc, map_mul, hφ_base, hsig_pderiv j P4, hP4_odd, map_neg, smul_neg,
        hofBase_neg, hofBase_smul, hφ_u, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_smul]
  have hdG : ∀ i, φ (G_deriv H i i) = (c i * c i) • G_deriv H i i := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change φ ((6 : K) • CyclicGradRing.uGen) = ((1 : K) * 1) • ((6 : K) • CyclicGradRing.uGen)
      rw [show (6 : K) • CyclicGradRing.uGen (H := H) =
        CyclicGradRing.ofBase (MvPolynomial.C (6 : K)) * CyclicGradRing.uGen from (Algebra.smul_def _ _),
        map_mul, hφ_base,
        show CyclicGradRing.sigmaPoly K (MvPolynomial.C (6 : K)) = MvPolynomial.C 6 from (CyclicGradRing.sigmaPoly K).commutes 6,
        hφ_u, mul_one, one_smul]
    · have hGjj : G_deriv H j.castSucc j.castSucc = CyclicGradRing.ofBase (MvPolynomial.pderiv j (MvPolynomial.pderiv j H)) := by
        simp [G_deriv]
      rw [hGjj, hφ_base, hsig_pderiv j, hsig_pderiv j H, hH_even, (MvPolynomial.pderiv j).map_smul,
        smul_smul, hofBase_smul]
  have heig := diagAut_pullback_omegaR hH hP4 h6 hSmooth φ hφ_irr
    (fun a => (sigmaAutGraded_ofBase (H := H) hH_even (MvPolynomial.C a)).trans
      (congrArg CyclicGradRing.ofBase ((CyclicGradRing.sigmaPoly K).commutes a)))
    c c hc (-1 : K) hZ hG hR hdR hdG
  have hprod : (-1 : K) * ∏ s : Fin 5, c s = -1 := by
    rw [Fin.prod_univ_five]; simp [c]
  rw [hprod, neg_one_smul] at heig
  exact heig

/-- On `T_H`, the complement `π⁻¹(U_H) = D_+(ofBase H)` coincides with `D_+(G_4) = D_+(3u²)`! -/
theorem basicOpen_ofBase_H_eq_G4 (h3 : IsUnit (3 : K)) :
    letI := CyclicGradRing.gradedRing hH
    Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase H) =
      Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H 4) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  ext x
  simp only [Proj.mem_basicOpen, SetLike.mem_coe, G_hom_last]
  have hiff : CyclicGradRing.ofBase (H := H) H ∈ x.asHomogeneousIdeal.toIdeal ↔
      (3 : K) • CyclicGradRing.uGen ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := by
    constructor
    · intro hH_mem
      have hu3 : CyclicGradRing.uGen ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [CyclicGradRing.uGen_cube]; exact neg_mem hH_mem
      have hu := x.isPrime.mem_of_pow_mem 3 hu3
      rw [Algebra.smul_def, pow_two]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hu)
    · intro h3u2
      have hu2 : CyclicGradRing.uGen ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := by
        have hsm := Ideal.mul_mem_left x.asHomogeneousIdeal.toIdeal
          (algebraMap K (CyclicGradRing K H) h3.unit⁻¹.1) h3u2
        rwa [← Algebra.smul_def, smul_smul, h3.val_inv_mul, one_smul] at hsm
      have hu := x.isPrime.mem_of_pow_mem 2 hu2
      have hu3 : CyclicGradRing.uGen ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [pow_succ]; exact Ideal.mul_mem_left _ _ hu
      rw [CyclicGradRing.uGen_cube] at hu3
      simpa using neg_mem hu3
  exact not_congr hiff

/-- Exact closed-form formula on `U ≤ D_+(G_4 · x_k) ⊆ π⁻¹(U_H)`:
`ω_{4, 4} = 0` and `τ_4 = (9 : K)⁻¹ • ((z_4² * P₄(z)) * H(z)⁻²) • Φ_4(z, dz)`! -/
theorem omegaSec_four_four (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H 4 * Z_hom H k.castSucc)) :
    omegaSec hH hP4 4 4 k hU hU = 0 := by
  unfold omegaSec; dsimp only
  rw [ThetaForm_self, smul_zero]

theorem tauSec_four_eq (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H 4 * Z_hom H k.castSucc)) :
    let hUZ := hU.trans (basicOpen_gk_le_Z hH 4 k)
    let A := Sec (sTH hH) U
    ((9 : A) * (MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hUZ j.castSucc) H) ^ 2) •
      tauSec hH hP4 4 k hU =
    (MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hUZ j.castSucc) P4 * (zSec hH k hUZ 4) ^ 2) •
      PhiForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K A (zSec hH k hUZ s)) 4 := by
  intro hUZ A
  unfold tauSec
  rw [smul_smul]
  refine congrArg (· • PhiForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K A (zSec hH k hUZ s)) 4) ?_
  have hH_eq : MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hUZ j.castSucc) H =
      -(zSec hH k hUZ 4) ^ 3 :=
    eq_neg_of_add_eq_zero_right (hypersurf_zSec hH k hUZ)
  have hG4 : GSec hH k hUZ 4 = (3 : A) * (zSec hH k hUZ 4) ^ 2 := by
    rw [GSec_last, Algebra.smul_def, map_ofNat]
  have hdG4 : dGSec hH k hUZ 4 4 = (6 : A) * zSec hH k hUZ 4 := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    unfold dGSec zSec
    have hdeg : 6 - wt5 (4 : Fin 5) - wt5 (4 : Fin 5) = wt5 (4 : Fin 5) := by decide
    have heq : G_deriv H 4 4 = (6 : K) • Z_hom H 4 := by simp [G_deriv, Z_hom_last]
    rw [secOf_congr_deg hH k hUZ hdeg heq _ ((CyclicGradRing.grade K H _).smul_mem 6 (Z_hom_mem H 4)),
      secOf_smul, Algebra.smul_def, map_ofNat]
  have h1 : (3 : A) * (zSec hH k hUZ 4) ^ 2 * GInvSec hH 4 k hU = 1 := by
    rw [← hG4]; exact GSec_mul_GInvSec hH 4 k hU
  rw [hH_eq, dRSec_last, RSec_eq_aeval_mul, hdG4]
  let P := MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hUZ j.castSucc) P4
  let u := zSec hH k hUZ 4
  let g := GInvSec hH 4 k hU
  change (9 : A) * (-u ^ 3) ^ 2 * -(P * g ^ 2 - P * u * ((6 : A) * u) * g ^ 3) = P * u ^ 2
  have h1' : (3 : A) * u ^ 2 * g = 1 := h1
  have hsq : (3 * u ^ 2 * g) ^ 2 = 1 := by rw [h1', one_pow]
  have hcu : (3 * u ^ 2 * g) ^ 3 = 1 := by rw [h1', one_pow]
  linear_combination (-P * u ^ 2) * hsq + (2 * P * u ^ 2) * hcu

private lemma eps5_id_val : eps5 ![0, 1, 2, 3, 4] = 1 := by
  have heq : (![0, 1, 2, 3, 4] : Fin 5 → Fin 5) = id := by funext i; fin_cases i <;> rfl
  rw [heq]; unfold eps5
  have hb : Function.Bijective (id : Fin 5 → Fin 5) := Function.bijective_id
  simp only [hb, ↓reduceDIte]
  have h1 : Equiv.ofBijective (id : Fin 5 → Fin 5) hb = 1 := by ext i; rfl
  rw [h1, map_one]; rfl

private lemma eps5_chart4 (k : Fin 4) :
    eps5 ![k.castSucc, 4, (k.succAbove 0).castSucc, (k.succAbove 1).castSucc, (k.succAbove 2).castSucc] =
      -((-1 : ℤ) ^ k.1) := by
  have h0 : eps5 ![0, 4, 1, 2, 3] = -1 := by
    have h1 := eps5_swap_34 0 1 2 3 4
    have h2 := eps5_swap_23 0 1 2 4 3
    have h3 := eps5_swap_12 0 1 4 2 3
    rw [h3, h2, h1, eps5_id_val]; norm_num
  have h1 : eps5 ![1, 4, 0, 2, 3] = 1 := by
    rw [eps5_swap_02 0 4 1 2 3, h0]; norm_num
  have h2 : eps5 ![2, 4, 0, 1, 3] = -1 := by
    rw [eps5_swap_03 1 4 0 2 3, h1]
  have h3 : eps5 ![3, 4, 0, 1, 2] = 1 := by
    rw [eps5_swap_04 2 4 0 1 3, h2]; norm_num
  fin_cases k
  · exact h0
  · change eps5 ![1, 4, (Fin.succAbove 1 0).castSucc, (Fin.succAbove 1 1).castSucc, (Fin.succAbove 1 2).castSucc] = _
    rw [show (Fin.succAbove (1 : Fin 4) 0).castSucc = (0 : Fin 5) by decide,
      show (Fin.succAbove (1 : Fin 4) 1).castSucc = (2 : Fin 5) by decide,
      show (Fin.succAbove (1 : Fin 4) 2).castSucc = (3 : Fin 5) by decide]
    simpa using h1
  · change eps5 ![2, 4, (Fin.succAbove 2 0).castSucc, (Fin.succAbove 2 1).castSucc, (Fin.succAbove 2 2).castSucc] = _
    rw [show (Fin.succAbove (2 : Fin 4) 0).castSucc = (0 : Fin 5) by decide,
      show (Fin.succAbove (2 : Fin 4) 1).castSucc = (1 : Fin 5) by decide,
      show (Fin.succAbove (2 : Fin 4) 2).castSucc = (3 : Fin 5) by decide]
    simpa using h2
  · change eps5 ![3, 4, (Fin.succAbove 3 0).castSucc, (Fin.succAbove 3 1).castSucc, (Fin.succAbove 3 2).castSucc] = _
    rw [show (Fin.succAbove (3 : Fin 4) 0).castSucc = (0 : Fin 5) by decide,
      show (Fin.succAbove (3 : Fin 4) 1).castSucc = (1 : Fin 5) by decide,
      show (Fin.succAbove (3 : Fin 4) 2).castSucc = (2 : Fin 5) by decide]
    simpa using h3

private lemma fin5_triple_mem_or_eq (k : Fin 4) (p q r : Fin 5)
    (hord : p < q ∧ q < r)
    (hne : p ≠ (k.succAbove 0).castSucc ∨ q ≠ (k.succAbove 1).castSucc ∨ r ≠ (k.succAbove 2).castSucc) :
    p = 4 ∨ q = 4 ∨ r = 4 ∨ p = k.castSucc ∨ q = k.castSucc ∨ r = k.castSucc := by
  revert k p q r hord hne; decide

private lemma fin5_mem_or_eq (k : Fin 4) (m : Fin 5) (hmk : m ≠ k.castSucc) :
    m = 4 ∨ m = (k.succAbove 0).castSucc ∨ m = (k.succAbove 1).castSucc ∨ m = (k.succAbove 2).castSucc := by
  revert k m hmk; decide

/-- Exact formula for `Φ_4(z, dz)` on chart `k : Fin 4` (where `z_k = 1`, `dz_k = 0`):
`Φ_4(z, dz) = -((-1)^k • dz_{p} ∧ dz_{q} ∧ dz_{r})` where `(p < q < r)` is `Fin 4 \ {k}`! -/
theorem PhiForm_four_on_chart (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    let A := Sec (sTH hH) U
    let Dz : Fin 4 → KaehlerDifferential K A := fun j =>
      KaehlerDifferential.D K A (zSec hH k hU j.castSucc)
    (PhiForm (zSec hH k hU) (fun s => KaehlerDifferential.D K A (zSec hH k hU s)) 4).1 =
    -((-1 : ℤ) ^ k.1 • (ExteriorAlgebra.ι A (Dz (k.succAbove 0)) *
      ExteriorAlgebra.ι A (Dz (k.succAbove 1)) * ExteriorAlgebra.ι A (Dz (k.succAbove 2)))) := by
  intro A Dz
  have hzk : zSec hH k hU k.castSucc = 1 := zSec_self hH k hU
  have hDzk : KaehlerDifferential.D K A (zSec hH k hU k.castSucc) = 0 := by
    rw [hzk, Derivation.map_one_eq_zero]
  rw [PhiForm, sumTriples_val]
  let p0 : Fin 5 := (k.succAbove 0).castSucc
  let q0 : Fin 5 := (k.succAbove 1).castSucc
  let r0 : Fin 5 := (k.succAbove 2).castSucc
  have hlt0 : p0 < q0 ∧ q0 < r0 := by
    fin_cases k <;> decide
  have hterm0 : ∀ p q r : Fin 5, (p ≠ p0 ∨ q ≠ q0 ∨ r ≠ r0) →
      (if p < q ∧ q < r then
        (∑ m : Fin 5, (wt5 m : A) * zSec hH k hU m * (eps5 ![m, 4, p, q, r] : A)) •
          (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (zSec hH k hU p)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (zSec hH k hU q)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (zSec hH k hU r)))
      else 0) = 0 := by
    intro p q r hne
    by_cases hord : p < q ∧ q < r
    · simp only [hord]
      have hbad := fin5_triple_mem_or_eq k p q r hord hne
      rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 : ∀ m : Fin 5, eps5 ![m, 4, 4, q, r] = 0 := fun m =>
          eps5_eq_zero_of_eq (a := 1) (b := 2) (by decide) rfl
        simp [h0]
      · have h0 : ∀ m : Fin 5, eps5 ![m, 4, p, 4, r] = 0 := fun m =>
          eps5_eq_zero_of_eq (a := 1) (b := 3) (by decide) rfl
        simp [h0]
      · have h0 : ∀ m : Fin 5, eps5 ![m, 4, p, q, 4] = 0 := fun m =>
          eps5_eq_zero_of_eq (a := 1) (b := 4) (by decide) rfl
        simp [h0]
      · simp [hDzk]
      · simp [hDzk]
      · simp [hDzk]
    · simp only [hord, ↓reduceIte]
  rw [Finset.sum_eq_single p0
      (fun p _ hp => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => hterm0 p q r (Or.inl hp))
      (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single q0
      (fun q _ hq => Finset.sum_eq_zero fun r _ => hterm0 p0 q r (Or.inr (Or.inl hq)))
      (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single r0
      (fun r _ hr => hterm0 p0 q0 r (Or.inr (Or.inr hr)))
      (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [hlt0, and_self, ↓reduceIte]
  have hm_eq : ∑ m : Fin 5, (wt5 m : A) * zSec hH k hU m * (eps5 ![m, 4, p0, q0, r0] : A) =
      ((-((-1 : ℤ) ^ k.1) : ℤ) : A) := by
    rw [Finset.sum_eq_single k.castSucc]
    · have hwk : wt5 k.castSucc = 1 := by fin_cases k <;> decide
      rw [hwk, Nat.cast_one, hzk, mul_one, one_mul]
      exact congrArg (Int.cast (R := A)) (eps5_chart4 k)
    · intro m _ hmk
      have hdup := fin5_mem_or_eq k m hmk
      rcases hdup with rfl | rfl | rfl | rfl
      · rw [eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) rfl]; simp
      · rw [eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl]; simp
      · rw [eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl]; simp
      · rw [eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) rfl]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hm_eq]
  change (((-((-1 : ℤ) ^ k.1) : ℤ) : A)) •
    (ExteriorAlgebra.ι A (Dz (k.succAbove 0)) *
      ExteriorAlgebra.ι A (Dz (k.succAbove 1)) * ExteriorAlgebra.ι A (Dz (k.succAbove 2))) = _
  fin_cases k <;> simp [pow_succ]

/-- Index injection `Fin 4 → Fin 16` selecting the 4 opens `U_{4, k} = D_+(G_4 · x_k)` covering
`π⁻¹(U_H) = D_+(ofBase H)`. -/
def idx4to16 (k : Fin 4) : Fin 16 :=
  idx16Equiv.symm ⟨(4, k), by change (4 : ℕ) ≠ k.val; have := k.isLt; omega⟩

lemma idxI_idx4to16 (k : Fin 4) : idxI (idx4to16 k) = 4 := by
  simp [idxI, idx4to16]

lemma idxK_idx4to16 (k : Fin 4) : idxK (idx4to16 k) = k := by
  simp [idxK, idx4to16]

/-- The affine open complement `U_H^T = π⁻¹(U_H) = D_+(ofBase H) = D_+(G_4) ⊂ T_H`. -/
def UHT : (THScheme hH).Opens :=
  letI := CyclicGradRing.gradedRing hH
  Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase H)

/-- The 4-open affine cover `{D_+(G_4 · x_k)}` of `U_H^T` as a subcover of `cov16`. -/
def cov4UH (h6 : IsUnit (6 : K)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    FinAffineCover (UHT hH).toScheme where
  m := 4
  open_ k := (UHT hH).ι ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ (idx4to16 k)
  isAffine k := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    have h3 : IsUnit (3 : K) :=
      isUnit_of_mul_isUnit_right (show IsUnit ((2 : K) * 3) by rw [show (2 : K) * 3 = 6 by ring]; exact h6)
    have hle : (cov16 hH h6 hSmooth).open_ (idx4to16 k) ≤ UHT hH := by
      change Proj.basicOpen (CyclicGradRing.grade K H)
          (G_hom H (idxI (idx4to16 k)) * Z_hom H (idxK (idx4to16 k)).castSucc) ≤
        Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase H)
      rw [idxI_idx4to16, idxK_idx4to16, basicOpen_ofBase_H_eq_G4 hH h3]
      exact Proj.basicOpen_mono (CyclicGradRing.grade K H) _ _ ⟨Z_hom H k.castSucc, rfl⟩
    exact ((cov16 hH h6 hSmooth).isAffine (idx4to16 k)).preimage_of_isOpenImmersion (UHT hH).ι
      (by rw [Scheme.Opens.opensRange_ι]; exact hle)
  covers := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    have h3 : IsUnit (3 : K) :=
      isUnit_of_mul_isUnit_right (show IsUnit ((2 : K) * 3) by rw [show (2 : K) * 3 = 6 by ring]; exact h6)
    refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
    have hxG4 : G_hom H 4 ∉ x.1.asHomogeneousIdeal.toIdeal := by
      have hxH : x.1 ∈ Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase H) := x.2
      rw [basicOpen_ofBase_H_eq_G4 hH h3, Proj.mem_basicOpen] at hxH
      exact hxH
    have hexK : ∃ k : Fin 4, Z_hom H k.castSucc ∉ x.1.asHomogeneousIdeal.toIdeal := by
      have hxCov : x.1 ∈ ⨆ α : Fin (cov16 hH h6 hSmooth).m, (cov16 hH h6 hSmooth).open_ α := by
        rw [(cov16 hH h6 hSmooth).covers]; trivial
      obtain ⟨α, hα⟩ := Opens.mem_iSup.mp hxCov
      refine ⟨idxK α, ?_⟩
      exact (Proj.mem_basicOpen _ _ x.1).mp (basicOpen_gk_le_Z hH (idxI α) (idxK α) hα)
    obtain ⟨k, hk⟩ := hexK
    refine ⟨k, ?_⟩
    rw [Scheme.Hom.mem_preimage]
    change x.1 ∈ Proj.basicOpen (CyclicGradRing.grade K H)
      (G_hom H (idxI (idx4to16 k)) * Z_hom H (idxK (idx4to16 k)).castSucc)
    rw [idxI_idx4to16, idxK_idx4to16, Proj.mem_basicOpen]
    intro hmem
    rcases x.1.isPrime.mem_or_mem hmem with h1 | h2
    · exact hxG4 h1
    · exact hk h2

private lemma omegaSec_eq_zero_of_eq {i j : Fin 5} (hij : i = j) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc)) :
    omegaSec hH hP4 i j k hUi hUj = 0 := by
  subst hij; unfold omegaSec; dsimp only; rw [ThetaForm_self, smul_zero]

/-- Cochain-level restriction of `omegaR_cochain` to `U_H^T` along `cov4UH` has ZERO `(2, 1)` part! -/
theorem omegaR_restrict_cov4UH_two_one (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 2 → Fin 4) :
    (pullbackChainMap (f := (UHT hH).ι) (sX := (UHT hH).ι ≫ sTH hH) (sY := sTH hH) rfl
      (cov4UH hH h6 hSmooth) (cov16 hH h6 hSmooth) idx4to16 (fun _ => le_refl _)).f 3
      (omegaR_cochain hH hP4 h6 hSmooth) 2 1 ⟨rfl⟩ α = 0 := by
  let β : Fin 2 → Fin (cov16 hH h6 hSmooth).m := idx4to16 ∘ α
  have hinter : (cov4UH hH h6 hSmooth).inter α ≤
      (UHT hH).ι ⁻¹ᵁ (cov16 hH h6 hSmooth).inter β := fun x hx => by
    rw [Scheme.Hom.mem_preimage]
    exact (mem_opensInter _ _ _).mpr fun m => (mem_opensInter _ _ _).mp hx m
  have hzero : omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩ β = 0 :=
    (omegaR_cochain_2_1 hH hP4 h6 hSmooth β).trans
      (omegaSec_eq_zero_of_eq hH hP4 ((idxI_idx4to16 (α 0)).trans (idxI_idx4to16 (α 1)).symm) _ _ _)
  refine (pullbackChainMap_f_apply (f := (UHT hH).ι) (sX := (UHT hH).ι ≫ sTH hH) (sY := sTH hH) rfl
      (cov4UH hH h6 hSmooth) (cov16 hH h6 hSmooth) idx4to16 (fun _ => le_refl _) 3 2 1 ⟨rfl⟩
      (omegaR_cochain hH hP4 h6 hSmooth) α hinter).trans ?_
  change deRhamMap (secPullback (f := (UHT hH).ι) (sX := (UHT hH).ι ≫ sTH hH) (sY := sTH hH) rfl hinter) 2
      (omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩ β) = 0
  rw [hzero, map_zero]

end EigenvaluesAndRestriction

end SmoothThreefold

end GeneralCY3

/-! ## Part 4: Specialization to Universal `T_K` (`four-plus-two-residual`) -/

section UniversalTK

open FptNormContactMap

private theorem isUnit_six_K : IsUnit (6 : K) :=
  isUnit_iff_ne_zero.mpr (by norm_num)

/-- Smoothness of `FptSymbols.genericH` directly from `FptNormContactMap.genericH_deg65_homog_mem`. -/
theorem genericH_smooth :
    ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j FptSymbols.genericH) := by
  intro k
  refine ⟨65, ?_⟩
  have hk : (Finsupp.single k 65) 0 + (Finsupp.single k 65) 1 +
      (Finsupp.single k 65) 2 + (Finsupp.single k 65) 3 = 65 := by fin_cases k <;> simp
  obtain ⟨q, _, hq⟩ := genericH_deg65_homog_mem (Finsupp.single k 65) hk
  rw [MvPolynomial.X_pow_eq_monomial, hq]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Concrete `σ`-odd degree-4 test polynomial `P₄ = x₀³ x₂ ∈ K[x₀, x₁, x₂, x₃]`. -/
def P4_test : MvPolynomial (Fin 4) K := MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2

theorem P4_test_isHomogeneous : P4_test.IsHomogeneous 4 := by
  have h0 : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K 0
  have h2 : (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K 2
  simpa [P4_test] using (h0.pow 3).mul h2

theorem P4_test_sigma_odd : CyclicGradRing.sigmaPoly K P4_test = -P4_test := by
  have h0 : CyclicGradRing.sigmaPoly K (MvPolynomial.X (0 : Fin 4)) = MvPolynomial.X 0 := by
    change MvPolynomial.aeval _ (MvPolynomial.X 0) = _; simp
  have h2 : CyclicGradRing.sigmaPoly K (MvPolynomial.X (2 : Fin 4)) = -MvPolynomial.X 2 := by
    change MvPolynomial.aeval _ (MvPolynomial.X 2) = _; simp
  simp only [P4_test, map_mul, map_pow, h0, h2, mul_neg]

/-- Canonical 16-open smooth affine cover of `T_K`. -/
def cov16_TK : FinAffineCover T_K :=
  cov16 genericH_isHomogeneous isUnit_six_K genericH_smooth

/-- Witness that `T_K` admits a finite affine cover. -/
theorem hTK_cov : Nonempty (FinAffineCover T_K) := ⟨cov16_TK⟩

lemma sTH_genericH_eq_sTK : sTH genericH_isHomogeneous = sTK := by
  unfold sTH sTK
  refine congrArg (Proj.toSpecZero TKGrad ≫ Spec.map ·) ?_
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  rfl

/-- Canonical identification morphism `T_K ⟶ THScheme genericH_isHomogeneous`. -/
def idTK_to_TH : T_K ⟶ THScheme genericH_isHomogeneous := 𝟙 T_K

lemma idTK_to_TH_comp : idTK_to_TH ≫ sTH genericH_isHomogeneous = sTK := by
  change 𝟙 T_K ≫ sTH genericH_isHomogeneous = sTK
  rw [Category.id_comp]
  exact sTH_genericH_eq_sTK

/-- `IsSeparated` instance on `THScheme genericH_isHomogeneous` matching `GeneralCY3`. -/
private theorem thSep_genericH : (THScheme genericH_isHomogeneous).IsSeparated :=
  letI := CyclicGradRing.gradedRing genericH_isHomogeneous
  Proj.instIsSeparated (CyclicGradRing.grade K FptSymbols.genericH)

theorem omegaTK_comp_sTK : omegaTK ≫ sTK = sTK := by
  rw [← sTH_genericH_eq_sTK]
  exact projMap_comp_sTH genericH_isHomogeneous _
    (fun _ => by apply CyclicGradRing.ext <;> simp [omegaGraded, CyclicGradRing.omegaAut, CyclicGradRing.ofBase])

theorem sigmaTK_comp_sTK : sigmaTK ≫ sTK = sTK := by
  rw [← sTH_genericH_eq_sTK]
  exact projMap_comp_sTH genericH_isHomogeneous _
    (fun a => by
      apply CyclicGradRing.ext
      · exact (CyclicGradRing.sigmaPoly K).commutes a
      · exact map_zero (CyclicGradRing.sigmaPoly K)
      · exact map_zero (CyclicGradRing.sigmaPoly K))

private lemma H_dR_pullback_congr_eq {R : Type} [CommRing R] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
    {f g : X ⟶ Y} (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    H_dR_pullback hf hX hY n = H_dR_pullback hg hX hY n := by
  subst hfg; rfl

private lemma H_dR_pullback_conj_smul {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep₁ : Y.IsSeparated) {hYsep₂ : Y.IsSeparated}
    {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
    {g : Y ⟶ Y} {hg : g ≫ sY = sY}
    {hY : Nonempty (FinAffineCover Y)} {n : ℤ} {x : H_dR sY hY n} {r : R}
    (heig : @H_dR_pullback R _ Y Y hYsep₂ hYsep₂ sY sY g hg hY hY n x = r • x)
    {ι : X ⟶ Y} (hι : ι ≫ sY = sX)
    {f : X ⟶ X} (hf : f ≫ sX = sX)
    (hcomm : f ≫ ι = ι ≫ g)
    (hX : Nonempty (FinAffineCover X)) :
    @H_dR_pullback R _ X X hXsep hXsep sX sX f hf hX hX n
      (@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n x) =
      r • @H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n x := by
  have hse : hYsep₁ = hYsep₂ := Subsingleton.elim _ _
  subst hse
  have h1 := @H_dR_pullback_comp R _ X X Y hXsep hXsep hYsep₁ sX sX sY f ι hf hι hX hX hY n
  have h2 := @H_dR_pullback_comp R _ X Y Y hXsep hYsep₁ hYsep₁ sX sY sY ι g hι hg hX hY hY n
  have h3 := @H_dR_pullback_congr_eq R _ X Y hXsep hYsep₁ sX sY (f ≫ ι) (ι ≫ g) hcomm
    (by rw [Category.assoc, hι, hf]) (by rw [Category.assoc, hg, hι]) hX hY n
  calc @H_dR_pullback R _ X X hXsep hXsep sX sX f hf hX hX n
        (@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n x)
      = ((@H_dR_pullback R _ X X hXsep hXsep sX sX f hf hX hX n).comp
          (@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n)) x := rfl
    _ = @H_dR_pullback R _ X Y hXsep hYsep₁ sX sY (f ≫ ι) (by rw [Category.assoc, hι, hf]) hX hY n x :=
          (LinearMap.congr_fun h1 x).symm
    _ = @H_dR_pullback R _ X Y hXsep hYsep₁ sX sY (ι ≫ g) (by rw [Category.assoc, hg, hι]) hX hY n x :=
          LinearMap.congr_fun h3 x
    _ = ((@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n).comp
          (@H_dR_pullback R _ Y Y hYsep₁ hYsep₁ sY sY g hg hY hY n)) x :=
          LinearMap.congr_fun h2 x
    _ = @H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n
          (@H_dR_pullback R _ Y Y hYsep₁ hYsep₁ sY sY g hg hY hY n x) := rfl
    _ = @H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n (r • x) :=
          congrArg (@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n) heig
    _ = r • @H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n x :=
          map_smul (@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n) r x

private lemma H_dR_pullback_conj_neg {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep₁ : Y.IsSeparated) {hYsep₂ : Y.IsSeparated}
    {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
    {g : Y ⟶ Y} {hg : g ≫ sY = sY}
    {hY : Nonempty (FinAffineCover Y)} {n : ℤ} {x : H_dR sY hY n}
    (heig : @H_dR_pullback R _ Y Y hYsep₂ hYsep₂ sY sY g hg hY hY n x = -x)
    {ι : X ⟶ Y} (hι : ι ≫ sY = sX)
    {f : X ⟶ X} (hf : f ≫ sX = sX)
    (hcomm : f ≫ ι = ι ≫ g)
    (hX : Nonempty (FinAffineCover X)) :
    @H_dR_pullback R _ X X hXsep hXsep sX sX f hf hX hX n
      (@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n x) =
      -(@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n x) := by
  have h1 := H_dR_pullback_conj_smul hXsep hYsep₁ (hYsep₂ := hYsep₂) (r := (-1 : R))
    (by rwa [neg_one_smul]) hι hf hcomm hX
  rwa [neg_one_smul] at h1

private theorem proj_map_congr_TH {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {f g : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H} (h : f = g)
    (hf : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map f)
    (hg : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map g) :
    projMapTH hH f hf = projMapTH hH g hg := by
  subst h; rfl

/-- Wrapper around `H_dR_pullback` applied to a cohomology class. -/
def applyPullback {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep : Y.IsSeparated)
    {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (x : H_dR sY hY n) : H_dR sX hX n :=
  @H_dR_pullback R _ X Y hXsep hYsep sX sY f hf hX hY n x

lemma applyPullback_eq {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep : Y.IsSeparated)
    {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (x : H_dR sY hY n) :
    applyPullback hXsep hYsep hf hX hY n x =
      @H_dR_pullback R _ X Y hXsep hYsep sX sY f hf hX hY n x := rfl

private lemma exists_conj_pair {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep₁ : Y.IsSeparated) {hYsep₂ hYsep₃ : Y.IsSeparated}
    {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
    {g₁ g₂ : Y ⟶ Y} {hg₁ : g₁ ≫ sY = sY} {hg₂ : g₂ ≫ sY = sY}
    {hY : Nonempty (FinAffineCover Y)} {n : ℤ} {x : H_dR sY hY n} {r : R}
    (heig₁ : @H_dR_pullback R _ Y Y hYsep₂ hYsep₂ sY sY g₁ hg₁ hY hY n x = r • x)
    (heig₂ : @H_dR_pullback R _ Y Y hYsep₃ hYsep₃ sY sY g₂ hg₂ hY hY n x = -x)
    (r' : R) (hr : r = r')
    {ι : X ⟶ Y} (hι : ι ≫ sY = sX)
    {f₁ f₂ : X ⟶ X} (hf₁ : f₁ ≫ sX = sX) (hf₂ : f₂ ≫ sX = sX)
    (hcomm₁ : f₁ ≫ ι = ι ≫ g₁) (hcomm₂ : f₂ ≫ ι = ι ≫ g₂)
    (hX : Nonempty (FinAffineCover X)) :
    ∃ y : H_dR sX hX n,
      y = applyPullback hXsep hYsep₁ hι hX hY n x ∧
      @H_dR_pullback R _ X X hXsep hXsep sX sX f₁ hf₁ hX hX n y = r' • y ∧
      @H_dR_pullback R _ X X hXsep hXsep sX sX f₂ hf₂ hX hX n y = -y := by
  subst hr
  exact ⟨applyPullback hXsep hYsep₁ hι hX hY n x, rfl,
    H_dR_pullback_conj_smul hXsep hYsep₁ heig₁ hι hf₁ hcomm₁ hX,
    H_dR_pullback_conj_neg hXsep hYsep₁ heig₂ hι hf₂ hcomm₂ hX⟩

private theorem exists_omegaR_TK_bundle :
    ∃ y : H_dR sTK hTK_cov 3,
      y = applyPullback (inferInstance : T_K.IsSeparated) thSep_genericH
            idTK_to_TH_comp hTK_cov
            ⟨cov16 genericH_isHomogeneous isUnit_six_K genericH_smooth⟩ 3
            (omegaR_class genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_K genericH_smooth) ∧
      H_dR_pullback omegaTK_comp_sTK hTK_cov hTK_cov 3 y = (zeta3K ^ 2) • y ∧
      H_dR_pullback sigmaTK_comp_sTK hTK_cov hTK_cov 3 y = -y := by
  have hb := exists_conj_pair (inferInstance : T_K.IsSeparated) thSep_genericH
    (omegaAutTH_pullback_omegaR genericH_isHomogeneous P4_test_isHomogeneous
      isUnit_six_K genericH_smooth zeta3K zeta3K_cube)
    (sigmaAutTH_pullback_omegaR genericH_isHomogeneous P4_test_isHomogeneous
      isUnit_six_K genericH_smooth genericH_sigma_even P4_test_sigma_odd)
    (zeta3K * zeta3K) (by rw [sq])
    idTK_to_TH_comp omegaTK_comp_sTK sigmaTK_comp_sTK
    (by
      change omegaTK ≫ 𝟙 T_K = 𝟙 T_K ≫ projMapTH genericH_isHomogeneous _ _
      rw [Category.comp_id, Category.id_comp]
      exact (proj_map_congr_TH genericH_isHomogeneous (GradedRingHom.ext fun _ => rfl) _ _).symm)
    (by
      change sigmaTK ≫ 𝟙 T_K = 𝟙 T_K ≫ projMapTH genericH_isHomogeneous _ _
      rw [Category.comp_id, Category.id_comp]
      exact (proj_map_congr_TH genericH_isHomogeneous (GradedRingHom.ext fun _ => rfl) _ _).symm)
    hTK_cov
  rcases hb with ⟨y, h1, h2, h3⟩
  refine ⟨y, ?_, ?_, ?_⟩
  · exact h1
  · rw [sq, h2]
  · rw [h3]

/-- The canonical Carlson–Griffiths cohomology class `omegaR_TK ∈ H³_{dR}(T_K / K)`
built from `P₄ = x₀³ x₂`. -/
def omegaR_TK : H_dR sTK hTK_cov 3 :=
  Classical.choose exists_omegaR_TK_bundle

/-- Exact identification of `omegaR_TK` as the pullback of `omegaR_class` along `idTK_to_TH`. -/
theorem omegaR_TK_eq :
    omegaR_TK = applyPullback (inferInstance : T_K.IsSeparated) thSep_genericH
      idTK_to_TH_comp hTK_cov
      ⟨cov16 genericH_isHomogeneous isUnit_six_K genericH_smooth⟩ 3
      (omegaR_class genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_K genericH_smooth) :=
  (Classical.choose_spec exists_omegaR_TK_bundle).1

/-- **`μ₃`-Eigenvalue on `T_K`:** `ω_T^* (omegaR_TK) = ζ₃² • omegaR_TK`! -/
theorem omegaTK_pullback_omegaR_TK :
    H_dR_pullback omegaTK_comp_sTK hTK_cov hTK_cov 3 omegaR_TK =
      (zeta3K ^ 2) • omegaR_TK :=
  (Classical.choose_spec exists_omegaR_TK_bundle).2.1

/-- **`μ₂`-Eigenvalue on `T_K`:** `σ_T^* (omegaR_TK) = -omegaR_TK`! -/
theorem sigmaTK_pullback_omegaR_TK :
    H_dR_pullback sigmaTK_comp_sTK hTK_cov hTK_cov 3 omegaR_TK = -omegaR_TK :=
  (Classical.choose_spec exists_omegaR_TK_bundle).2.2

/-- Cochain-level exact restriction of `omegaR_TK` to `π⁻¹(U_H) = D_+(ofBase H_t)`! -/
theorem omegaR_TK_restrict_UH_two_one (α : Fin 2 → Fin 4) :
    (pullbackChainMap (f := (UHT genericH_isHomogeneous).ι)
      (sX := (UHT genericH_isHomogeneous).ι ≫ sTH genericH_isHomogeneous)
      (sY := sTH genericH_isHomogeneous) rfl
      (cov4UH genericH_isHomogeneous isUnit_six_K genericH_smooth)
      (cov16 genericH_isHomogeneous isUnit_six_K genericH_smooth) idx4to16 (fun _ => le_refl _)).f 3
      (omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_K genericH_smooth) 2 1 ⟨rfl⟩ α = 0 :=
  omegaR_restrict_cov4UH_two_one genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_K genericH_smooth α

end UniversalTK

end FptCechOmegaLift
