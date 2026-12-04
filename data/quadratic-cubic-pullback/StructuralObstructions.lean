import HodgeTarget
import Proposal.Quadrics
import Proposal.PiolaPullback
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Structural obstructions and canonical socle decomposition

Establishes three sorry-free structural theorems for `quadratic-cubic-pullback`:

1. **Full mixed bidegree contraction rank (`rk F_{4,2} = rk F_{2,4} = 6`)**: explicit
   triangular `6 × 6` submatrices of `HodgeSubmission.F` have nonzero determinants,
   placing `F` outside both orientations of the ternary quadratic-net locus of
   Chapter 3C.
2. **Jacobian-ring linear independence of `[A]` and `[δ]`**: using `ℚ`-linear descent
   and good Fermat reduction modulo `5`, no nontrivial `ℂ`-linear combination
   `a * A + b * δ` lies in the Jacobian ideal `J(F)`.
3. **Canonical socle/trace decomposition**: there exists a unique scalar `c : ℂ`
   such that `A - C c * δ = ∑ k, Q k * H k` with `Y`-odd quartics `H k`, and
   moreover `c ≠ 0` (proved conceptually via the `(Q₀, Q₃)` congruence modulo `125`
   and mod-5 Koszul-syzygy lifting).
-/

set_option autoImplicit false

noncomputable section

namespace QuadraticCubicPullback

open MvPolynomial HodgeComputer HodgeComputer.Sextic
open scoped BigOperators

private theorem coeff_zero' {σ R : Type*} [CommRing R] (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff m = 0 := rfl

private theorem coeff_add' {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := rfl

private theorem coeff_sub' {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m := rfl

private theorem coeff_neg' {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (-p).coeff m = -(p.coeff m) := rfl

private theorem coeff_smul' {σ R : Type*} [CommRing R] (r : R) (p : MvPolynomial σ R)
    (m : σ →₀ ℕ) :
    (r • p).coeff m = r * p.coeff m := rfl

/-! ### Part 1: Mixed bidegree contraction rank-6 obstruction -/

/-- Monomial exponent vector from six natural numbers. -/
def monom6 (e0 e1 e2 e3 e4 e5 : ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![e0, e1, e2, e3, e4, e5]

@[simp] theorem monom6_apply (e0 e1 e2 e3 e4 e5 : ℕ) (i : Fin 6) :
    monom6 e0 e1 e2 e3 e4 e5 i = (![e0, e1, e2, e3, e4, e5] : Fin 6 → ℕ) i := rfl

@[simp] private theorem weight_one_single (k : Fin 6) (n : ℕ) :
    (Finsupp.weight 1) (Finsupp.single k n) = n := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem yParity_single_two (k : Fin 6) :
    (Finsupp.single k 2 3 + Finsupp.single k 2 4 + Finsupp.single k 2 5) % 2 = 0 := by
  fin_cases k <;> simp

/-- Zeroing out variables with exponent `0` in `m` preserves `coeff m`. -/
theorem coeff_killZero {σ R : Type*} [CommRing R] [DecidableEq σ]
    (m : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (MvPolynomial.eval₂Hom C (fun i => if m i = 0 then 0 else X i) P).coeff m = P.coeff m := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    simp only [eval₂Hom_monomial, Finsupp.prod]
    have hprod :
        (∏ i ∈ d.support, (if m i = 0 then (0 : MvPolynomial σ R) else X i) ^ d i) =
          if ∀ i ∈ d.support, m i ≠ 0 then monomial d (1 : R) else 0 := by
      split_ifs with h
      · have h1 : (∏ i ∈ d.support, (if m i = 0 then (0 : MvPolynomial σ R) else X i) ^ d i) =
            ∏ i ∈ d.support, (X i : MvPolynomial σ R) ^ d i := by
          apply Finset.prod_congr rfl
          intro i hi
          simp [h i hi]
        rw [h1]
        rw [monomial_eq, map_one, one_mul, Finsupp.prod]
      · push Not at h
        obtain ⟨i, hi, hmi⟩ := h
        have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
        refine Finset.prod_eq_zero hi ?_
        simp [hmi, zero_pow hdi]
    rw [hprod]
    split_ifs with h
    · rw [C_mul_monomial, mul_one]
    · rw [mul_zero, coeff_zero']
      by_cases hdm : d = m
      · subst hdm
        exfalso
        exact h (fun i hi => Finsupp.mem_support_iff.mp hi)
      · rw [coeff_monomial]
        simp [hdm]
  | add p q hp hq =>
    rw [map_add, coeff_add', coeff_add', hp, hq]

/-- If `P` does not depend on variable `v` and `m v ≠ 0`, then `P.coeff m = 0`. -/
private theorem coeff_eq_zero_of_indep (P : Poly) (m : Fin 6 →₀ ℕ) (v : Fin 6)
    (hmv : m v ≠ 0)
    (hind : MvPolynomial.eval₂Hom C (fun i => if i = v then 0 else X i) P = P) :
    P.coeff m = 0 := by
  rw [← hind]
  have hzero : ∀ d : Fin 6 →₀ ℕ,
      (MvPolynomial.eval₂Hom C (fun i => if i = v then (0 : Poly) else X i)
        (monomial d (P.coeff d))).coeff m = 0 := by
    intro d
    simp only [eval₂Hom_monomial, Finsupp.prod]
    by_cases hv : v ∈ d.support
    · have hdv : d v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hp0 : (∏ i ∈ d.support, (if i = v then (0 : Poly) else X i) ^ d i) = 0 :=
        Finset.prod_eq_zero hv (by simp [zero_pow hdv])
      rw [hp0, mul_zero, coeff_zero']
    · have hdv : d v = 0 := Finsupp.notMem_support_iff.mp hv
      have hdm : d ≠ m := fun h => hmv (h ▸ hdv)
      have h1 : (∏ i ∈ d.support, (if i = v then (0 : Poly) else X i) ^ d i) =
          ∏ i ∈ d.support, (X i : Poly) ^ d i := by
        apply Finset.prod_congr rfl
        intro i hi
        have hiv : i ≠ v := fun h => hv (h ▸ hi)
        simp [hiv]
      rw [h1]
      have hm_eq : C (P.coeff d) * ∏ i ∈ d.support, (X i : Poly) ^ d i = monomial d (P.coeff d) := by
        rw [monomial_eq, Finsupp.prod]
      rw [hm_eq, coeff_monomial]
      simp [hdm]
  rw [P.as_sum, map_sum, coeff_sum]
  exact Finset.sum_eq_zero (fun d _ => hzero d)

/-- Degree in variable `k` of a quadric `X a ^ 2 + C r * (X b * X c + X d * X e)` with
`a ≠ k`, `b ≠ c`, `d ≠ e` is at most `1`. -/
private theorem degreeOf_quadric_off_le_one (k a b c d e : Fin 6) (r : ℂ)
    (ha : a ≠ k) (hbc : b ≠ c) (hde : d ≠ e) :
    (X a ^ 2 + C r * (X b * X c + X d * X e) : Poly).degreeOf k ≤ 1 := by
  have hX : ∀ i : Fin 6, (X i : Poly).degreeOf k = if i = k then 1 else 0 := fun i => by
    rw [degreeOf_X]
    by_cases h : i = k
    · subst h; simp
    · simp [h, Ne.symm h]
  have h1 : (X a ^ 2 : Poly).degreeOf k ≤ 1 := by
    have hp := MvPolynomial.degreeOf_mul_le k (X a : Poly) (X a : Poly)
    rw [pow_two]
    rw [hX a] at hp
    simp only [ha, ↓reduceIte] at hp
    omega
  have hmul : ∀ u v : Fin 6, u ≠ v → (X u * X v : Poly).degreeOf k ≤ 1 := by
    intro u v huv
    have hp := MvPolynomial.degreeOf_mul_le k (X u : Poly) (X v : Poly)
    rw [hX u, hX v] at hp
    by_cases hu : u = k
    · subst hu
      simp only [↓reduceIte, Ne.symm huv] at hp
      omega
    · by_cases hv : v = k
      · subst hv; simp only [hu, ↓reduceIte] at hp; omega
      · simp only [hu, hv, ↓reduceIte] at hp; omega
  have hsum : (X b * X c + X d * X e : Poly).degreeOf k ≤ 1 :=
    (MvPolynomial.degreeOf_add_le k _ _).trans (max_le (hmul b c hbc) (hmul d e hde))
  have h2 : (C r * (X b * X c + X d * X e) : Poly).degreeOf k ≤ 1 := by
    have hp := MvPolynomial.degreeOf_mul_le k (C r : Poly) (X b * X c + X d * X e)
    rw [degreeOf_C, zero_add] at hp
    exact hp.trans hsum
  exact (MvPolynomial.degreeOf_add_le k _ _).trans (max_le h1 h2)

private theorem degreeOf_Q_off_le_one (k i : Fin 6) (hik : i ≠ k) :
    (Q i).degreeOf k ≤ 1 := by
  fin_cases i
  · exact degreeOf_quadric_off_le_one k 0 1 2 3 4 (5 / 7) hik (by decide) (by decide)
  · exact degreeOf_quadric_off_le_one k 1 0 2 4 5 (5 / 11) hik (by decide) (by decide)
  · exact degreeOf_quadric_off_le_one k 2 0 1 3 5 (5 / 13) hik (by decide) (by decide)
  · exact degreeOf_quadric_off_le_one k 3 0 1 4 5 (5 / 17) hik (by decide) (by decide)
  · exact degreeOf_quadric_off_le_one k 4 1 2 3 5 (5 / 19) hik (by decide) (by decide)
  · exact degreeOf_quadric_off_le_one k 5 0 2 3 4 (5 / 23) hik (by decide) (by decide)

/-- If `m k = 4`, then only the `k`-th cube `(Q k)^3` can contribute to `F.coeff m`! -/
private theorem coeff_F_of_exp_four (k : Fin 6) (m : Fin 6 →₀ ℕ) (hmk : m k = 4) :
    HodgeSubmission.F.coeff m = (Q k ^ 3).coeff m := by
  rw [← F_eq_sum_Q_cube, coeff_sum]
  rw [Finset.sum_eq_single k]
  · intro i _ hik
    by_contra hne
    have hle : m k ≤ (Q i ^ 3).degreeOf k := MvPolynomial.le_degreeOf_of_mem_support k (mem_support_iff.mpr hne)
    have h3 : (Q i ^ 3).degreeOf k ≤ 3 * (Q i).degreeOf k := by
      rw [pow_succ, pow_succ, pow_one]
      have ha := MvPolynomial.degreeOf_mul_le k (Q i * Q i) (Q i)
      have hb := MvPolynomial.degreeOf_mul_le k (Q i) (Q i)
      omega
    have h1 := degreeOf_Q_off_le_one k i hik
    omega
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Coefficient of `X_k^4 * q` inside `(X_k^2 + C r * (X_b X_c + X_d X_e))^3` when `k ∉ {b,c,d,e}`. -/
private theorem coeff_quadric_cube_exp4 (k b c d e : Fin 6) (r : ℂ) (m : Fin 6 →₀ ℕ)
    (hb : b ≠ k) (hc : c ≠ k) (hd : d ≠ k) (he : e ≠ k)
    (hmk : m k = 4) (hdeg : (Finsupp.weight 1) m = 6) :
    ((X k ^ 2 + C r * (X b * X c + X d * X e) : Poly) ^ 3).coeff m =
      (if m = Finsupp.single k 4 + Finsupp.single b 1 + Finsupp.single c 1 then 3 * r else 0) +
      (if m = Finsupp.single k 4 + Finsupp.single d 1 + Finsupp.single e 1 then 3 * r else 0) := by
  let R : Poly := C r * (X b * X c + X d * X e)
  have hRdeg0 : R.degreeOf k = 0 := by
    have hX0 : ∀ i : Fin 6, i ≠ k → (X i : Poly).degreeOf k = 0 := fun i hi => by
      rw [degreeOf_X]
      simp [Ne.symm hi]
    have hmul0 : ∀ u v : Fin 6, u ≠ k → v ≠ k → (X u * X v : Poly).degreeOf k = 0 := by
      intro u v hu hv
      have h := MvPolynomial.degreeOf_mul_le k (X u : Poly) (X v : Poly)
      rw [hX0 u hu, hX0 v hv] at h
      omega
    have hadd0 : (X b * X c + X d * X e : Poly).degreeOf k = 0 := by
      have h := MvPolynomial.degreeOf_add_le k (X b * X c : Poly) (X d * X e : Poly)
      rw [hmul0 b c hb hc, hmul0 d e hd he] at h
      omega
    have h := MvPolynomial.degreeOf_mul_le k (C r : Poly) (X b * X c + X d * X e)
    rw [degreeOf_C, hadd0] at h
    exact Nat.eq_zero_of_le_zero h
  have hexp : (X k ^ 2 + R) ^ 3 =
      X k ^ 6 + 3 * X k ^ 4 * R + (3 * X k ^ 2 * R ^ 2 + R ^ 3) := by ring
  rw [hexp, coeff_add', coeff_add']
  have h6 : (X k ^ 6 : Poly).coeff m = 0 := by
    rw [X_pow_eq_monomial, coeff_monomial]
    have hne : Finsupp.single k 6 ≠ m := by
      intro heq
      have := congrArg (fun f => f k) heq
      simp [hmk] at this
    simp [hne]
  have hlow : (3 * X k ^ 2 * R ^ 2 + R ^ 3 : Poly).coeff m = 0 := by
    by_contra hne
    have hle : m k ≤ (3 * X k ^ 2 * R ^ 2 + R ^ 3 : Poly).degreeOf k :=
      MvPolynomial.le_degreeOf_of_mem_support k (mem_support_iff.mpr hne)
    have hR2 : (R ^ 2).degreeOf k = 0 := by
      rw [pow_two]; have := MvPolynomial.degreeOf_mul_le k R R; omega
    have hR3 : (R ^ 3).degreeOf k = 0 := by
      rw [pow_succ]; have := MvPolynomial.degreeOf_mul_le k (R ^ 2) R; omega
    have hX2 : (3 * X k ^ 2 : Poly).degreeOf k ≤ 2 := by
      rw [pow_two]
      have h1 := MvPolynomial.degreeOf_mul_le k (3 : Poly) (X k * X k)
      have h3 : (3 : Poly).degreeOf k = 0 := by
        rw [show (3 : Poly) = C (3 : ℂ) from rfl, degreeOf_C]
      have h2 := MvPolynomial.degreeOf_mul_le k (X k : Poly) (X k : Poly)
      rw [degreeOf_X] at h2
      simp only [↓reduceIte] at h2
      omega
    have ht1 : (3 * X k ^ 2 * R ^ 2 : Poly).degreeOf k ≤ 2 := by
      have := MvPolynomial.degreeOf_mul_le k (3 * X k ^ 2 : Poly) (R ^ 2)
      omega
    have htot := MvPolynomial.degreeOf_add_le k (3 * X k ^ 2 * R ^ 2 : Poly) (R ^ 3)
    omega
  rw [h6, hlow, zero_add, add_zero]
  have hmid : (3 * X k ^ 4 * R : Poly) =
      monomial (Finsupp.single k 4 + Finsupp.single b 1 + Finsupp.single c 1) (3 * r) +
      monomial (Finsupp.single k 4 + Finsupp.single d 1 + Finsupp.single e 1) (3 * r) := by
    apply MvPolynomial.funext
    intro x
    simp only [R, map_add, map_mul, map_pow, eval_X, eval_C, map_ofNat, eval_monomial,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index, pow_zero, pow_one]
    ring
  rw [hmid, coeff_add', coeff_monomial, coeff_monomial]
  have _ := hdeg
  simp only [eq_comm]

private theorem coeff_cube_bin_222 (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (r : ℂ) :
    ((X a ^ 2 + C r * (X b * X c) : Poly) ^ 3).coeff
        (Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2) = 3 * r ^ 2 := by
  have hexp : (X a ^ 2 + C r * (X b * X c) : Poly) ^ 3 =
      monomial (Finsupp.single a 6) 1 +
      monomial (Finsupp.single a 4 + Finsupp.single b 1 + Finsupp.single c 1) (3 * r) +
      monomial (Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2) (3 * r ^ 2) +
      monomial (Finsupp.single b 3 + Finsupp.single c 3) (r ^ 3) := by
    apply MvPolynomial.funext
    intro x
    simp only [map_add, map_mul, map_pow, eval_X, eval_C, eval_monomial,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index, pow_zero, pow_one, one_mul]
    ring
  rw [hexp]
  simp only [coeff_add', coeff_monomial]
  have h1 : Finsupp.single a 6 ≠ Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2 := by
    intro h
    have := congrArg (fun f => f b) h
    simp [hab.symm, hbc] at this
  have h2 : Finsupp.single a 4 + Finsupp.single b 1 + Finsupp.single c 1 ≠
      Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2 := by
    intro h
    have := congrArg (fun f => f a) h
    simp [hab, hac] at this
  have h3 : Finsupp.single b 3 + Finsupp.single c 3 ≠
      Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2 := by
    intro h
    have := congrArg (fun f => f a) h
    simp [hab.symm, hac.symm] at this
  simp [h1, h2, h3]

private theorem coeff_F_222_diag (m : Fin 6 →₀ ℕ) (k0 a b c : Fin 6) (r : ℂ)
    (hm : m = Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk0 : MvPolynomial.eval₂Hom C (fun i => if m i = 0 then 0 else X i) (Q k0) =
      X a ^ 2 + C r * (X b * X c))
    (hother : ∀ k : Fin 6, k ≠ k0 →
      ((MvPolynomial.eval₂Hom C (fun i => if m i = 0 then 0 else X i) (Q k)) ^ 3).coeff m = 0) :
    HodgeSubmission.F.coeff m = 3 * r ^ 2 := by
  rw [← F_eq_sum_Q_cube, ← coeff_killZero m, map_sum, coeff_sum]
  rw [Finset.sum_eq_single k0]
  · rw [map_pow, hk0, hm]
    exact coeff_cube_bin_222 a b c hab hac hbc r
  · intro k _ hk
    rw [map_pow]
    exact hother k hk
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem coeff_F_zero_via_killZero (m : Fin 6 →₀ ℕ) (v : Fin 6) (hmv : m v ≠ 0)
    (h : ∀ k : Fin 6,
      MvPolynomial.eval₂Hom C (fun i => if i = v then 0 else X i)
        (MvPolynomial.eval₂Hom C (fun i => if m i = 0 then 0 else X i) (Q k)) =
      MvPolynomial.eval₂Hom C (fun i => if m i = 0 then 0 else X i) (Q k) ∨
      MvPolynomial.eval₂Hom C (fun i => if m i = 0 then 0 else X i) (Q k) = X v ^ 2) :
    m ≠ Finsupp.single v 6 → HodgeSubmission.F.coeff m = 0 := by
  intro hne
  rw [← F_eq_sum_Q_cube, ← coeff_killZero m, map_sum, coeff_sum]
  refine Finset.sum_eq_zero ?_
  intro k _
  rw [map_pow]
  rcases h k with hind | hsq
  · apply coeff_eq_zero_of_indep _ m v hmv
    rw [map_pow, hind]
  · rw [hsq]
    have hmon : ((X v : Poly) ^ 2) ^ 3 = monomial (Finsupp.single v 6) 1 := by
      rw [← pow_mul, X_pow_eq_monomial]
    rw [hmon, coeff_monomial]
    simp [Ne.symm hne]

private def x4Monoms : Fin 6 → (Fin 6 →₀ ℕ) :=
  ![monom6 4 0 0 0 0 0, monom6 0 4 0 0 0 0, monom6 0 0 4 0 0 0,
    monom6 2 2 0 0 0 0, monom6 0 2 2 0 0 0, monom6 2 0 2 0 0 0]

private def y2Monoms : Fin 6 → (Fin 6 →₀ ℕ) :=
  ![monom6 0 0 0 1 1 0, monom6 0 0 0 0 1 1, monom6 0 0 0 1 0 1,
    monom6 0 0 0 2 0 0, monom6 0 0 0 0 2 0, monom6 0 0 0 0 0 2]

private def x2Monoms : Fin 6 → (Fin 6 →₀ ℕ) :=
  ![monom6 1 1 0 0 0 0, monom6 0 1 1 0 0 0, monom6 1 0 1 0 0 0,
    monom6 2 0 0 0 0 0, monom6 0 2 0 0 0 0, monom6 0 0 2 0 0 0]

private def y4Monoms : Fin 6 → (Fin 6 →₀ ℕ) :=
  ![monom6 0 0 0 4 0 0, monom6 0 0 0 0 4 0, monom6 0 0 0 0 0 4,
    monom6 0 0 0 2 2 0, monom6 0 0 0 0 2 2, monom6 0 0 0 2 0 2]

/-- The `6 × 6` submatrix of the mixed bidegree `(4, 2)` contraction of `HodgeSubmission.F`. -/
def contractionSubmatrix42 : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of (fun i j => HodgeSubmission.F.coeff (x4Monoms i + y2Monoms j))

/-- The `6 × 6` submatrix of the mixed bidegree `(2, 4)` contraction of `HodgeSubmission.F`. -/
def contractionSubmatrix24 : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of (fun i j => HodgeSubmission.F.coeff (x2Monoms i + y4Monoms j))

private theorem weight_add_monom6 (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ) :
    (Finsupp.weight 1) (monom6 a0 a1 a2 a3 a4 a5 + monom6 b0 b1 b2 b3 b4 b5) =
      (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [Fin.sum_univ_six, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.add_apply, monom6_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]

/-- Fast lower-triangularity of `contractionSubmatrix42`: rows `0,1,2` use `coeff_F_of_exp_four`,
and the remaining 3 entries `(3,4), (3,5), (4,5)` use `coeff_F_zero_via_killZero`. -/
theorem contractionSubmatrix42_isLowerTriangular :
    contractionSubmatrix42.BlockTriangular OrderDual.toDual := by
  intro i j hij
  have hlt : i < j := hij
  change HodgeSubmission.F.coeff (x4Monoms i + y2Monoms j) = 0
  fin_cases i
  · rw [coeff_F_of_exp_four 0 _ (by fin_cases j <;> simp [x4Monoms, y2Monoms])]
    rw [show Q 0 = X 0 ^ 2 + C (5 / 7 : ℂ) * (X 1 * X 2 + X 3 * X 4) from rfl]
    rw [coeff_quadric_cube_exp4 0 1 2 3 4 (5 / 7) _ (by decide) (by decide) (by decide) (by decide)
      (by fin_cases j <;> simp [x4Monoms, y2Monoms])
      (by fin_cases j <;> simp [x4Monoms, y2Monoms, weight_add_monom6])]
    fin_cases j
    · exfalso; exact absurd hlt (by decide)
    all_goals
      split_ifs with h1 h2 h2
      · exfalso; have := congrArg (fun f => f 1) h1; simp [x4Monoms, y2Monoms] at this
      · exfalso; have := congrArg (fun f => f 1) h1; simp [x4Monoms, y2Monoms] at this
      · exfalso
        solve
          | (have := congrArg (fun f => f 5) h2; simp [x4Monoms, y2Monoms] at this)
          | (have := congrArg (fun f => f 3) h2; simp [x4Monoms, y2Monoms] at this)
      · norm_num
  · rw [coeff_F_of_exp_four 1 _ (by fin_cases j <;> simp [x4Monoms, y2Monoms])]
    rw [show Q 1 = X 1 ^ 2 + C (5 / 11 : ℂ) * (X 0 * X 2 + X 4 * X 5) from rfl]
    rw [coeff_quadric_cube_exp4 1 0 2 4 5 (5 / 11) _ (by decide) (by decide) (by decide) (by decide)
      (by fin_cases j <;> simp [x4Monoms, y2Monoms])
      (by fin_cases j <;> simp [x4Monoms, y2Monoms, weight_add_monom6])]
    fin_cases j
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    all_goals
      split_ifs with h1 h2 h2
      · exfalso; have := congrArg (fun f => f 0) h1; simp [x4Monoms, y2Monoms] at this
      · exfalso; have := congrArg (fun f => f 0) h1; simp [x4Monoms, y2Monoms] at this
      · exfalso
        solve
          | (have := congrArg (fun f => f 3) h2; simp [x4Monoms, y2Monoms] at this)
          | (have := congrArg (fun f => f 4) h2; simp [x4Monoms, y2Monoms] at this)
      · norm_num
  · rw [coeff_F_of_exp_four 2 _ (by fin_cases j <;> simp [x4Monoms, y2Monoms])]
    rw [show Q 2 = X 2 ^ 2 + C (5 / 13 : ℂ) * (X 0 * X 1 + X 3 * X 5) from rfl]
    rw [coeff_quadric_cube_exp4 2 0 1 3 5 (5 / 13) _ (by decide) (by decide) (by decide) (by decide)
      (by fin_cases j <;> simp [x4Monoms, y2Monoms])
      (by fin_cases j <;> simp [x4Monoms, y2Monoms, weight_add_monom6])]
    fin_cases j
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    all_goals
      split_ifs with h1 h2 h2
      · exfalso; have := congrArg (fun f => f 0) h1; simp [x4Monoms, y2Monoms] at this
      · exfalso; have := congrArg (fun f => f 0) h1; simp [x4Monoms, y2Monoms] at this
      · exfalso
        solve
          | (have := congrArg (fun f => f 4) h2; simp [x4Monoms, y2Monoms] at this)
          | (have := congrArg (fun f => f 3) h2; simp [x4Monoms, y2Monoms] at this)
      · norm_num
  · fin_cases j
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exact coeff_F_zero_via_killZero _ 4 (by simp [x4Monoms, y2Monoms])
        (fun k => by fin_cases k <;> simp [Q, x4Monoms, y2Monoms])
        (by intro h; have := congrArg (fun f => f 0) h; simp [x4Monoms, y2Monoms] at this)
    · exact coeff_F_zero_via_killZero _ 5 (by simp [x4Monoms, y2Monoms])
        (fun k => by fin_cases k <;> simp [Q, x4Monoms, y2Monoms])
        (by intro h; have := congrArg (fun f => f 0) h; simp [x4Monoms, y2Monoms] at this)
  · fin_cases j
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exact coeff_F_zero_via_killZero _ 5 (by simp [x4Monoms, y2Monoms])
        (fun k => by fin_cases k <;> simp [Q, x4Monoms, y2Monoms])
        (by intro h; have := congrArg (fun f => f 1) h; simp [x4Monoms, y2Monoms] at this)
  · exfalso
    fin_cases j <;> exact absurd hlt (by decide)

theorem contractionSubmatrix42_diag (i : Fin 6) :
    contractionSubmatrix42 i i =
      (![15 / 7, 15 / 11, 15 / 13, 75 / 289, 75 / 361, 75 / 529] : Fin 6 → ℂ) i := by
  change HodgeSubmission.F.coeff (x4Monoms i + y2Monoms i) = _
  fin_cases i
  · rw [coeff_F_of_exp_four 0 _ (by simp [x4Monoms, y2Monoms])]
    rw [show Q 0 = X 0 ^ 2 + C (5 / 7 : ℂ) * (X 1 * X 2 + X 3 * X 4) from rfl]
    rw [coeff_quadric_cube_exp4 0 1 2 3 4 (5 / 7) _ (by decide) (by decide) (by decide) (by decide)
      (by simp [x4Monoms, y2Monoms])
      (by simp [x4Monoms, y2Monoms, weight_add_monom6])]
    split_ifs with h1 h2 h2
    · exfalso; have := congrArg (fun f => f 1) h1; simp [x4Monoms, y2Monoms] at this
    · exfalso; have := congrArg (fun f => f 1) h1; simp [x4Monoms, y2Monoms] at this
    · norm_num
    · exfalso; apply h2; ext v; fin_cases v <;> simp [x4Monoms, y2Monoms]
  · rw [coeff_F_of_exp_four 1 _ (by simp [x4Monoms, y2Monoms])]
    rw [show Q 1 = X 1 ^ 2 + C (5 / 11 : ℂ) * (X 0 * X 2 + X 4 * X 5) from rfl]
    rw [coeff_quadric_cube_exp4 1 0 2 4 5 (5 / 11) _ (by decide) (by decide) (by decide) (by decide)
      (by simp [x4Monoms, y2Monoms])
      (by simp [x4Monoms, y2Monoms, weight_add_monom6])]
    split_ifs with h1 h2 h2
    · exfalso; have := congrArg (fun f => f 0) h1; simp [x4Monoms, y2Monoms] at this
    · exfalso; have := congrArg (fun f => f 0) h1; simp [x4Monoms, y2Monoms] at this
    · norm_num
    · exfalso; apply h2; ext v; fin_cases v <;> simp [x4Monoms, y2Monoms]
  · rw [coeff_F_of_exp_four 2 _ (by simp [x4Monoms, y2Monoms])]
    rw [show Q 2 = X 2 ^ 2 + C (5 / 13 : ℂ) * (X 0 * X 1 + X 3 * X 5) from rfl]
    rw [coeff_quadric_cube_exp4 2 0 1 3 5 (5 / 13) _ (by decide) (by decide) (by decide) (by decide)
      (by simp [x4Monoms, y2Monoms])
      (by simp [x4Monoms, y2Monoms, weight_add_monom6])]
    split_ifs with h1 h2 h2
    · exfalso; have := congrArg (fun f => f 0) h1; simp [x4Monoms, y2Monoms] at this
    · exfalso; have := congrArg (fun f => f 0) h1; simp [x4Monoms, y2Monoms] at this
    · norm_num
    · exfalso; apply h2; ext v; fin_cases v <;> simp [x4Monoms, y2Monoms]
  · rw [coeff_F_222_diag _ 3 3 0 1 (5 / 17)
      (by ext v; fin_cases v <;> simp [x4Monoms, y2Monoms])
      (by decide) (by decide) (by decide)
      (by simp [Q, x4Monoms, y2Monoms])
      (fun k hk => by
        fin_cases k
        all_goals first
          | exact absurd rfl hk
          | (apply coeff_eq_zero_of_indep _ _ 3 (by simp [x4Monoms, y2Monoms])
             simp [Q, x4Monoms, y2Monoms]))]
    norm_num
  · rw [coeff_F_222_diag _ 4 4 1 2 (5 / 19)
      (by ext v; fin_cases v <;> simp [x4Monoms, y2Monoms])
      (by decide) (by decide) (by decide)
      (by simp [Q, x4Monoms, y2Monoms])
      (fun k hk => by
        fin_cases k
        all_goals first
          | exact absurd rfl hk
          | (apply coeff_eq_zero_of_indep _ _ 4 (by simp [x4Monoms, y2Monoms])
             simp [Q, x4Monoms, y2Monoms]))]
    norm_num
  · rw [coeff_F_222_diag _ 5 5 0 2 (5 / 23)
      (by ext v; fin_cases v <;> simp [x4Monoms, y2Monoms])
      (by decide) (by decide) (by decide)
      (by simp [Q, x4Monoms, y2Monoms])
      (fun k hk => by
        fin_cases k
        all_goals first
          | exact absurd rfl hk
          | (apply coeff_eq_zero_of_indep _ _ 5 (by simp [x4Monoms, y2Monoms])
             simp [Q, x4Monoms, y2Monoms]))]
    norm_num

/-- Full rank `6` of the mixed bidegree `(4, 2)` contraction (rules out `Y`-block ternary nets). -/
theorem contractionSubmatrix42_det_ne_zero : contractionSubmatrix42.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular _ contractionSubmatrix42_isLowerTriangular]
  simp_rw [contractionSubmatrix42_diag]
  rw [Fin.prod_univ_six]
  norm_num

/-- Fast upper-triangularity of `contractionSubmatrix24`: cols `0,1,2` use `coeff_F_of_exp_four`,
and the remaining 3 entries `(4,3), (5,3), (5,4)` use `coeff_F_zero_via_killZero`. -/
theorem contractionSubmatrix24_isUpperTriangular :
    contractionSubmatrix24.BlockTriangular id := by
  intro i j hij
  have hlt : j < i := hij
  change HodgeSubmission.F.coeff (x2Monoms i + y4Monoms j) = 0
  fin_cases j
  · rw [coeff_F_of_exp_four 3 _ (by fin_cases i <;> simp [x2Monoms, y4Monoms])]
    rw [show Q 3 = X 3 ^ 2 + C (5 / 17 : ℂ) * (X 0 * X 1 + X 4 * X 5) from rfl]
    rw [coeff_quadric_cube_exp4 3 0 1 4 5 (5 / 17) _ (by decide) (by decide) (by decide) (by decide)
      (by fin_cases i <;> simp [x2Monoms, y4Monoms])
      (by fin_cases i <;> simp [x2Monoms, y4Monoms, weight_add_monom6])]
    fin_cases i
    · exfalso; exact absurd hlt (by decide)
    all_goals
      split_ifs with h1 h2 h2
      · exfalso
        solve
          | (have := congrArg (fun f => f 2) h1; simp [x2Monoms, y4Monoms] at this)
          | (have := congrArg (fun f => f 0) h1; simp [x2Monoms, y4Monoms] at this)
      · exfalso
        solve
          | (have := congrArg (fun f => f 2) h1; simp [x2Monoms, y4Monoms] at this)
          | (have := congrArg (fun f => f 0) h1; simp [x2Monoms, y4Monoms] at this)
      · exfalso; have := congrArg (fun f => f 4) h2; simp [x2Monoms, y4Monoms] at this
      · norm_num
  · rw [coeff_F_of_exp_four 4 _ (by fin_cases i <;> simp [x2Monoms, y4Monoms])]
    rw [show Q 4 = X 4 ^ 2 + C (5 / 19 : ℂ) * (X 1 * X 2 + X 3 * X 5) from rfl]
    rw [coeff_quadric_cube_exp4 4 1 2 3 5 (5 / 19) _ (by decide) (by decide) (by decide) (by decide)
      (by fin_cases i <;> simp [x2Monoms, y4Monoms])
      (by fin_cases i <;> simp [x2Monoms, y4Monoms, weight_add_monom6])]
    fin_cases i
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    all_goals
      split_ifs with h1 h2 h2
      · exfalso
        solve
          | (have := congrArg (fun f => f 0) h1; simp [x2Monoms, y4Monoms] at this)
          | (have := congrArg (fun f => f 1) h1; simp [x2Monoms, y4Monoms] at this)
      · exfalso
        solve
          | (have := congrArg (fun f => f 0) h1; simp [x2Monoms, y4Monoms] at this)
          | (have := congrArg (fun f => f 1) h1; simp [x2Monoms, y4Monoms] at this)
      · exfalso; have := congrArg (fun f => f 3) h2; simp [x2Monoms, y4Monoms] at this
      · norm_num
  · rw [coeff_F_of_exp_four 5 _ (by fin_cases i <;> simp [x2Monoms, y4Monoms])]
    rw [show Q 5 = X 5 ^ 2 + C (5 / 23 : ℂ) * (X 0 * X 2 + X 3 * X 4) from rfl]
    rw [coeff_quadric_cube_exp4 5 0 2 3 4 (5 / 23) _ (by decide) (by decide) (by decide) (by decide)
      (by fin_cases i <;> simp [x2Monoms, y4Monoms])
      (by fin_cases i <;> simp [x2Monoms, y4Monoms, weight_add_monom6])]
    fin_cases i
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    all_goals
      split_ifs with h1 h2 h2
      · exfalso
        solve
          | (have := congrArg (fun f => f 1) h1; simp [x2Monoms, y4Monoms] at this)
          | (have := congrArg (fun f => f 0) h1; simp [x2Monoms, y4Monoms] at this)
      · exfalso
        solve
          | (have := congrArg (fun f => f 1) h1; simp [x2Monoms, y4Monoms] at this)
          | (have := congrArg (fun f => f 0) h1; simp [x2Monoms, y4Monoms] at this)
      · exfalso; have := congrArg (fun f => f 3) h2; simp [x2Monoms, y4Monoms] at this
      · norm_num
  · fin_cases i
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exact coeff_F_zero_via_killZero _ 1 (by simp [x2Monoms, y4Monoms])
        (fun k => by fin_cases k <;> simp [Q, x2Monoms, y4Monoms])
        (by intro h; have := congrArg (fun f => f 3) h; simp [x2Monoms, y4Monoms] at this)
    · exact coeff_F_zero_via_killZero _ 2 (by simp [x2Monoms, y4Monoms])
        (fun k => by fin_cases k <;> simp [Q, x2Monoms, y4Monoms])
        (by intro h; have := congrArg (fun f => f 3) h; simp [x2Monoms, y4Monoms] at this)
  · fin_cases i
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exfalso; exact absurd hlt (by decide)
    · exact coeff_F_zero_via_killZero _ 2 (by simp [x2Monoms, y4Monoms])
        (fun k => by fin_cases k <;> simp [Q, x2Monoms, y4Monoms])
        (by intro h; have := congrArg (fun f => f 4) h; simp [x2Monoms, y4Monoms] at this)
  · exfalso
    fin_cases i <;> exact absurd hlt (by decide)

theorem contractionSubmatrix24_diag (i : Fin 6) :
    contractionSubmatrix24 i i =
      (![15 / 17, 15 / 19, 15 / 23, 75 / 49, 75 / 121, 75 / 169] : Fin 6 → ℂ) i := by
  change HodgeSubmission.F.coeff (x2Monoms i + y4Monoms i) = _
  fin_cases i
  · rw [coeff_F_of_exp_four 3 _ (by simp [x2Monoms, y4Monoms])]
    rw [show Q 3 = X 3 ^ 2 + C (5 / 17 : ℂ) * (X 0 * X 1 + X 4 * X 5) from rfl]
    rw [coeff_quadric_cube_exp4 3 0 1 4 5 (5 / 17) _ (by decide) (by decide) (by decide) (by decide)
      (by simp [x2Monoms, y4Monoms])
      (by simp [x2Monoms, y4Monoms, weight_add_monom6])]
    split_ifs with h1 h2 h2
    · exfalso; have := congrArg (fun f => f 4) h2; simp [x2Monoms, y4Monoms] at this
    · norm_num
    · exfalso; have := congrArg (fun f => f 4) h2; simp [x2Monoms, y4Monoms] at this
    · exfalso; apply h1; ext v; fin_cases v <;> simp [x2Monoms, y4Monoms]
  · rw [coeff_F_of_exp_four 4 _ (by simp [x2Monoms, y4Monoms])]
    rw [show Q 4 = X 4 ^ 2 + C (5 / 19 : ℂ) * (X 1 * X 2 + X 3 * X 5) from rfl]
    rw [coeff_quadric_cube_exp4 4 1 2 3 5 (5 / 19) _ (by decide) (by decide) (by decide) (by decide)
      (by simp [x2Monoms, y4Monoms])
      (by simp [x2Monoms, y4Monoms, weight_add_monom6])]
    split_ifs with h1 h2 h2
    · exfalso; have := congrArg (fun f => f 3) h2; simp [x2Monoms, y4Monoms] at this
    · norm_num
    · exfalso; have := congrArg (fun f => f 3) h2; simp [x2Monoms, y4Monoms] at this
    · exfalso; apply h1; ext v; fin_cases v <;> simp [x2Monoms, y4Monoms]
  · rw [coeff_F_of_exp_four 5 _ (by simp [x2Monoms, y4Monoms])]
    rw [show Q 5 = X 5 ^ 2 + C (5 / 23 : ℂ) * (X 0 * X 2 + X 3 * X 4) from rfl]
    rw [coeff_quadric_cube_exp4 5 0 2 3 4 (5 / 23) _ (by decide) (by decide) (by decide) (by decide)
      (by simp [x2Monoms, y4Monoms])
      (by simp [x2Monoms, y4Monoms, weight_add_monom6])]
    split_ifs with h1 h2 h2
    · exfalso; have := congrArg (fun f => f 3) h2; simp [x2Monoms, y4Monoms] at this
    · norm_num
    · exfalso; have := congrArg (fun f => f 3) h2; simp [x2Monoms, y4Monoms] at this
    · exfalso; apply h1; ext v; fin_cases v <;> simp [x2Monoms, y4Monoms]
  · rw [coeff_F_222_diag _ 0 0 3 4 (5 / 7)
      (by ext v; fin_cases v <;> simp [x2Monoms, y4Monoms])
      (by decide) (by decide) (by decide)
      (by simp [Q, x2Monoms, y4Monoms])
      (fun k hk => by
        fin_cases k
        all_goals first
          | exact absurd rfl hk
          | (apply coeff_eq_zero_of_indep _ _ 0 (by simp [x2Monoms, y4Monoms])
             simp [Q, x2Monoms, y4Monoms]))]
    norm_num
  · rw [coeff_F_222_diag _ 1 1 4 5 (5 / 11)
      (by ext v; fin_cases v <;> simp [x2Monoms, y4Monoms])
      (by decide) (by decide) (by decide)
      (by simp [Q, x2Monoms, y4Monoms])
      (fun k hk => by
        fin_cases k
        all_goals first
          | exact absurd rfl hk
          | (apply coeff_eq_zero_of_indep _ _ 1 (by simp [x2Monoms, y4Monoms])
             simp [Q, x2Monoms, y4Monoms]))]
    norm_num
  · rw [coeff_F_222_diag _ 2 2 3 5 (5 / 13)
      (by ext v; fin_cases v <;> simp [x2Monoms, y4Monoms])
      (by decide) (by decide) (by decide)
      (by simp [Q, x2Monoms, y4Monoms])
      (fun k hk => by
        fin_cases k
        all_goals first
          | exact absurd rfl hk
          | (apply coeff_eq_zero_of_indep _ _ 2 (by simp [x2Monoms, y4Monoms])
             simp [Q, x2Monoms, y4Monoms]))]
    norm_num

/-- Full rank `6` of the mixed bidegree `(2, 4)` contraction (rules out `X`-block ternary nets). -/
theorem contractionSubmatrix24_det_ne_zero : contractionSubmatrix24.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular contractionSubmatrix24_isUpperTriangular]
  simp_rw [contractionSubmatrix24_diag]
  rw [Fin.prod_univ_six]
  norm_num

/-! ### Part 2: Rational & integral models and good reduction modulo `5` -/

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Denominators of the six quadrics `Q₀, ..., Q₅`, all prime to `5`. -/
def qDen : Fin 6 → ℤ := ![7, 11, 13, 17, 19, 23]

/-- Product of all six prime denominators, satisfying `M_prod ≡ 4 (mod 5)`. -/
def M_prod : ℤ := 7 * 11 * 13 * 17 * 19 * 23

theorem M_prod_mod5_ne_zero : (M_prod : ZMod 5) ≠ 0 := by
  decide

/-- Cleared integral quadrics `qDen i * Q_rat i ∈ ℤ[Z]`. -/
def Q_int (i : Fin 6) : MvPolynomial (Fin 6) ℤ :=
  match i with
  | ⟨0, _⟩ => C 7 * X 0 ^ 2 + C 5 * (X 1 * X 2 + X 3 * X 4)
  | ⟨1, _⟩ => C 11 * X 1 ^ 2 + C 5 * (X 0 * X 2 + X 4 * X 5)
  | ⟨2, _⟩ => C 13 * X 2 ^ 2 + C 5 * (X 0 * X 1 + X 3 * X 5)
  | ⟨3, _⟩ => C 17 * X 3 ^ 2 + C 5 * (X 0 * X 1 + X 4 * X 5)
  | ⟨4, _⟩ => C 19 * X 4 ^ 2 + C 5 * (X 1 * X 2 + X 3 * X 5)
  | ⟨5, _⟩ => C 23 * X 5 ^ 2 + C 5 * (X 0 * X 2 + X 3 * X 4)

/-- Rational quadrics `Q_rat i ∈ ℚ[Z]`. -/
def Q_rat (i : Fin 6) : MvPolynomial (Fin 6) ℚ :=
  C ((qDen i : ℚ)⁻¹) * MvPolynomial.map (Int.castRingHom ℚ) (Q_int i)

def F_rat : MvPolynomial (Fin 6) ℚ := ∑ i : Fin 6, Q_rat i ^ 3

def A_rat : MvPolynomial (Fin 6) ℚ := X 0 ^ 3 * X 3 ^ 3

def delta_rat : MvPolynomial (Fin 6) ℚ := (jacMatrix Q_rat).det

/-- Integral models scaled by powers of `M_prod`. -/
def qScale (i : Fin 6) : ℤ := M_prod / qDen i

theorem qScale_mul_qDen (i : Fin 6) : qScale i * qDen i = M_prod := by
  fin_cases i <;> decide

def F_int : MvPolynomial (Fin 6) ℤ := ∑ i : Fin 6, C (qScale i ^ 3) * Q_int i ^ 3

def A_int : MvPolynomial (Fin 6) ℤ := X 0 ^ 3 * X 3 ^ 3

def delta_int : MvPolynomial (Fin 6) ℤ := (jacMatrix Q_int).det

theorem map_Q_rat (i : Fin 6) : MvPolynomial.map (algebraMap ℚ ℂ) (Q_rat i) = Q i := by
  fin_cases i
  all_goals
    simp only [Q_rat, Q_int, Q, qDen, map_mul, map_add, map_pow, map_C, map_X, Int.coe_castRingHom]
    apply MvPolynomial.funext
    intro x
    simp
    ring

theorem map_F_rat : MvPolynomial.map (algebraMap ℚ ℂ) F_rat = HodgeSubmission.F := by
  rw [← F_eq_sum_Q_cube, F_rat, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow, map_Q_rat]

theorem map_A_rat : MvPolynomial.map (algebraMap ℚ ℂ) A_rat = HodgeSubmission.A := by
  simp [A_rat, HodgeSubmission.A]

theorem map_pderiv_rat {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (j : Fin n) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.map f (pderiv j P) = pderiv j (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, map_X, pderiv_mul, pderiv_X, hp, map_add]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Pi.single_eq_of_ne hij]

theorem map_delta_rat : MvPolynomial.map (algebraMap ℚ ℂ) delta_rat = delta := by
  unfold delta_rat delta jacQ
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  have hi : MvPolynomial.map (algebraMap ℚ ℂ) (Q_rat i) = Q i := map_Q_rat i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jacMatrix, Matrix.of_apply,
    map_pderiv_rat, hi]

theorem map_Q_int_rat (i : Fin 6) :
    MvPolynomial.map (Int.castRingHom ℚ) (Q_int i) = C (qDen i : ℚ) * Q_rat i := by
  unfold Q_rat
  have hne : (qDen i : ℚ) ≠ 0 := by
    fin_cases i <;> norm_num [qDen]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]

theorem map_F_int_rat :
    MvPolynomial.map (Int.castRingHom ℚ) F_int = C (M_prod ^ 3 : ℚ) * F_rat := by
  unfold F_int F_rat
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, map_C, map_pow, map_Q_int_rat, Int.coe_castRingHom]
  rw [mul_pow, ← mul_assoc, ← mul_pow, ← map_mul]
  congr 2
  have hq := qScale_mul_qDen i
  have hq' : (qScale i : ℚ) * (qDen i : ℚ) = (M_prod : ℚ) := by exact_mod_cast hq
  rw [hq']

theorem map_delta_int_rat :
    MvPolynomial.map (Int.castRingHom ℚ) delta_int = C (M_prod : ℚ) * delta_rat := by
  unfold delta_int delta_rat
  rw [RingHom.map_det]
  have hmat : (MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix (jacMatrix Q_int) =
      Matrix.diagonal (fun i => C (qDen i : ℚ)) * jacMatrix Q_rat := by
    refine Matrix.ext fun i j => ?_
    have hi : MvPolynomial.map (Int.castRingHom ℚ) (Q_int i) = C (qDen i : ℚ) * Q_rat i :=
      map_Q_int_rat i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_mul, jacMatrix,
      Matrix.of_apply, map_pderiv_rat, hi, pderiv_mul, pderiv_C, zero_mul, zero_add]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ i : Fin 6, C (qDen i : ℚ) : MvPolynomial (Fin 6) ℚ) = C (M_prod : ℚ) := by
    rw [← map_prod]
    congr 1
    simp only [Fin.prod_univ_six, qDen, M_prod]
    norm_num
  rw [hprod]

/-- Reduction of `Q_int i` modulo `5`: `qDen i * X_i^2`. -/
theorem Q_int_mod5 (i : Fin 6) :
    MvPolynomial.map (Int.castRingHom (ZMod 5)) (Q_int i) = C (qDen i : ZMod 5) * X i ^ 2 := by
  fin_cases i
  all_goals
    simp only [Q_int, qDen, map_add, map_mul, map_pow, map_C, map_X, Int.coe_castRingHom]
    have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
    rw [h5, map_zero, zero_mul, add_zero]
    rfl

theorem F_int_mod5 :
    MvPolynomial.map (Int.castRingHom (ZMod 5)) F_int =
      C (M_prod ^ 3 : ZMod 5) * ∑ i : Fin 6, X i ^ 6 := by
  unfold F_int
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, map_C, map_pow, Q_int_mod5, Int.coe_castRingHom]
  rw [mul_pow, ← mul_assoc, ← mul_pow, ← map_mul, ← pow_mul]
  have hq : (qScale i : ZMod 5) * (qDen i : ZMod 5) = (M_prod : ZMod 5) := by
    have h := congrArg (fun x : ℤ => (x : ZMod 5)) (qScale_mul_qDen i)
    simpa using h
  rw [hq]

theorem pderiv_F_int_mod5 (i : Fin 6) :
    MvPolynomial.map (Int.castRingHom (ZMod 5)) (pderiv i F_int) =
      C (M_prod ^ 3 : ZMod 5) * X i ^ 5 := by
  rw [map_pderiv_rat, F_int_mod5, pderiv_mul, pderiv_C, zero_mul, zero_add, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one]
    have h6 : (6 : MvPolynomial (Fin 6) (ZMod 5)) = 1 := by
      rw [show (6 : MvPolynomial (Fin 6) (ZMod 5)) = C (6 : ZMod 5) from rfl,
        show (6 : ZMod 5) = 1 from by decide, map_one]
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    rw [h6, one_mul]
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Reduction of `delta_int` modulo `5`: `64 * M_prod * ∏ X_i`. -/
theorem delta_int_mod5 :
    MvPolynomial.map (Int.castRingHom (ZMod 5)) delta_int =
      C (M_prod * 64 : ZMod 5) * ∏ i : Fin 6, X i := by
  unfold delta_int
  rw [RingHom.map_det]
  have hmat : (MvPolynomial.map (Int.castRingHom (ZMod 5))).mapMatrix (jacMatrix Q_int) =
      Matrix.diagonal (fun i => C (qDen i * 2 : ZMod 5) * X i) := by
    refine Matrix.ext fun i j => ?_
    have hi : MvPolynomial.map (Int.castRingHom (ZMod 5)) (Q_int i) =
        C (qDen i : ZMod 5) * X i ^ 2 := Q_int_mod5 i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply, jacMatrix,
      Matrix.of_apply, map_pderiv_rat, hi, pderiv_mul, pderiv_C, zero_mul, zero_add,
      pderiv_pow, pderiv_X, Pi.single_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_mul, map_ofNat]
      ring
    · simp [h]
  rw [hmat, Matrix.det_diagonal, Finset.prod_mul_distrib, ← map_prod]
  congr 2

/-! ### Part 3: Complex-to-rational linear descent and Jacobian independence -/

/-- Any nonzero complex number is separated from `0` by some `ℚ`-linear functional `ℂ →ₗ[ℚ] ℚ`. -/
theorem exists_ratLinear_ne_zero {a : ℂ} (ha : a ≠ 0) : ∃ φ : ℂ →ₗ[ℚ] ℚ, φ a ≠ 0 := by
  let b := Module.Basis.ofVectorSpace ℚ ℂ
  have hne : b.repr a ≠ 0 := fun h => ha (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨idx, hidx⟩ : ∃ idx, b.repr a idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext hall)
  exact ⟨(Finsupp.lapply idx).comp b.repr.toLinearMap, hidx⟩

/-- Apply a `ℚ`-linear functional `φ : ℂ →ₗ[ℚ] ℚ` coefficientwise to `MvPolynomial (Fin 6) ℂ`. -/
def mapRatLin (φ : ℂ →ₗ[ℚ] ℚ) (P : Poly) : MvPolynomial (Fin 6) ℚ :=
  ∑ m ∈ P.support, monomial m (φ (P.coeff m))

theorem coeff_mapRatLin (φ : ℂ →ₗ[ℚ] ℚ) (P : Poly) (m : Fin 6 →₀ ℕ) :
    (mapRatLin φ P).coeff m = φ (P.coeff m) := by
  unfold mapRatLin
  rw [coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro d _ hdm
      simp [coeff_monomial, hdm]
    · intro h
      exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · have hc : P.coeff m = 0 := notMem_support_iff.mp hm
      rw [hc, map_zero]
    · intro d hd
      have hdm : d ≠ m := fun h => hm (h ▸ hd)
      simp [coeff_monomial, hdm]

theorem mapRatLin_add (φ : ℂ →ₗ[ℚ] ℚ) (P₁ P₂ : Poly) :
    mapRatLin φ (P₁ + P₂) = mapRatLin φ P₁ + mapRatLin φ P₂ := by
  ext m
  simp [coeff_mapRatLin]

theorem mapRatLin_sum {ι : Type*} (φ : ℂ →ₗ[ℚ] ℚ) (s : Finset ι) (f : ι → Poly) :
    mapRatLin φ (∑ i ∈ s, f i) = ∑ i ∈ s, mapRatLin φ (f i) := by
  ext m
  simp [coeff_mapRatLin]

theorem mapRatLin_C (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) :
    mapRatLin φ (C c) = C (φ c) := by
  ext m
  simp only [coeff_mapRatLin, coeff_C]
  split_ifs
  · rfl
  · simp

theorem mapRatLin_mul_rat (φ : ℂ →ₗ[ℚ] ℚ) (P : Poly) (R : MvPolynomial (Fin 6) ℚ) :
    mapRatLin φ (P * MvPolynomial.map (algebraMap ℚ ℂ) R) = mapRatLin φ P * R := by
  induction R using MvPolynomial.induction_on with
  | C r =>
    ext m
    simp only [map_C, mul_comm P (C _), mul_comm (mapRatLin φ P) (C r), coeff_C_mul,
      coeff_mapRatLin]
    have hsmul : algebraMap ℚ ℂ r * P.coeff m = r • P.coeff m := by
      rw [Algebra.smul_def]
    rw [hsmul, φ.map_smul, smul_eq_mul]
  | add p q hp hq =>
    rw [map_add, mul_add, mapRatLin_add, hp, hq, mul_add]
  | mul_X p j hp =>
    rw [map_mul, map_X, ← mul_assoc, ← mul_assoc, ← hp]
    ext m
    rw [coeff_mapRatLin]
    classical
    by_cases h : Finsupp.single j 1 ≤ m
    · have hm : m = (m - Finsupp.single j 1) + Finsupp.single j 1 :=
        (tsub_add_cancel_of_le h).symm
      conv_lhs => rw [hm, coeff_mul_X]
      conv_rhs => rw [hm, coeff_mul_X]
      rw [coeff_mapRatLin]
    · have hL : (P * MvPolynomial.map (algebraMap ℚ ℂ) p * X j).coeff m = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero ?_
        intro x hx
        have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
        by_cases hx2 : x.2 = Finsupp.single j 1
        · exfalso
          exact h (by rw [← hsum, hx2]; exact le_add_self)
        · simp [coeff_X, Ne.symm hx2]
      have hR : (mapRatLin φ (P * MvPolynomial.map (algebraMap ℚ ℂ) p) * X j).coeff m = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero ?_
        intro x hx
        have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
        by_cases hx2 : x.2 = Finsupp.single j 1
        · exfalso
          exact h (by rw [← hsum, hx2]; exact le_add_self)
        · simp [coeff_X, Ne.symm hx2]
      rw [hL, hR, map_zero]

theorem mapRatLin_isHomogeneous (φ : ℂ →ₗ[ℚ] ℚ) {P : Poly} {d : ℕ} (hP : P.IsHomogeneous d) :
    (mapRatLin φ P).IsHomogeneous d := by
  intro m hm
  rw [coeff_mapRatLin] at hm
  have hne : P.coeff m ≠ 0 := fun h => hm (by rw [h, map_zero])
  exact hP hne

/-- Clear denominators of any finite family of rationals into `ℤ` using a positive natural
multiplier. -/
theorem exists_pos_nat_clear_den {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ (N : ℕ) (g : ι → ℤ), 0 < N ∧ ∀ i, (N : ℚ) * f i = (g i : ℚ) := by
  let N : ℕ := ∏ i : ι, (f i).den
  have hNpos : 0 < N := Finset.prod_pos (fun i _ => (f i).pos)
  refine ⟨N, fun i => ((N / (f i).den : ℕ) : ℤ) * (f i).num, hNpos, fun i => ?_⟩
  have hdvd : (f i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hNeq : (N : ℚ) = ((N / (f i).den : ℕ) : ℚ) * ((f i).den : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  rw [hNeq, mul_assoc, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]

/-- Degree-1 homogeneous polynomials are linear combinations of the six variables `X j`. -/
private theorem eq_sum_linear_of_isHomogeneous_one {R : Type*} [CommRing R]
    (L : MvPolynomial (Fin 6) R) (hL : L.IsHomogeneous 1) :
    L = ∑ j : Fin 6, C (L.coeff (Finsupp.single j 1)) * X j := by
  ext m
  rw [coeff_sum]
  by_cases h1 : (Finsupp.weight 1) m = 1
  · have hex : ∃ j : Fin 6, m = Finsupp.single j 1 := by
      have hsum : ∑ i : Fin 6, m i = 1 := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
      have hne : ∃ j : Fin 6, m j ≠ 0 := by
        by_contra h
        push Not at h
        simp [h] at hsum
      obtain ⟨j, hj⟩ := hne
      refine ⟨j, Finsupp.ext fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        have hle : m i ≤ 1 := by
          rw [← hsum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Finsupp.single_eq_same]
        omega
      · have hle : m i + m j ≤ 1 := by
          rw [← hsum]
          have hsub : ({i, j} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset (f := fun k => m k) hsub
          simpa [Finset.sum_pair hij] using hs
        simp only [Finsupp.single_eq_of_ne hij]
        omega
    obtain ⟨j, rfl⟩ := hex
    rw [Finset.sum_eq_single j]
    · simp [coeff_X]
    · intro k _ hkj
      have hne : Finsupp.single k 1 ≠ Finsupp.single j 1 := by
        intro h
        have := congrArg (fun f => f k) h
        simp [hkj] at this
      simp [coeff_C_mul, coeff_X, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hL0 : L.coeff m = 0 := by
      by_contra hne
      exact h1 (hL hne)
    rw [hL0, eq_comm]
    refine Finset.sum_eq_zero ?_
    intro j _
    have hne : Finsupp.single j 1 ≠ m := by
      intro h
      apply h1
      rw [← h]
      simp [Finsupp.weight_apply, Finsupp.sum_single_index]
    simp [coeff_C_mul, coeff_X, hne]

/-- Degree-6 component of `B * P` when `P` is homogeneous of degree `5` equals
`homogeneousComponent 1 B * P`. -/
private theorem homogeneousComponent_six_mul_deg5 (B P : Poly) (hP : P.IsHomogeneous 5) :
    homogeneousComponent 6 (B * P) = homogeneousComponent 1 B * P := by
  ext m
  rw [coeff_homogeneousComponent, Finsupp.degree_eq_weight_one]
  change (if (Finsupp.weight (1 : Fin 6 → ℕ)) m = 6 then (B * P).coeff m else 0) = _
  by_cases hm : (Finsupp.weight 1) m = 6
  · simp only [hm, ↓reduceIte, coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    rw [coeff_homogeneousComponent, Finsupp.degree_eq_weight_one]
    change _ = (if (Finsupp.weight (1 : Fin 6 → ℕ)) x.1 = 1 then B.coeff x.1 else 0) * P.coeff x.2
    by_cases hPx : P.coeff x.2 = 0
    · simp [hPx]
    · have hx2 : (Finsupp.weight 1) x.2 = 5 := hP hPx
      have hx1 : (Finsupp.weight 1) x.1 = 1 := by
        have hw := congrArg (Finsupp.weight (1 : Fin 6 → ℕ)) hsum
        rw [map_add, hx2, hm] at hw
        omega
      simp only [hx1, ↓reduceIte]
  · simp only [hm, ↓reduceIte]
    have hhom : (homogeneousComponent 1 B * P).IsHomogeneous 6 :=
      (homogeneousComponent_isHomogeneous 1 B).mul hP
    by_contra hne
    exact hm (hhom (Ne.symm hne))

/-- Core mod-5 descent for integer Jacobian relations among `A_int`, `delta_int`, and
`pderiv i F_int`. -/
private theorem jacobian_int_indep (a b : ℤ) (c : Fin 6 → Fin 6 → ℤ)
    (heq : C a * (C (M_prod ^ 3) * A_int) + C b * (C (M_prod ^ 2) * delta_int) =
      ∑ i : Fin 6, (∑ j : Fin 6, C (c i j) * X j) * pderiv i F_int) :
    a = 0 ∧ b = 0 := by
  have hmain : ∀ n : ℕ, ∀ (a b : ℤ) (c : Fin 6 → Fin 6 → ℤ),
      a.natAbs + b.natAbs = n →
      C a * (C (M_prod ^ 3) * A_int) + C b * (C (M_prod ^ 2) * delta_int) =
        ∑ i : Fin 6, (∑ j : Fin 6, C (c i j) * X j) * pderiv i F_int →
      a = 0 ∧ b = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b c hn hrel
      by_cases h0 : a = 0 ∧ b = 0
      · exact h0
      · have hpos : 0 < a.natAbs + b.natAbs := by omega
        have hmod := congrArg (MvPolynomial.map (Int.castRingHom (ZMod 5))) hrel
        simp only [map_add, map_mul, map_sum, map_C, map_X, Int.coe_castRingHom, Int.cast_pow,
          pderiv_F_int_mod5, delta_int_mod5] at hmod
        have hA5 : MvPolynomial.map (Int.castRingHom (ZMod 5)) A_int = X 0 ^ 3 * X 3 ^ 3 := by
          simp [A_int]
        rw [hA5] at hmod
        have hM5 : (M_prod : ZMod 5) = 4 := by decide
        have hcancel :
            C (a : ZMod 5) * (X 0 ^ 3 * X 3 ^ 3) +
              C ((b : ZMod 5) * 64) * (∏ i : Fin 6, X i) =
            ∑ i : Fin 6, (∑ j : Fin 6, C (c i j : ZMod 5) * X j) * X i ^ 5 := by
          have hM3 : (M_prod ^ 3 : ZMod 5) = 4 := by rw [hM5]; decide
          have hM2 : (M_prod ^ 2 : ZMod 5) = 1 := by rw [hM5]; decide
          have h64 : (64 : ZMod 5) = 4 := by decide
          rw [hM3, hM2, hM5, h64] at hmod
          have hmul :
              C (4 : ZMod 5) *
                (C (a : ZMod 5) * (X 0 ^ 3 * X 3 ^ 3) +
                  C ((b : ZMod 5) * 64) * (∏ i : Fin 6, X i)) =
              C (4 : ZMod 5) *
                ∑ i : Fin 6, (∑ j : Fin 6, C (c i j : ZMod 5) * X j) * X i ^ 5 := by
            calc
              _ = C (a : ZMod 5) * (C (4 : ZMod 5) * (X 0 ^ 3 * X 3 ^ 3)) +
                    C (b : ZMod 5) * (C (1 : ZMod 5) *
                      (C (4 : ZMod 5) * C (4 : ZMod 5) * ∏ i : Fin 6, X i)) := by
                  rw [h64, mul_add, ← mul_assoc, mul_comm (C (4 : ZMod 5)) (C (a : ZMod 5)),
                    mul_assoc]
                  congr 1
                  rw [map_one, one_mul, map_mul]
                  ring
              _ = ∑ i : Fin 6, (∑ j : Fin 6, C (c i j : ZMod 5) * X j) *
                    (C (4 : ZMod 5) * X i ^ 5) := hmod
              _ = _ := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro i _
                  rw [mul_left_comm]
          have h4ne : (C (4 : ZMod 5) : MvPolynomial (Fin 6) (ZMod 5)) ≠ 0 := by
            intro h
            have := congrArg (fun p => p.coeff 0) h
            simp at this
            exact absurd this (by decide)
          exact mul_left_cancel₀ h4ne hmul
        have hprod_mon : (∏ i : Fin 6, (X i : MvPolynomial (Fin 6) (ZMod 5))) =
            monomial (monom6 1 1 1 1 1 1) 1 := by
          rw [monomial_eq, map_one, one_mul, Finsupp.prod]
          have hsupp : (monom6 1 1 1 1 1 1).support = Finset.univ := by
            ext i
            fin_cases i <;> simp
          rw [hsupp]
          apply Finset.prod_congr rfl
          intro i _
          fin_cases i <;> simp
        have hA_mon : (X 0 ^ 3 * X 3 ^ 3 : MvPolynomial (Fin 6) (ZMod 5)) =
            monomial (monom6 3 0 0 3 0 0) 1 := by
          rw [monomial_eq, map_one, one_mul, Finsupp.prod]
          have hsupp : (monom6 3 0 0 3 0 0).support = {0, 3} := by
            ext i
            fin_cases i <;> simp
          rw [hsupp, Finset.prod_pair (by decide)]
          simp
        have hRHS_mon : ∀ i j : Fin 6,
            (C (c i j : ZMod 5) * X j * X i ^ 5 : MvPolynomial (Fin 6) (ZMod 5)) =
              monomial (Finsupp.single j 1 + Finsupp.single i 5) (c i j : ZMod 5) := by
          intro i j
          rw [X, X_pow_eq_monomial, C_mul_monomial, mul_one, monomial_mul_monomial, mul_one]
        have hRHS_eq :
            (∑ i : Fin 6, (∑ j : Fin 6, C (c i j : ZMod 5) * X j) * X i ^ 5) =
              ∑ i : Fin 6, ∑ j : Fin 6,
                monomial (Finsupp.single j 1 + Finsupp.single i 5) (c i j : ZMod 5) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          exact hRHS_mon i j
        rw [hA_mon, hprod_mon, C_mul_monomial, C_mul_monomial, mul_one, mul_one, hRHS_eq] at hcancel
        have ha5 : (a : ZMod 5) = 0 := by
          have hc := congrArg (fun p => p.coeff (monom6 3 0 0 3 0 0)) hcancel
          simp only [coeff_add', coeff_monomial, coeff_sum] at hc
          have hne : monom6 1 1 1 1 1 1 ≠ monom6 3 0 0 3 0 0 := by
            intro h
            have := congrArg (fun f => f 0) h
            simp at this
          have hR0 : ∀ i j : Fin 6,
              (if Finsupp.single j 1 + Finsupp.single i 5 = monom6 3 0 0 3 0 0
                then (c i j : ZMod 5) else 0) = 0 := by
            intro i j
            have hneq : Finsupp.single j 1 + Finsupp.single i 5 ≠ monom6 3 0 0 3 0 0 := by
              intro h
              have hi := congrArg (fun f => f i) h
              have hge : 5 ≤ (Finsupp.single j 1 + Finsupp.single i 5 : Fin 6 →₀ ℕ) i := by simp
              have hle : monom6 3 0 0 3 0 0 i ≤ 3 := by
                fin_cases i <;> simp
              omega
            simp [hneq]
          simp [hne, hR0] at hc
          exact hc
        have hb5 : (b : ZMod 5) = 0 := by
          have hc := congrArg (fun p => p.coeff (monom6 1 1 1 1 1 1)) hcancel
          simp only [coeff_add', coeff_monomial, coeff_sum] at hc
          have hne : monom6 3 0 0 3 0 0 ≠ monom6 1 1 1 1 1 1 := by
            intro h
            have := congrArg (fun f => f 0) h
            simp at this
          have hR0 : ∀ i j : Fin 6,
              (if Finsupp.single j 1 + Finsupp.single i 5 = monom6 1 1 1 1 1 1
                then (c i j : ZMod 5) else 0) = 0 := by
            intro i j
            have hneq : Finsupp.single j 1 + Finsupp.single i 5 ≠ monom6 1 1 1 1 1 1 := by
              intro h
              have hi := congrArg (fun f => f i) h
              have hge : 5 ≤ (Finsupp.single j 1 + Finsupp.single i 5 : Fin 6 →₀ ℕ) i := by simp
              have hle : monom6 1 1 1 1 1 1 i ≤ 1 := by
                fin_cases i <;> simp
              omega
            simp [hneq]
          simp [hne, hR0] at hc
          have h64 : (64 : ZMod 5) ≠ 0 := by decide
          exact hc.resolve_right h64
        have hc5 : ∀ i j : Fin 6, (c i j : ZMod 5) = 0 := by
          intro i0 j0
          have hc := congrArg
            (fun p => p.coeff (Finsupp.single j0 1 + Finsupp.single i0 5)) hcancel
          simp only [ha5, hb5, zero_mul, map_zero, zero_add, coeff_zero', coeff_sum,
            coeff_monomial] at hc
          rw [Finset.sum_eq_single i0] at hc
          · rw [Finset.sum_eq_single j0] at hc
            · simp at hc
              exact hc.symm
            · intro j _ hjj0
              have hneq : Finsupp.single j 1 + Finsupp.single i0 5 ≠
                  Finsupp.single j0 1 + Finsupp.single i0 5 := by
                intro h
                have := congrArg (fun f => f j) h
                by_cases hji : j = i0
                · subst hji; simp [Ne.symm hjj0] at this
                · simp [hji, Ne.symm hjj0] at this
              simp [hneq]
            · intro h
              exact absurd (Finset.mem_univ _) h
          · intro i _ hii0
            refine Finset.sum_eq_zero ?_
            intro j _
            have hneq : Finsupp.single j 1 + Finsupp.single i 5 ≠
                Finsupp.single j0 1 + Finsupp.single i0 5 := by
              intro h
              have hi := congrArg (fun f => f i) h
              have hge : 5 ≤ (Finsupp.single j 1 + Finsupp.single i 5 : Fin 6 →₀ ℕ) i := by simp
              have hle : (Finsupp.single j0 1 + Finsupp.single i0 5 : Fin 6 →₀ ℕ) i ≤ 1 := by
                simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hii0, add_zero]
                by_cases hji0 : j0 = i <;> simp [hji0]
              omega
            simp [hneq]
          · intro h
            exact absurd (Finset.mem_univ _) h
        have hda : (5 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha5
        have hdb : (5 : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp hb5
        have hdc : ∀ i j : Fin 6, (5 : ℤ) ∣ c i j := fun i j =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd (c i j) 5).mp (hc5 i j)
        obtain ⟨a', ha'⟩ := hda
        obtain ⟨b', hb'⟩ := hdb
        let c' : Fin 6 → Fin 6 → ℤ := fun i j => c i j / 5
        have hc' : ∀ i j, c i j = 5 * c' i j := fun i j =>
          (Int.mul_ediv_cancel' (hdc i j)).symm
        have hrel' :
            C a' * (C (M_prod ^ 3) * A_int) + C b' * (C (M_prod ^ 2) * delta_int) =
              ∑ i : Fin 6, (∑ j : Fin 6, C (c' i j) * X j) * pderiv i F_int := by
          have h5 : (C (5 : ℤ) : MvPolynomial (Fin 6) ℤ) ≠ 0 := by norm_num
          apply mul_left_cancel₀ h5
          calc
            C (5 : ℤ) * (C a' * (C (M_prod ^ 3) * A_int) + C b' * (C (M_prod ^ 2) * delta_int))
              = C a * (C (M_prod ^ 3) * A_int) + C b * (C (M_prod ^ 2) * delta_int) := by
                rw [ha', hb']
                simp only [map_mul]
                ring
            _ = ∑ i : Fin 6, (∑ j : Fin 6, C (c i j) * X j) * pderiv i F_int := hrel
            _ = C (5 : ℤ) * ∑ i : Fin 6, (∑ j : Fin 6, C (c' i j) * X j) * pderiv i F_int := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i _
                rw [← mul_assoc, Finset.mul_sum]
                congr 1
                apply Finset.sum_congr rfl
                intro j _
                rw [hc' i j, map_mul]
                ring
        have hlt : a'.natAbs + b'.natAbs < n := by
          rw [← hn, ha', hb', Int.natAbs_mul, Int.natAbs_mul]
          norm_num
          omega
        have hres := ih (a'.natAbs + b'.natAbs) hlt a' b' c' rfl hrel'
        rw [ha', hb', hres.1, hres.2]
        simp
  exact hmain (a.natAbs + b.natAbs) a b c rfl heq

/-- **Linear independence of `[A]` and `[δ]` in the Jacobian ring `ℂ[Z] / J(F)`**:
no nontrivial `ℂ`-linear combination of `HodgeSubmission.A` and `delta` lies in `J(F)`. -/
theorem target_independent_of_delta_mod_jacobian (a b : ℂ) (B : Fin 6 → Poly)
    (h : C a * HodgeSubmission.A + C b * delta =
      ∑ i : Fin 6, B i * pderiv i HodgeSubmission.F) :
    a = 0 ∧ b = 0 := by
  have hcomp := congrArg (homogeneousComponent 6) h
  have hA6 : homogeneousComponent 6 (C a * HodgeSubmission.A) = C a * HodgeSubmission.A :=
    homogeneousComponent_eq_self
      (by simpa using (isHomogeneous_C (Fin 6) a).mul A_isHomogeneous)
  have hd6 : homogeneousComponent 6 (C b * delta) = C b * delta :=
    homogeneousComponent_eq_self
      (by simpa using (isHomogeneous_C (Fin 6) b).mul delta_isHomogeneous)
  rw [map_add, hA6, hd6, map_sum] at hcomp
  have hR6 : ∀ i : Fin 6,
      homogeneousComponent 6 (B i * pderiv i HodgeSubmission.F) =
        homogeneousComponent 1 (B i) * pderiv i HodgeSubmission.F := fun i =>
    homogeneousComponent_six_mul_deg5 (B i) (pderiv i HodgeSubmission.F)
      (isHomogeneous_pderiv F_isHomogeneous i)
  simp_rw [hR6] at hcomp
  by_contra hne
  have hne' : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne hall
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ →ₗ[ℚ] ℚ, φ a ≠ 0 ∨ φ b ≠ 0 := by
    rcases hne' with ha | hb
    · obtain ⟨φ, hφ⟩ := exists_ratLinear_ne_zero ha
      exact ⟨φ, Or.inl hφ⟩
    · obtain ⟨φ, hφ⟩ := exists_ratLinear_ne_zero hb
      exact ⟨φ, Or.inr hφ⟩
  have hrat := congrArg (mapRatLin φ) hcomp
  rw [mapRatLin_add, mapRatLin_sum, ← map_A_rat, ← map_delta_rat, ← map_F_rat] at hrat
  simp_rw [← map_pderiv_rat] at hrat
  rw [mapRatLin_mul_rat, mapRatLin_mul_rat, mapRatLin_C, mapRatLin_C] at hrat
  simp_rw [mapRatLin_mul_rat] at hrat
  let L : Fin 6 → MvPolynomial (Fin 6) ℚ := fun i => mapRatLin φ (homogeneousComponent 1 (B i))
  have hL : ∀ i, L i = ∑ j : Fin 6, C ((L i).coeff (Finsupp.single j 1)) * X j := fun i =>
    eq_sum_linear_of_isHomogeneous_one (L i)
      (mapRatLin_isHomogeneous φ (homogeneousComponent_isHomogeneous 1 (B i)))
  let allRats : Option (Option (Fin 6 × Fin 6)) → ℚ := fun x =>
    match x with
    | none => φ a
    | some none => φ b
    | some (some p) => (L p.1).coeff (Finsupp.single p.2 1)
  obtain ⟨N, g, hNpos, hg⟩ := exists_pos_nat_clear_den allRats
  let az : ℤ := g none
  let bz : ℤ := g (some none)
  let cz : Fin 6 → Fin 6 → ℤ := fun i j => g (some (some (i, j)))
  have haz : (N : ℚ) * φ a = (az : ℚ) := hg none
  have hbz : (N : ℚ) * φ b = (bz : ℚ) := hg (some none)
  have hcz : ∀ i j, (N : ℚ) * (L i).coeff (Finsupp.single j 1) = (cz i j : ℚ) := fun i j =>
    hg (some (some (i, j)))
  have hint_rat :
      MvPolynomial.map (Int.castRingHom ℚ)
          (C az * (C (M_prod ^ 3) * A_int) + C bz * (C (M_prod ^ 2) * delta_int)) =
        MvPolynomial.map (Int.castRingHom ℚ)
          (∑ i : Fin 6, (∑ j : Fin 6, C (cz i j) * X j) * pderiv i F_int) := by
    simp only [map_add, map_mul, map_sum, map_C, map_X, Int.coe_castRingHom, Int.cast_pow,
      map_pderiv_rat, map_F_int_rat, map_delta_int_rat]
    have hA : MvPolynomial.map (Int.castRingHom ℚ) A_int = A_rat := by simp [A_int, A_rat]
    rw [hA]
    have hscale := congrArg (fun p => C ((N : ℚ) * (M_prod : ℚ) ^ 3) * p) hrat
    have hLHS :
        C (az : ℚ) * (C ((M_prod : ℚ) ^ 3) * A_rat) +
          C (bz : ℚ) * (C ((M_prod : ℚ) ^ 2) * (C (M_prod : ℚ) * delta_rat)) =
        C ((N : ℚ) * (M_prod : ℚ) ^ 3) * (C (φ a) * A_rat + C (φ b) * delta_rat) := by
      rw [← haz, ← hbz]
      simp only [map_mul, map_pow]
      ring
    have hRHS :
        ∑ i : Fin 6, (∑ j : Fin 6, C (cz i j : ℚ) * X j) *
            pderiv i (C ((M_prod : ℚ) ^ 3) * F_rat) =
        C ((N : ℚ) * (M_prod : ℚ) ^ 3) * ∑ i : Fin 6, L i * pderiv i F_rat := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hL i, pderiv_mul, pderiv_C, zero_mul, zero_add]
      have hlin : (∑ j : Fin 6, C (cz i j : ℚ) * X j) =
          C (N : ℚ) * ∑ j : Fin 6, C ((L i).coeff (Finsupp.single j 1)) * X j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← hcz i j, map_mul]
        ring
      rw [hlin, map_mul]
      ring
    rw [hLHS, hRHS]
    exact hscale
  have hint :
      C az * (C (M_prod ^ 3) * A_int) + C bz * (C (M_prod ^ 2) * delta_int) =
        ∑ i : Fin 6, (∑ j : Fin 6, C (cz i j) * X j) * pderiv i F_int :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hint_rat
  have habz := jacobian_int_indep az bz cz hint
  have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  rcases hφ with hφa | hφb
  · rw [habz.1, Int.cast_zero] at haz
    exact hφa ((mul_eq_zero.mp haz).resolve_left hNne)
  · rw [habz.2, Int.cast_zero] at hbz
    exact hφb ((mul_eq_zero.mp hbz).resolve_left hNne)

theorem A_not_mem_jacobian (B : Fin 6 → Poly) :
    HodgeSubmission.A ≠ ∑ i : Fin 6, B i * pderiv i HodgeSubmission.F := by
  intro h
  have h0 := target_independent_of_delta_mod_jacobian 1 0 B (by simpa using h)
  exact one_ne_zero h0.1

theorem delta_not_mem_jacobian (B : Fin 6 → Poly) :
    delta ≠ ∑ i : Fin 6, B i * pderiv i HodgeSubmission.F := by
  intro h
  have h0 := target_independent_of_delta_mod_jacobian 0 1 B (by simpa using h)
  exact one_ne_zero h0.2

theorem residual_not_mem_jacobian (c : ℂ) (B : Fin 6 → Poly) :
    HodgeSubmission.A - C c * delta ≠ ∑ i : Fin 6, B i * pderiv i HodgeSubmission.F := by
  intro h
  have h' : C 1 * HodgeSubmission.A + C (-c) * delta =
      ∑ i : Fin 6, B i * pderiv i HodgeSubmission.F := by
    rw [map_one, one_mul, map_neg]
    simpa [sub_eq_add_neg] using h
  have h0 := target_independent_of_delta_mod_jacobian 1 (-c) B h'
  exact one_ne_zero h0.1

/-! ### Part 4: Canonical socle/trace decomposition `A - C c * δ = ∑ Q_k H_k` with `c ≠ 0` -/

/-- Monomial-level `Y`-odd parity predicate over any coefficient ring `R`. -/
def IsYOdd {R : Type*} [CommRing R] (P : MvPolynomial (Fin 6) R) : Prop :=
  ∀ ⦃m : Fin 6 →₀ ℕ⦄, P.coeff m ≠ 0 → (m 3 + m 4 + m 5) % 2 = 1

/-- Monomial-level `Y`-even parity predicate over any coefficient ring `R`. -/
def IsYEven {R : Type*} [CommRing R] (P : MvPolynomial (Fin 6) R) : Prop :=
  ∀ ⦃m : Fin 6 →₀ ℕ⦄, P.coeff m ≠ 0 → (m 3 + m 4 + m 5) % 2 = 0

theorem signChange_tau_monomial (m : Fin 6 →₀ ℕ) (c : ℂ) :
    signChange tau (monomial m c) =
      monomial m (c * (-1 : ℂ) ^ (m 3 + m 4 + m 5)) := by
  rw [monomial_eq, map_mul, signChange_C, Finsupp.prod, map_prod]
  have hprod :
      ∏ i ∈ m.support, signChange tau ((X i : Poly) ^ m i) =
        C ((-1 : ℂ) ^ (m 3 + m 4 + m 5)) * ∏ i ∈ m.support, (X i : Poly) ^ m i := by
    have hstep :
        ∏ i ∈ m.support, signChange tau ((X i : Poly) ^ m i) =
          (∏ i ∈ m.support, C (tau i ^ m i)) * ∏ i ∈ m.support, (X i : Poly) ^ m i := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [map_pow, signChange_X, mul_pow, map_pow]
    rw [hstep, ← map_prod]
    congr 2
    have hall : ∏ i ∈ m.support, tau i ^ m i = ∏ i : Fin 6, tau i ^ m i :=
      Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
    rw [hall, Fin.prod_univ_six]
    simp only [tau, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow,
      one_mul]
    rw [← pow_add, ← pow_add]
  rw [hprod, ← mul_assoc, ← map_mul, monomial_eq, Finsupp.prod]

theorem isYOdd_iff_signChange_tau (P : Poly) :
    IsYOdd P ↔ signChange tau P = -P := by
  constructor
  · intro h
    rw [P.as_sum, map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [signChange_tau_monomial]
    have hodd : (m 3 + m 4 + m 5) % 2 = 1 := h (mem_support_iff.mp hm)
    have hneg : (-1 : ℂ) ^ (m 3 + m 4 + m 5) = -1 := by
      rw [← Nat.div_add_mod (m 3 + m 4 + m 5) 2, hodd, pow_add, pow_mul]
      norm_num
    rw [hneg, mul_neg_one, map_neg]
  · intro h m hm
    have hc := congrArg (fun p => p.coeff m) h
    have hsign : (signChange tau P).coeff m = P.coeff m * (-1 : ℂ) ^ (m 3 + m 4 + m 5) := by
      rw [P.as_sum, map_sum, coeff_sum]
      rw [Finset.sum_eq_single m]
      · simp [signChange_tau_monomial]
      · intro d _ hdm
        simp [signChange_tau_monomial, coeff_monomial, hdm]
      · intro hnot
        exact absurd (mem_support_iff.mpr hm) hnot
    rw [hsign, coeff_neg'] at hc
    have hpow : (-1 : ℂ) ^ (m 3 + m 4 + m 5) = -1 := by
      have h1 : P.coeff m * ((-1 : ℂ) ^ (m 3 + m 4 + m 5) + 1) = 0 := by
        linear_combination hc
      have h2 := (mul_eq_zero.mp h1).resolve_left hm
      linear_combination h2
    rcases Nat.mod_two_eq_zero_or_one (m 3 + m 4 + m 5) with hev | hodd
    · exfalso
      have h1 : (-1 : ℂ) ^ (m 3 + m 4 + m 5) = 1 := by
        rw [← Nat.div_add_mod (m 3 + m 4 + m 5) 2, hev, add_zero, pow_mul]
        norm_num
      rw [h1] at hpow
      norm_num at hpow
    · exact hodd

private theorem finite_oddMonoms (d : ℕ) :
    {m : Fin 6 →₀ ℕ | (Finsupp.weight 1) m = d ∧ (m 3 + m 4 + m 5) % 2 = 1}.Finite := by
  refine Set.Finite.subset
    (((Fintype.piFinset (fun _ : Fin 6 => Finset.range (d + 1))).finite_toSet).image
      Finsupp.equivFunOnFinite.symm) ?_
  intro m ⟨hd, _⟩
  refine ⟨fun i => m i, ?_, by ext i; simp [Finsupp.equivFunOnFinite]⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hsum : ∑ k : Fin 6, m k = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd
  have hle : m i ≤ d := by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Noncomputable finite set of all degree-`d` `Y`-odd monomials in `6` variables
(kept opaque via `Set.Finite.toFinset` so kernel reduction never enumerates `(d+1)^6` tuples). -/
def oddMonoms (d : ℕ) : Finset (Fin 6 →₀ ℕ) :=
  (finite_oddMonoms d).toFinset

theorem mem_oddMonoms {d : ℕ} {m : Fin 6 →₀ ℕ} :
    m ∈ oddMonoms d ↔ (Finsupp.weight 1) m = d ∧ (m 3 + m 4 + m 5) % 2 = 1 :=
  (finite_oddMonoms d).mem_toFinset

/-- The finite-dimensional submodule of degree-`d` `Y`-odd polynomials over `R`. -/
def YOddSubmodule (R : Type*) [CommRing R] (d : ℕ) :
    Submodule R (MvPolynomial (Fin 6) R) where
  carrier := {P | P.IsHomogeneous d ∧ IsYOdd P}
  zero_mem' := ⟨isHomogeneous_zero _ _ _, fun _ h => absurd rfl h⟩
  add_mem' := fun {p q} hp hq =>
    ⟨hp.1.add hq.1, fun m hm => by
      rw [coeff_add'] at hm
      by_cases hpm : p.coeff m = 0
      · rw [hpm, zero_add] at hm
        exact hq.2 hm
      · exact hp.2 hpm⟩
  smul_mem' := fun r {p} hp =>
    ⟨by
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C (Fin 6) r).mul hp.1,
     fun m hm => by
      rw [coeff_smul'] at hm
      exact hp.2 (right_ne_zero_of_mul hm)⟩

/-- Monomial basis equivalence between `YOddSubmodule R d` and `oddMonoms d → R`. -/
def yOddEquiv (R : Type*) [CommRing R] (d : ℕ) :
    YOddSubmodule R d ≃ₗ[R] (oddMonoms d → R) where
  toFun P m := P.1.coeff m.1
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun f := ⟨∑ m ∈ oddMonoms d, monomial m (if h : m ∈ oddMonoms d then f ⟨m, h⟩ else 0),
    ⟨by
      refine IsHomogeneous.sum _ _ _ ?_
      intro m hm
      have hdeg := (mem_oddMonoms.mp hm).1
      intro k hk
      rw [coeff_monomial] at hk
      by_cases hmk : m = k
      · rw [← hmk]
        exact hdeg
      · simp [hmk] at hk,
     fun k hk => by
      rw [coeff_sum] at hk
      have hex : ∃ m ∈ oddMonoms d,
          (monomial m (if h : m ∈ oddMonoms d then f ⟨m, h⟩ else 0)).coeff k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hk (Finset.sum_eq_zero hall)
      obtain ⟨m, hm, hmk⟩ := hex
      rw [coeff_monomial] at hmk
      by_cases heq : m = k
      · subst heq
        exact (mem_oddMonoms.mp hm).2
      · simp [heq] at hmk⟩⟩
  left_inv P := by
    apply Subtype.ext
    ext m
    rw [coeff_sum]
    by_cases hm : m ∈ oddMonoms d
    · rw [Finset.sum_eq_single m]
      · simp [hm]
      · intro k _ hkm
        simp [coeff_monomial, hkm]
      · intro h
        exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hne
        exact hm (mem_oddMonoms.mpr ⟨P.2.1 hne, P.2.2 hne⟩)
      · intro k hk
        have hkm : k ≠ m := fun h => hm (h ▸ hk)
        simp [coeff_monomial, hkm]
  right_inv f := by
    ext ⟨m, hm⟩
    simp only [coeff_sum]
    rw [Finset.sum_eq_single m]
    · simp [hm]
    · intro k _ hkm
      simp [coeff_monomial, hkm]
    · intro h
      exact absurd hm h

private theorem coeff_yOddEquiv_symm {R : Type*} [CommRing R] {d : ℕ}
    (f : oddMonoms d → R) (m : Fin 6 →₀ ℕ) :
    ((yOddEquiv R d).symm f).1.coeff m =
      if h : m ∈ oddMonoms d then f ⟨m, h⟩ else 0 := by
  by_cases hm : m ∈ oddMonoms d
  · simp only [hm, ↓reduceDIte]
    exact congrFun ((yOddEquiv R d).apply_symm_apply f) ⟨m, hm⟩
  · simp only [hm, ↓reduceDIte]
    by_contra hne
    exact hm (mem_oddMonoms.mpr ⟨((yOddEquiv R d).symm f).2.1 hne,
      ((yOddEquiv R d).symm f).2.2 hne⟩)

/-- Key parity observation: for any `Y`-odd degree-6 monomial `d`, at most TWO variables have
exponent `≥ 2`. -/
private theorem at_most_two_ge_two_of_yOdd6 {d : Fin 6 →₀ ℕ}
    (hd : (Finsupp.weight 1) d = 6) (hodd : (d 3 + d 4 + d 5) % 2 = 1)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 2 ≤ d a) (hb : 2 ≤ d b) (hc : 2 ≤ d c) : False := by
  have hsum : ∑ i : Fin 6, d i = 6 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd
  let S : Finset (Fin 6) := {a, b, c}
  have hS_sum : ∑ i ∈ S, d i = d a + d b + d c := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
    ring
  have hrest : ∑ i ∈ Finset.univ \ S, d i = 0 := by
    have hpart := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i => d i)
    rw [hsum, hS_sum] at hpart
    omega
  have hzero : ∀ i ∉ S, d i = 0 := fun i hi =>
    Finset.sum_eq_zero_iff.mp hrest i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
  have hsumS : d a + d b + d c = 6 := by
    have hpart := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i => d i)
    rw [hsum, hS_sum, hrest, zero_add] at hpart
    exact hpart
  have heven : ∀ i : Fin 6, d i % 2 = 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> omega
    · rw [hzero i hi]
  have h3 := heven 3
  have h4 := heven 4
  have h5 := heven 5
  omega

/-- Pairs `(j, k)` with `j < k` indexing degree-2 Koszul syzygies. -/
abbrev KoszulPair := {p : Fin 6 × Fin 6 // p.1 < p.2}

/-- The `Q`-ideal map `(YOdd 4)^6 → YOdd 6` for a given 6-tuple of `Y`-even quadrics `P`. -/
def quadricIdealMap {R : Type*} [CommRing R] (P : Fin 6 → MvPolynomial (Fin 6) R)
    (hPdeg : ∀ k, (P k).IsHomogeneous 2) (hPeven : ∀ k, IsYEven (P k)) :
    (Fin 6 → YOddSubmodule R 4) →ₗ[R] YOddSubmodule R 6 where
  toFun H := ⟨∑ k : Fin 6, P k * (H k).1,
    ⟨IsHomogeneous.sum _ _ _ (fun k _ => (hPdeg k).mul (H k).2.1),
     fun m hm => by
      rw [coeff_sum] at hm
      have hex : ∃ k : Fin 6, (P k * (H k).1).coeff m ≠ 0 := by
        by_contra hall; push Not at hall; exact hm (Finset.sum_eq_zero (fun k _ => hall k))
      obtain ⟨k, hk⟩ := hex
      rw [coeff_mul] at hk
      have hex2 : ∃ x ∈ Finset.antidiagonal m, (P k).coeff x.1 * (H k).1.coeff x.2 ≠ 0 := by
        by_contra hall; push Not at hall; exact hk (Finset.sum_eq_zero hall)
      obtain ⟨⟨d1, d2⟩, hdm, hne⟩ := hex2
      have h1 : (d1 3 + d1 4 + d1 5) % 2 = 0 := hPeven k (left_ne_zero_of_mul hne)
      have h2 : (d2 3 + d2 4 + d2 5) % 2 = 1 := (H k).2.2 (right_ne_zero_of_mul hne)
      rw [← Finset.mem_antidiagonal.mp hdm]
      simp only [Finsupp.add_apply]; omega⟩⟩
  map_add' _ _ := Subtype.ext (by simp [mul_add, Finset.sum_add_distrib])
  map_smul' r H := Subtype.ext (by
    simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, smul_eq_C_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring)

/-- The Koszul syzygy map `(YOdd 2)^{15} → (YOdd 4)^6` for any 6-tuple of `Y`-even quadrics `P`. -/
def koszulMap {R : Type*} [CommRing R] (P : Fin 6 → MvPolynomial (Fin 6) R)
    (hPdeg : ∀ k, (P k).IsHomogeneous 2) (hPeven : ∀ k, IsYEven (P k)) :
    (KoszulPair → YOddSubmodule R 2) →ₗ[R] (Fin 6 → YOddSubmodule R 4) where
  toFun G k :=
    ⟨∑ p : KoszulPair,
        (if p.1.2 = k then P p.1.1 * (G p).1
         else if p.1.1 = k then -(P p.1.2 * (G p).1)
         else 0),
     ⟨IsHomogeneous.sum _ _ _ (fun p _ => by
        split_ifs
        · exact (hPdeg p.1.1).mul (G p).2.1
        · exact ((hPdeg p.1.2).mul (G p).2.1).neg
        · exact isHomogeneous_zero _ _ _),
      fun m hm => by
        rw [coeff_sum] at hm
        have hex : ∃ p : KoszulPair,
            (if p.1.2 = k then P p.1.1 * (G p).1
             else if p.1.1 = k then -(P p.1.2 * (G p).1)
             else 0).coeff m ≠ 0 := by
          by_contra hall; push Not at hall; exact hm (Finset.sum_eq_zero (fun p _ => hall p))
        obtain ⟨p, hp⟩ := hex
        split_ifs at hp
        · rw [coeff_mul] at hp
          have hex2 : ∃ x ∈ Finset.antidiagonal m, (P p.1.1).coeff x.1 * (G p).1.coeff x.2 ≠ 0 := by
            by_contra hall; push Not at hall; exact hp (Finset.sum_eq_zero hall)
          obtain ⟨⟨d1, d2⟩, hdm, hne⟩ := hex2
          have h1 : (d1 3 + d1 4 + d1 5) % 2 = 0 := hPeven p.1.1 (left_ne_zero_of_mul hne)
          have h2 : (d2 3 + d2 4 + d2 5) % 2 = 1 := (G p).2.2 (right_ne_zero_of_mul hne)
          rw [← Finset.mem_antidiagonal.mp hdm]
          simp only [Finsupp.add_apply]; omega
        · rw [coeff_neg', neg_ne_zero, coeff_mul] at hp
          have hex2 : ∃ x ∈ Finset.antidiagonal m, (P p.1.2).coeff x.1 * (G p).1.coeff x.2 ≠ 0 := by
            by_contra hall; push Not at hall; exact hp (Finset.sum_eq_zero hall)
          obtain ⟨⟨d1, d2⟩, hdm, hne⟩ := hex2
          have h1 : (d1 3 + d1 4 + d1 5) % 2 = 0 := hPeven p.1.2 (left_ne_zero_of_mul hne)
          have h2 : (d2 3 + d2 4 + d2 5) % 2 = 1 := (G p).2.2 (right_ne_zero_of_mul hne)
          rw [← Finset.mem_antidiagonal.mp hdm]
          simp only [Finsupp.add_apply]; omega
        · exact absurd rfl hp⟩⟩
  map_add' _ _ := by
    ext k m
    simp only [Pi.add_apply, Submodule.coe_add, coeff_add', coeff_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    split_ifs <;> simp [mul_add, add_comm]
  map_smul' r G := by
    ext k m
    simp only [Pi.smul_apply, Submodule.coe_smul, coeff_smul', coeff_sum, Finset.mul_sum,
      RingHom.id_apply]
    apply Finset.sum_congr rfl; intro p _
    split_ifs
    · rw [smul_eq_C_mul, mul_left_comm, coeff_C_mul]
    · rw [smul_eq_C_mul, mul_left_comm, coeff_neg', coeff_neg', coeff_C_mul, mul_neg]
    · simp

theorem quadricIdealMap_comp_koszulMap {R : Type*} [CommRing R]
    (P : Fin 6 → MvPolynomial (Fin 6) R)
    (hPdeg : ∀ k, (P k).IsHomogeneous 2) (hPeven : ∀ k, IsYEven (P k))
    (G : KoszulPair → YOddSubmodule R 2) :
    quadricIdealMap P hPdeg hPeven (koszulMap P hPdeg hPeven G) = 0 := by
  apply Subtype.ext
  change ∑ k : Fin 6, P k * ∑ p : KoszulPair,
      (if p.1.2 = k then P p.1.1 * (G p).1
       else if p.1.1 = k then -(P p.1.2 * (G p).1) else 0) = 0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro p _
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  have hpair : ∀ k : Fin 6,
      P k * (if p.1.2 = k then P p.1.1 * (G p).1
        else if p.1.1 = k then -(P p.1.2 * (G p).1) else 0) =
      (if k = p.1.2 then P p.1.2 * (P p.1.1 * (G p).1) else 0) +
      (if k = p.1.1 then P p.1.1 * (-(P p.1.2 * (G p).1)) else 0) := by
    intro k
    by_cases h2 : k = p.1.2
    · subst h2; simp [Ne.symm hne]
    · by_cases h1 : k = p.1.1
      · subst h1; simp [hne, Ne.symm hne]
      · simp [Ne.symm h2, Ne.symm h1, h2, h1]
  simp_rw [hpair, Finset.sum_add_distrib]
  simp
  ring

private def Q5 (k : Fin 6) : MvPolynomial (Fin 6) (ZMod 5) :=
  C (qDen k : ZMod 5) * X k ^ 2

private theorem qDen_mod5_ne_zero (k : Fin 6) : (qDen k : ZMod 5) ≠ 0 := by
  fin_cases k <;> decide

private theorem Q5_isHomogeneous (k : Fin 6) : (Q5 k).IsHomogeneous 2 := by
  simpa [Q5] using (isHomogeneous_C (Fin 6) (qDen k : ZMod 5)).mul ((isHomogeneous_X _ k).pow 2)

private theorem Q5_isYEven (k : Fin 6) : IsYEven (Q5 k) := by
  intro m hm
  have hmon : Q5 k = monomial (Finsupp.single k 2) (qDen k : ZMod 5) := by
    rw [Q5, X_pow_eq_monomial, C_mul_monomial, mul_one]
  rw [hmon, coeff_monomial] at hm
  by_cases h : Finsupp.single k 2 = m
  · rw [← h]; fin_cases k <;> simp
  · simp [h] at hm

private theorem coeff_Q5_mul (k : Fin 6) (P : MvPolynomial (Fin 6) (ZMod 5)) (m : Fin 6 →₀ ℕ) :
    (Q5 k * P).coeff m =
      if 2 ≤ m k then (qDen k : ZMod 5) * P.coeff (m - Finsupp.single k 2) else 0 := by
  have hmon : Q5 k = monomial (Finsupp.single k 2) (qDen k : ZMod 5) := by
    rw [Q5, X_pow_eq_monomial, C_mul_monomial, mul_one]
  rw [hmon, coeff_monomial_mul']
  have hle : Finsupp.single k 2 ≤ m ↔ 2 ≤ m k := Finsupp.single_le_iff
  by_cases h : 2 ≤ m k
  · simp [hle.mpr h, h]
  · simp [mt hle.mp h, h]

private theorem yOdd2_le_one {m : Fin 6 →₀ ℕ}
    (hd : (Finsupp.weight 1) m = 2) (hodd : (m 3 + m 4 + m 5) % 2 = 1) (r : Fin 6) :
    m r ≤ 1 := by
  have hsum : ∑ i : Fin 6, m i = 2 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd
  rw [Fin.sum_univ_six] at hsum
  fin_cases r <;> dsimp <;> omega

private theorem koszulMap_Q5_injective :
    Function.Injective (koszulMap Q5 Q5_isHomogeneous Q5_isYEven) := by
  rw [injective_iff_map_eq_zero]
  intro G hG
  ext p m
  by_cases hm : (Finsupp.weight 1) m = 2 ∧ (m 3 + m 4 + m 5) % 2 = 1
  · have hk := congrArg (fun f => (f p.1.2).1.coeff (m + Finsupp.single p.1.1 2)) hG
    simp only [koszulMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, ZeroMemClass.coe_zero,
      coeff_zero', coeff_sum] at hk
    rw [Finset.sum_eq_single p] at hk
    · simp only [↓reduceIte, coeff_Q5_mul, Finsupp.add_apply, Finsupp.single_eq_same,
        le_add_iff_nonneg_left, zero_le, add_tsub_cancel_right] at hk
      exact (mul_eq_zero.mp hk).resolve_left (qDen_mod5_ne_zero p.1.1)
    · intro q _ hqp
      split_ifs with hq2 hq1
      · rw [coeff_Q5_mul]
        split_ifs with hge
        · have hne : q.1.1 ≠ p.1.1 := fun heq => hqp (Subtype.ext (Prod.ext heq hq2))
          have hle1 : m q.1.1 ≤ 1 := yOdd2_le_one hm.1 hm.2 q.1.1
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne] at hge
          omega
        · rfl
      · rw [coeff_neg', coeff_Q5_mul]
        split_ifs with hge
        · have hne : q.1.2 ≠ p.1.1 := by
            intro heq
            have h1 : q.1.1 < q.1.2 := q.2
            rw [hq1, heq] at h1
            exact lt_asymm h1 p.2
          have hle1 : m q.1.2 ≤ 1 := yOdd2_le_one hm.1 hm.2 q.1.2
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne] at hge
          omega
        · simp
      · simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  · by_contra hne
    exact hm ⟨(G p).2.1 hne, (G p).2.2 hne⟩

/-- **Mod-5 Koszul exactness**: `ker (quadricIdealMap Q5) = range (koszulMap Q5)`. -/
private theorem ker_quadricIdealMap_Q5 :
    LinearMap.ker (quadricIdealMap Q5 Q5_isHomogeneous Q5_isYEven) =
      LinearMap.range (koszulMap Q5 Q5_isHomogeneous Q5_isYEven) := by
  apply le_antisymm
  · intro H hH
    rw [LinearMap.mem_ker] at hH
    let Gfun : KoszulPair → YOddSubmodule (ZMod 5) 2 := fun p =>
      (yOddEquiv (ZMod 5) 2).symm (fun m =>
        (qDen p.1.1 : ZMod 5)⁻¹ * (H p.1.2).1.coeff (m.1 + Finsupp.single p.1.1 2))
    refine ⟨Gfun, ?_⟩
    ext k m
    by_cases hm4 : m ∈ oddMonoms 4
    · have hm4' := mem_oddMonoms.mp hm4
      let d : Fin 6 →₀ ℕ := m + Finsupp.single k 2
      have hd6 : (Finsupp.weight 1) d = 6 := by
        simp [d, map_add, hm4'.1, Finsupp.weight_apply, Finsupp.sum_single_index]
      have hdodd : (d 3 + d 4 + d 5) % 2 = 1 := by
        have h2 : (Finsupp.single k 2 3 + Finsupp.single k 2 4 + Finsupp.single k 2 5) % 2 = 0 := by
          fin_cases k <;> simp
        simp only [d, Finsupp.add_apply]; omega
      have hsum0 := congrArg (fun p : YOddSubmodule (ZMod 5) 6 => p.1.coeff d) hH
      simp only [quadricIdealMap, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero,
        coeff_zero', coeff_sum, coeff_Q5_mul] at hsum0
      simp only [koszulMap, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum]
      by_cases hex : ∃ j : Fin 6, j ≠ k ∧ 2 ≤ m j
      · obtain ⟨j, hjk, hmj⟩ := hex
        have huniq : ∀ r : Fin 6, r ≠ k → 2 ≤ d r → r = j := by
          intro r hrk hdr
          by_contra hrj
          exact at_most_two_ge_two_of_yOdd6 hd6 hdodd hjk (Ne.symm hrj) hrk.symm
            (by simp [d]; omega) (by simp [d]) hdr
        have hdj : 2 ≤ d j := by simp [d]; omega
        have hdk : 2 ≤ d k := by simp [d]
        have h2term :
            (qDen k : ZMod 5) * (H k).1.coeff m +
              (qDen j : ZMod 5) * (H j).1.coeff (d - Finsupp.single j 2) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum0
          simp only [hdk, ↓reduceIte, show d - Finsupp.single k 2 = m from add_tsub_cancel_right _ _] at hsum0
          rw [Finset.sum_eq_single j] at hsum0
          · simpa [hdj] using hsum0
          · intro r hr hrj
            have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
            have hnot : ¬ 2 ≤ d r := fun hdr => hrj (huniq r hrk hdr)
            simp [hnot]
          · intro hjmem
            exact absurd (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) hjmem
        let q : Fin 6 →₀ ℕ := m - Finsupp.single j 2
        have hqm_eq : q + Finsupp.single j 2 = m :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmj)
        have hq2 : q ∈ oddMonoms 2 := by
          rw [mem_oddMonoms]
          have hdegq : (Finsupp.weight 1) q = 2 := by
            have hw := congrArg (Finsupp.weight (1 : Fin 6 → ℕ)) hqm_eq
            rw [map_add, hm4'.1, weight_one_single] at hw
            omega
          have hoddq : (q 3 + q 4 + q 5) % 2 = 1 := by
            have h3 := congrArg (fun f => f 3) hqm_eq
            have h4 := congrArg (fun f => f 4) hqm_eq
            have h5 := congrArg (fun f => f 5) hqm_eq
            simp only [Finsupp.add_apply] at h3 h4 h5
            have h2 : (Finsupp.single j 2 3 + Finsupp.single j 2 4 + Finsupp.single j 2 5) % 2 = 0 := by
              fin_cases j <;> simp
            omega
          exact ⟨hdegq, hoddq⟩
        have hdj_eq : d - Finsupp.single j 2 = q + Finsupp.single k 2 := by
          ext r
          simp only [d, q, Finsupp.tsub_apply, Finsupp.add_apply]
          by_cases hrj : r = j
          · subst hrj
            simp [Finsupp.single_eq_of_ne hjk]
          · simp [Finsupp.single_eq_of_ne hrj]
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · let p0 : KoszulPair := ⟨(j, k), hlt⟩
          rw [Finset.sum_eq_single p0]
          · simp only [p0, ↓reduceIte, coeff_Q5_mul, hmj, show m - Finsupp.single j 2 = q from rfl,
              Gfun, coeff_yOddEquiv_symm, hq2, ↓reduceDIte, hqm_eq]
            rw [← mul_assoc, mul_inv_cancel₀ (qDen_mod5_ne_zero j), one_mul]
          · intro p _ hpp0
            split_ifs with hp2 hp1
            · rw [coeff_Q5_mul]
              split_ifs with hge
              · have heqj := huniq p.1.1 (ne_of_lt (hp2 ▸ p.2)) (by simp [d]; omega)
                exact absurd (Subtype.ext (Prod.ext heqj hp2)) hpp0
              · rfl
            · rw [coeff_neg', coeff_Q5_mul]
              split_ifs with hge
              · have heqj := huniq p.1.2 (ne_of_gt (hp1 ▸ p.2)) (by simp [d]; omega)
                exact absurd (hp1 ▸ heqj ▸ p.2) (lt_asymm hlt)
              · simp
            · simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · let p0 : KoszulPair := ⟨(k, j), hgt⟩
          rw [Finset.sum_eq_single p0]
          · simp only [p0, ne_of_gt hgt, ↓reduceIte, coeff_neg', coeff_Q5_mul, hmj,
              show m - Finsupp.single j 2 = q from rfl, Gfun, coeff_yOddEquiv_symm,
              hq2, ↓reduceDIte, ← hdj_eq]
            have h1 : (qDen k : ZMod 5) * (H k).1.coeff m =
                -((qDen j : ZMod 5) * (H j).1.coeff (d - Finsupp.single j 2)) :=
              eq_neg_of_add_eq_zero_left h2term
            have hsolve : (H k).1.coeff m =
                -((qDen k : ZMod 5)⁻¹ * ((qDen j : ZMod 5) *
                  (H j).1.coeff (d - Finsupp.single j 2))) := by
              calc
                (H k).1.coeff m = (qDen k : ZMod 5)⁻¹ * ((qDen k : ZMod 5) * (H k).1.coeff m) := by
                  rw [← mul_assoc, inv_mul_cancel₀ (qDen_mod5_ne_zero k), one_mul]
                _ = _ := by rw [h1]; ring
            rw [hsolve]; ring
          · intro p _ hpp0
            split_ifs with hp2 hp1
            · rw [coeff_Q5_mul]
              split_ifs with hge
              · have heqj := huniq p.1.1 (ne_of_lt (hp2 ▸ p.2)) (by simp [d]; omega)
                exact absurd (hp2 ▸ heqj ▸ p.2) (lt_asymm hgt)
              · rfl
            · rw [coeff_neg', coeff_Q5_mul]
              split_ifs with hge
              · have heqj := huniq p.1.2 (ne_of_gt (hp1 ▸ p.2)) (by simp [d]; omega)
                exact absurd (Subtype.ext (Prod.ext hp1 heqj)) hpp0
              · simp
            · simp
          · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hex
        have hLHS0 :
            ∑ p : KoszulPair,
              (if p.1.2 = k then Q5 p.1.1 * (Gfun p).1
               else if p.1.1 = k then -(Q5 p.1.2 * (Gfun p).1) else 0).coeff m = 0 := by
          refine Finset.sum_eq_zero ?_
          intro p _
          split_ifs with hp2 hp1
          · have hlt2 := hex p.1.1 (ne_of_lt (hp2 ▸ p.2))
            rw [coeff_Q5_mul]; simp [show ¬ 2 ≤ m p.1.1 by omega]
          · have hlt2 := hex p.1.2 (ne_of_gt (hp1 ▸ p.2))
            rw [coeff_neg', coeff_Q5_mul]; simp [show ¬ 2 ≤ m p.1.2 by omega]
          · simp
        have hRHS0 : (H k).1.coeff m = 0 := by
          rw [Finset.sum_eq_single k] at hsum0
          · simp only [show 2 ≤ d k by simp [d], ↓reduceIte,
              show d - Finsupp.single k 2 = m from add_tsub_cancel_right _ _] at hsum0
            exact (mul_eq_zero.mp hsum0).resolve_left (qDen_mod5_ne_zero k)
          · intro r _ hrk
            have hlt2 := hex r hrk
            have hnot : ¬ 2 ≤ d r := by simp [d, Finsupp.single_eq_of_ne hrk]; omega
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS0, hRHS0]
    · have hL0 : (koszulMap Q5 Q5_isHomogeneous Q5_isYEven Gfun k).1.coeff m = 0 := by
        by_contra hne
        exact hm4 (mem_oddMonoms.mpr
          ⟨(koszulMap Q5 Q5_isHomogeneous Q5_isYEven Gfun k).2.1 hne,
           (koszulMap Q5 Q5_isHomogeneous Q5_isYEven Gfun k).2.2 hne⟩)
      have hR0 : (H k).1.coeff m = 0 := by
        by_contra hne
        exact hm4 (mem_oddMonoms.mpr ⟨(H k).2.1 hne, (H k).2.2 hne⟩)
      rw [hL0, hR0]
  · rintro H ⟨G, rfl⟩
    exact quadricIdealMap_comp_koszulMap Q5 Q5_isHomogeneous Q5_isYEven G

private def pivotIdx (m : Fin 6 →₀ ℕ) : Fin 6 :=
  if h : ∃ k : Fin 6, 2 ≤ m k then Classical.choose h else 0

private theorem pivotIdx_spec {m : Fin 6 →₀ ℕ} (hm : m ∈ oddMonoms 6)
    (hne : m ≠ monom6 1 1 1 1 1 1) : 2 ≤ m (pivotIdx m) := by
  have hex : ∃ k : Fin 6, 2 ≤ m k := by
    by_contra hall
    push Not at hall
    have hsum : ∑ i : Fin 6, m i = 6 := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using (mem_oddMonoms.mp hm).1
    apply hne
    ext i
    have hle : ∀ j : Fin 6, m j ≤ 1 := fun j => Nat.lt_succ_iff.mp (hall j)
    have h1 : m i = 1 := by
      rw [Fin.sum_univ_six] at hsum
      have h0 := hle 0; have h1' := hle 1; have h2 := hle 2
      have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
      fin_cases i <;> dsimp <;> omega
    rw [h1]
    fin_cases i <;> simp
  simp only [pivotIdx, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private theorem mem_range_quadricIdealMap_Q5_iff (P : YOddSubmodule (ZMod 5) 6) :
    P ∈ LinearMap.range (quadricIdealMap Q5 Q5_isHomogeneous Q5_isYEven) ↔
      P.1.coeff (monom6 1 1 1 1 1 1) = 0 := by
  constructor
  · rintro ⟨H, rfl⟩
    simp only [quadricIdealMap, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_Q5_mul]
    refine Finset.sum_eq_zero ?_
    intro k _
    fin_cases k <;> simp
  · intro hsoc
    let Hfun : Fin 6 → YOddSubmodule (ZMod 5) 4 := fun k =>
      (yOddEquiv (ZMod 5) 4).symm (fun q =>
        if pivotIdx (q.1 + Finsupp.single k 2) = k then
          (qDen k : ZMod 5)⁻¹ * P.1.coeff (q.1 + Finsupp.single k 2)
        else 0)
    refine ⟨Hfun, ?_⟩
    apply Subtype.ext
    ext m
    by_cases hm6 : m ∈ oddMonoms 6
    · by_cases hsocm : m = monom6 1 1 1 1 1 1
      · subst hsocm
        rw [hsoc]
        simp only [quadricIdealMap, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_Q5_mul]
        refine Finset.sum_eq_zero ?_
        intro k _
        fin_cases k <;> simp
      · let k0 : Fin 6 := pivotIdx m
        let q0 : Fin 6 →₀ ℕ := m - Finsupp.single k0 2
        have hk0_ge : 2 ≤ m k0 := pivotIdx_spec hm6 hsocm
        have hsub : q0 + Finsupp.single k0 2 = m :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hk0_ge)
        have hq4 : q0 ∈ oddMonoms 4 := by
          rw [mem_oddMonoms]
          have hm6' := mem_oddMonoms.mp hm6
          have hdeg : (Finsupp.weight 1) q0 = 4 := by
            have hw := congrArg (Finsupp.weight (1 : Fin 6 → ℕ)) hsub
            rw [map_add, hm6'.1, weight_one_single] at hw
            omega
          have hodd : (q0 3 + q0 4 + q0 5) % 2 = 1 := by
            have h3 := congrArg (fun f => f 3) hsub
            have h4 := congrArg (fun f => f 4) hsub
            have h5 := congrArg (fun f => f 5) hsub
            simp only [Finsupp.add_apply] at h3 h4 h5
            have h2 := yParity_single_two k0
            omega
          exact ⟨hdeg, hodd⟩
        simp only [quadricIdealMap, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_Q5_mul]
        rw [Finset.sum_eq_single k0]
        · simp only [hk0_ge, ↓reduceIte, Hfun, coeff_yOddEquiv_symm,
            show m - Finsupp.single k0 2 = q0 from rfl, hq4, ↓reduceDIte, hsub, k0]
          rw [← mul_assoc, mul_inv_cancel₀ (qDen_mod5_ne_zero k0), one_mul]
        · intro k _ hkk0
          split_ifs with hge
          · have hsubk : (m - Finsupp.single k 2) + Finsupp.single k 2 = m :=
              tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hge)
            simp only [Hfun, coeff_yOddEquiv_symm]
            split_ifs with hqk hpiv
            · rw [hsubk] at hpiv
              exact absurd hpiv.symm hkk0
            · simp
            · simp
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
    · have hL0 : (quadricIdealMap Q5 Q5_isHomogeneous Q5_isYEven Hfun).1.coeff m = 0 := by
        by_contra hne
        exact hm6 (mem_oddMonoms.mpr
          ⟨(quadricIdealMap Q5 Q5_isHomogeneous Q5_isYEven Hfun).2.1 hne,
           (quadricIdealMap Q5 Q5_isHomogeneous Q5_isYEven Hfun).2.2 hne⟩)
      have hR0 : P.1.coeff m = 0 := by
        by_contra hne
        exact hm6 (mem_oddMonoms.mpr ⟨P.2.1 hne, P.2.2 hne⟩)
      rw [hL0, hR0]

/-- Purely conceptual cardinality identity `6 * |oddMonoms 4| = 15 * |oddMonoms 2| + |oddMonoms 6| - 1`,
derived from mod-5 Koszul exactness without enumerating monomials. -/
private theorem card_oddMonoms_identity :
    6 * (oddMonoms 4).card =
      Fintype.card KoszulPair * (oddMonoms 2).card + (oddMonoms 6).card - 1 := by
  have : FiniteDimensional (ZMod 5) (YOddSubmodule (ZMod 5) 2) :=
    (yOddEquiv (ZMod 5) 2).symm.finiteDimensional
  have : FiniteDimensional (ZMod 5) (YOddSubmodule (ZMod 5) 4) :=
    (yOddEquiv (ZMod 5) 4).symm.finiteDimensional
  have : FiniteDimensional (ZMod 5) (YOddSubmodule (ZMod 5) 6) :=
    (yOddEquiv (ZMod 5) 6).symm.finiteDimensional
  let f := quadricIdealMap Q5 Q5_isHomogeneous Q5_isYEven
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hker : Module.finrank (ZMod 5) (LinearMap.ker f) =
      Fintype.card KoszulPair * (oddMonoms 2).card := by
    rw [ker_quadricIdealMap_Q5, LinearMap.finrank_range_of_inj koszulMap_Q5_injective,
      Module.finrank_pi_fintype]
    simp only [(yOddEquiv (ZMod 5) 2).finrank_eq, Module.finrank_pi, Fintype.card_coe,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hdom : Module.finrank (ZMod 5) (Fin 6 → YOddSubmodule (ZMod 5) 4) =
      6 * (oddMonoms 4).card := by
    rw [Module.finrank_pi_fintype]
    simp only [(yOddEquiv (ZMod 5) 4).finrank_eq, Module.finrank_pi, Fintype.card_coe,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcod : Module.finrank (ZMod 5) (YOddSubmodule (ZMod 5) 6) = (oddMonoms 6).card := by
    rw [(yOddEquiv (ZMod 5) 6).finrank_eq, Module.finrank_pi, Fintype.card_coe]
  let evSoc : YOddSubmodule (ZMod 5) 6 →ₗ[ZMod 5] ZMod 5 :=
    { toFun := fun P => P.1.coeff (monom6 1 1 1 1 1 1)
      map_add' := fun _ _ => coeff_add' _ _ _
      map_smul' := fun _ _ => coeff_smul' _ _ _ }
  have hrng_eq : LinearMap.range f = LinearMap.ker evSoc := by
    ext P; exact mem_range_quadricIdealMap_Q5_iff P
  have hsoc_mem : monom6 1 1 1 1 1 1 ∈ oddMonoms 6 := by
    rw [mem_oddMonoms]
    constructor
    · simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_six]
    · simp
  have hev_surj : Function.Surjective evSoc := by
    intro r
    refine ⟨(yOddEquiv (ZMod 5) 6).symm (fun m => if m.1 = monom6 1 1 1 1 1 1 then r else 0), ?_⟩
    simp [evSoc, coeff_yOddEquiv_symm, hsoc_mem]
  have hrk_ev := LinearMap.finrank_range_add_finrank_ker evSoc
  have hrng_ev : Module.finrank (ZMod 5) (LinearMap.range evSoc) = 1 := by
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_self]
  have hrng_f : Module.finrank (ZMod 5) (LinearMap.range f) + 1 = (oddMonoms 6).card := by
    rw [hrng_eq]; rw [hrng_ev, hcod] at hrk_ev; omega
  rw [hker, hdom] at hrk
  omega

theorem Q_isYEven (k : Fin 6) : IsYEven (Q k) := by
  intro m hm
  have htau := congrArg (fun p => p.coeff m) (Q_tau_even k)
  have hsign : (signChange tau (Q k)).coeff m = (Q k).coeff m * (-1 : ℂ) ^ (m 3 + m 4 + m 5) := by
    rw [(Q k).as_sum, map_sum, coeff_sum]
    rw [Finset.sum_eq_single m]
    · simp [signChange_tau_monomial]
    · intro d _ hdm; simp [signChange_tau_monomial, coeff_monomial, hdm]
    · intro hnot; exact absurd (mem_support_iff.mpr hm) hnot
  rw [hsign] at htau
  have hpow : (-1 : ℂ) ^ (m 3 + m 4 + m 5) = 1 := by
    have h1 : (Q k).coeff m * ((-1 : ℂ) ^ (m 3 + m 4 + m 5) - 1) = 0 := by linear_combination htau
    have h2 := (mul_eq_zero.mp h1).resolve_left hm
    linear_combination h2
  rcases Nat.mod_two_eq_zero_or_one (m 3 + m 4 + m 5) with hev | hodd
  · exact hev
  · exfalso
    have hneg : (-1 : ℂ) ^ (m 3 + m 4 + m 5) = -1 := by
      rw [← Nat.div_add_mod (m 3 + m 4 + m 5) 2, hodd, pow_add, pow_mul]; norm_num
    rw [hneg] at hpow; norm_num at hpow

theorem Q_int_isHomogeneous (k : Fin 6) : (Q_int k).IsHomogeneous 2 := by
  have hquad : ∀ a b c d e : Fin 6, ∀ r s : ℤ,
      (C r * X a ^ 2 + C s * (X b * X c + X d * X e) : MvPolynomial (Fin 6) ℤ).IsHomogeneous 2 := by
    intro a b c d e r s
    have h1 : (C r * X a ^ 2 : MvPolynomial (Fin 6) ℤ).IsHomogeneous 2 := by
      simpa using (isHomogeneous_C (Fin 6) r).mul ((isHomogeneous_X ℤ a).pow 2)
    have h2 : (X b * X c : MvPolynomial (Fin 6) ℤ).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℤ b).mul (isHomogeneous_X ℤ c)
    have h3 : (X d * X e : MvPolynomial (Fin 6) ℤ).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℤ d).mul (isHomogeneous_X ℤ e)
    have h4 : (C s * (X b * X c + X d * X e) : MvPolynomial (Fin 6) ℤ).IsHomogeneous 2 := by
      simpa using (isHomogeneous_C (Fin 6) s).mul (h2.add h3)
    exact h1.add h4
  fin_cases k <;> exact hquad _ _ _ _ _ _ _

theorem Q_int_isYEven (k : Fin 6) : IsYEven (Q_int k) := by
  intro m hm
  have hmap : (MvPolynomial.map (algebraMap ℚ ℂ) (MvPolynomial.map (Int.castRingHom ℚ) (Q_int k))).coeff m ≠ 0 := by
    rw [coeff_map, coeff_map]
    simp only [Int.coe_castRingHom, map_intCast]
    exact_mod_cast hm
  rw [map_Q_int_rat, map_mul, map_C, map_Q_rat, coeff_C_mul] at hmap
  exact Q_isYEven k (right_ne_zero_of_mul hmap)

theorem Q_rat_isHomogeneous (k : Fin 6) : (Q_rat k).IsHomogeneous 2 := by
  unfold Q_rat
  simpa using (isHomogeneous_C (Fin 6) ((qDen k : ℚ)⁻¹)).mul
    ((Q_int_isHomogeneous k).map (Int.castRingHom ℚ))

theorem Q_rat_isYEven (k : Fin 6) : IsYEven (Q_rat k) := by
  intro m hm
  have hmap : (MvPolynomial.map (algebraMap ℚ ℂ) (Q_rat k)).coeff m ≠ 0 := by
    rw [coeff_map]; simpa using hm
  rw [map_Q_rat] at hmap
  exact Q_isYEven k hmap

private theorem koszulMap_Q_injective :
    Function.Injective (koszulMap Q Q_isHomogeneous Q_isYEven) := by
  rw [injective_iff_map_eq_zero]
  intro G hG
  by_contra hne
  have hex : ∃ p m, (G p).1.coeff m ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (by funext p; apply Subtype.ext; ext m; exact hall p m)
  obtain ⟨p0, m0, hm0⟩ := hex
  obtain ⟨φ, hφ⟩ := exists_ratLinear_ne_zero hm0
  let Grat : KoszulPair → MvPolynomial (Fin 6) ℚ := fun p => mapRatLin φ (G p).1
  have hGrat_zero : ∀ k : Fin 6,
      ∑ p : KoszulPair,
        (if p.1.2 = k then Q_rat p.1.1 * Grat p
         else if p.1.1 = k then -(Q_rat p.1.2 * Grat p) else 0) = 0 := by
    intro k
    have hk := congrArg (fun f => mapRatLin φ (f k).1) hG
    simp only [koszulMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, ZeroMemClass.coe_zero] at hk
    have h0 : mapRatLin φ 0 = 0 := by ext m; simp [coeff_mapRatLin]
    rw [h0, mapRatLin_sum] at hk
    refine Eq.trans ?_ hk
    apply Finset.sum_congr rfl
    intro p _
    split_ifs
    · rw [mul_comm (Q_rat p.1.1), ← map_Q_rat, mul_comm (MvPolynomial.map (algebraMap ℚ ℂ) _),
        mapRatLin_mul_rat]
    · have hneg : mapRatLin φ (-(Q p.1.2 * (G p).1)) = -(Q_rat p.1.2 * Grat p) := by
        ext m
        have h1 : mapRatLin φ (Q p.1.2 * (G p).1) = Q_rat p.1.2 * Grat p := by
          rw [← map_Q_rat, mul_comm (MvPolynomial.map (algebraMap ℚ ℂ) _), mapRatLin_mul_rat,
            mul_comm]
        rw [← h1]; simp [coeff_mapRatLin]
      exact hneg.symm
    · exact h0.symm
  let ratCoeff : KoszulPair × oddMonoms 2 → ℚ := fun x => (Grat x.1).coeff x.2.1
  obtain ⟨N, g, hNpos, hg⟩ := exists_pos_nat_clear_den ratCoeff
  let Gz : KoszulPair → YOddSubmodule ℤ 2 := fun p =>
    (yOddEquiv ℤ 2).symm (fun m => qScale p.1.1 * qScale p.1.2 * g (p, m))
  have hGz_rat : ∀ p, MvPolynomial.map (Int.castRingHom ℚ) (Gz p).1 =
      C ((qScale p.1.1 : ℚ) * (qScale p.1.2 : ℚ) * (N : ℚ)) * Grat p := by
    intro p
    ext m
    rw [coeff_map, coeff_C_mul]
    simp only [Gz, coeff_yOddEquiv_symm]
    by_cases hm : m ∈ oddMonoms 2
    · simp only [hm, ↓reduceDIte, Int.coe_castRingHom, Int.cast_mul]
      rw [← hg (p, ⟨m, hm⟩)]; ring
    · simp only [hm, ↓reduceDIte, map_zero]
      have hg0 : (Grat p).coeff m = 0 := by
        by_contra hc; rw [coeff_mapRatLin] at hc
        exact hm (mem_oddMonoms.mpr ⟨(G p).2.1 (fun h0 => hc (by rw [h0, map_zero])),
          (G p).2.2 (fun h0 => hc (by rw [h0, map_zero]))⟩)
      rw [hg0, mul_zero]
  have hGz_zero : koszulMap Q_int Q_int_isHomogeneous Q_int_isYEven Gz = 0 := by
    funext k
    apply Subtype.ext
    change (∑ p : KoszulPair,
        (if p.1.2 = k then Q_int p.1.1 * (Gz p).1
         else if p.1.1 = k then -(Q_int p.1.2 * (Gz p).1) else 0)) = 0
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_zero, map_sum]
    have hscaled := congrArg (fun x => C ((N : ℚ) * (M_prod : ℚ) * (qScale k : ℚ)) * x)
      (hGrat_zero k)
    rw [mul_zero] at hscaled
    rw [← hscaled, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs with hp2 hp1
    · subst hp2
      rw [map_mul, map_Q_int_rat, hGz_rat]
      have hq1 : (qDen p.1.1 : ℚ) * (qScale p.1.1 : ℚ) = (M_prod : ℚ) := by
        have h' : (qScale p.1.1 : ℚ) * (qDen p.1.1 : ℚ) = (M_prod : ℚ) := by
          exact_mod_cast qScale_mul_qDen p.1.1
        linarith
      calc
        C (qDen p.1.1 : ℚ) * Q_rat p.1.1 *
            (C ((qScale p.1.1 : ℚ) * (qScale p.1.2 : ℚ) * (N : ℚ)) * Grat p)
          = C ((N : ℚ) * ((qDen p.1.1 : ℚ) * (qScale p.1.1 : ℚ)) * (qScale p.1.2 : ℚ)) *
              (Q_rat p.1.1 * Grat p) := by simp only [map_mul]; ring
        _ = C ((N : ℚ) * (M_prod : ℚ) * (qScale p.1.2 : ℚ)) * (Q_rat p.1.1 * Grat p) := by rw [hq1]
    · subst hp1
      rw [map_neg, map_mul, map_Q_int_rat, hGz_rat]
      have hq2 : (qDen p.1.2 : ℚ) * (qScale p.1.2 : ℚ) = (M_prod : ℚ) := by
        have h' : (qScale p.1.2 : ℚ) * (qDen p.1.2 : ℚ) = (M_prod : ℚ) := by
          exact_mod_cast qScale_mul_qDen p.1.2
        linarith
      calc
        -(C (qDen p.1.2 : ℚ) * Q_rat p.1.2 *
            (C ((qScale p.1.1 : ℚ) * (qScale p.1.2 : ℚ) * (N : ℚ)) * Grat p))
          = C ((N : ℚ) * ((qDen p.1.2 : ℚ) * (qScale p.1.2 : ℚ)) * (qScale p.1.1 : ℚ)) *
              -(Q_rat p.1.2 * Grat p) := by simp only [map_mul]; ring
        _ = C ((N : ℚ) * (M_prod : ℚ) * (qScale p.1.1 : ℚ)) * -(Q_rat p.1.2 * Grat p) := by rw [hq2]
    · simp
  have hGz_eq_zero : ∀ n : ℕ, ∀ (H : KoszulPair → YOddSubmodule ℤ 2),
      (∑ p : KoszulPair, ∑ m ∈ oddMonoms 2, ((H p).1.coeff m).natAbs) = n →
      koszulMap Q_int Q_int_isHomogeneous Q_int_isYEven H = 0 →
      H = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hn hH0
      by_cases hzero : H = 0
      · exact hzero
      · have hpos : 0 < ∑ p : KoszulPair, ∑ m ∈ oddMonoms 2, ((H p).1.coeff m).natAbs := by
          by_contra hle
          have h0 : ∑ p : KoszulPair, ∑ m ∈ oddMonoms 2, ((H p).1.coeff m).natAbs = 0 := by omega
          apply hzero
          ext p m
          by_cases hm : m ∈ oddMonoms 2
          · exact Int.natAbs_eq_zero.mp
              (Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp h0 p (Finset.mem_univ p)) m hm)
          · by_contra hcne; exact hm (mem_oddMonoms.mpr ⟨(H p).2.1 hcne, (H p).2.2 hcne⟩)
        let H5 : KoszulPair → YOddSubmodule (ZMod 5) 2 := fun p =>
          ⟨MvPolynomial.map (Int.castRingHom (ZMod 5)) (H p).1,
           ⟨(H p).2.1.map _, fun m hm => by
              rw [coeff_map] at hm
              exact (H p).2.2 (fun h0 => hm (by rw [h0, map_zero]))⟩⟩
        have hH5_zero : koszulMap Q5 Q5_isHomogeneous Q5_isYEven H5 = 0 := by
          funext k
          apply Subtype.ext
          have hk := congrArg (fun f => MvPolynomial.map (Int.castRingHom (ZMod 5)) (f k).1) hH0
          simp only [koszulMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
            ZeroMemClass.coe_zero, map_zero, map_sum] at hk
          change (∑ p : KoszulPair,
            (if p.1.2 = k then Q5 p.1.1 * (H5 p).1
             else if p.1.1 = k then -(Q5 p.1.2 * (H5 p).1) else 0)) = 0
          refine Eq.trans ?_ hk
          apply Finset.sum_congr rfl
          intro p _
          split_ifs
          · rw [map_mul, Q_int_mod5]; rfl
          · rw [map_neg, map_mul, Q_int_mod5]; rfl
          · rw [map_zero]
        have hH5_eq0 : H5 = 0 := koszulMap_Q5_injective (hH5_zero.trans (map_zero _).symm)
        have hdvd : ∀ p m, (5 : ℤ) ∣ (H p).1.coeff m := by
          intro p m
          have hc := congrArg (fun f => (f p).1.coeff m) hH5_eq0
          simp only [H5, coeff_map, Pi.zero_apply, ZeroMemClass.coe_zero, coeff_zero',
            Int.coe_castRingHom] at hc
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hc
        let H' : KoszulPair → YOddSubmodule ℤ 2 := fun p =>
          (yOddEquiv ℤ 2).symm (fun m => (H p).1.coeff m.1 / 5)
        have hH_eq : ∀ p, (H p).1 = C (5 : ℤ) * (H' p).1 := by
          intro p
          ext m
          rw [coeff_C_mul]
          simp only [H', coeff_yOddEquiv_symm]
          by_cases hm : m ∈ oddMonoms 2
          · simp only [hm, ↓reduceDIte]
            exact (Int.mul_ediv_cancel' (hdvd p m)).symm
          · simp only [hm, ↓reduceDIte, mul_zero]
            by_contra hc; exact hm (mem_oddMonoms.mpr ⟨(H p).2.1 hc, (H p).2.2 hc⟩)
        have hH'_zero : koszulMap Q_int Q_int_isHomogeneous Q_int_isYEven H' = 0 := by
          funext k
          apply Subtype.ext
          have h5ne : (C (5 : ℤ) : MvPolynomial (Fin 6) ℤ) ≠ 0 := by norm_num
          apply mul_left_cancel₀ h5ne
          rw [Pi.zero_apply, ZeroMemClass.coe_zero, mul_zero]
          have hk := congrArg (fun f => (f k).1) hH0
          simp only [koszulMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
            ZeroMemClass.coe_zero] at hk ⊢
          refine Eq.trans ?_ hk
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          split_ifs
          · rw [hH_eq p]; ring
          · rw [hH_eq p]; ring
          · simp
        have hlt : (∑ p : KoszulPair, ∑ m ∈ oddMonoms 2, ((H' p).1.coeff m).natAbs) < n := by
          rw [← hn]
          have h5sum :
              ∑ p : KoszulPair, ∑ m ∈ oddMonoms 2, ((H p).1.coeff m).natAbs =
                5 * ∑ p : KoszulPair, ∑ m ∈ oddMonoms 2, ((H' p).1.coeff m).natAbs := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _
            rw [hH_eq p, coeff_C_mul, Int.natAbs_mul]; rfl
          omega
        have hH'0 := ih _ hlt H' rfl hH'_zero
        funext p
        apply Subtype.ext
        ext m
        rw [hH_eq p, coeff_C_mul]
        have hc0 := congrArg (fun f => (f p).1.coeff m) hH'0
        simp only [Pi.zero_apply, ZeroMemClass.coe_zero, coeff_zero'] at hc0
        rw [hc0, mul_zero]; rfl
  have hGz0 := hGz_eq_zero _ Gz rfl hGz_zero
  have hm0_mem : m0 ∈ oddMonoms 2 := mem_oddMonoms.mpr ⟨(G p0).2.1 hm0, (G p0).2.2 hm0⟩
  have hc0 := congrArg (fun f => (f p0).1.coeff m0) hGz0
  simp only [Gz, coeff_yOddEquiv_symm, hm0_mem, ↓reduceDIte, Pi.zero_apply,
    ZeroMemClass.coe_zero, coeff_zero'] at hc0
  have hsc_ne : qScale p0.1.1 * qScale p0.1.2 ≠ 0 := by
    have hne1 : qScale p0.1.1 ≠ 0 := by
      have : p0.1.1 ∈ (Finset.univ : Finset (Fin 6)) := Finset.mem_univ _
      generalize p0.1.1 = k; fin_cases k <;> decide
    have hne2 : qScale p0.1.2 ≠ 0 := by
      generalize p0.1.2 = k; fin_cases k <;> decide
    exact mul_ne_zero hne1 hne2
  have hg0 : g (p0, ⟨m0, hm0_mem⟩) = 0 := (mul_eq_zero.mp hc0).resolve_left hsc_ne
  have hrat0 := hg (p0, ⟨m0, hm0_mem⟩)
  rw [hg0, Int.cast_zero] at hrat0
  have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hGr0 : (Grat p0).coeff m0 = 0 := (mul_eq_zero.mp hrat0).resolve_left hNne
  rw [coeff_mapRatLin] at hGr0
  exact hφ hGr0

private theorem delta_isYOdd : IsYOdd delta :=
  (isYOdd_iff_signChange_tau delta).mpr delta_tau_odd

private theorem A_isYOdd : IsYOdd HodgeSubmission.A :=
  (isYOdd_iff_signChange_tau HodgeSubmission.A).mpr A_tau_odd

private theorem delta_int_isHomogeneous : delta_int.IsHomogeneous 6 :=
  isHomogeneous_det_linear (jacMatrix Q_int)
    (fun i j => isHomogeneous_pderiv (Q_int_isHomogeneous i) j)

private theorem delta_int_isYOdd : IsYOdd delta_int := by
  intro m hm
  have hmap : (MvPolynomial.map (algebraMap ℚ ℂ)
      (MvPolynomial.map (Int.castRingHom ℚ) delta_int)).coeff m ≠ 0 := by
    rw [coeff_map, coeff_map]
    simp only [Int.coe_castRingHom, map_intCast]
    exact_mod_cast hm
  rw [map_delta_int_rat, map_mul, map_C, map_delta_rat, coeff_C_mul] at hmap
  exact delta_isYOdd (right_ne_zero_of_mul hmap)

/-- Basis-aligned endomorphism `T : YOdd 6 →ₗ[R] YOdd 6` sending `(1,1,1,1,1,1) ↦ dlt` and
every other `m ∈ oddMonoms 6` to `P (pivotIdx m) * X^{m - 2 e_{pivotIdx m}}`. -/
private def socleBasisEndo (R : Type*) [CommRing R]
    (P : Fin 6 → MvPolynomial (Fin 6) R) (dlt : MvPolynomial (Fin 6) R)
    (hPdeg : ∀ k, (P k).IsHomogeneous 2) (hPeven : ∀ k, IsYEven (P k))
    (hddeg : dlt.IsHomogeneous 6) (hdodd : IsYOdd dlt) :
    YOddSubmodule R 6 →ₗ[R] YOddSubmodule R 6 where
  toFun V :=
    ⟨∑ m ∈ oddMonoms 6,
      C (V.1.coeff m) *
        (if m = monom6 1 1 1 1 1 1 then dlt
         else P (pivotIdx m) * monomial (m - Finsupp.single (pivotIdx m) 2) 1),
     ⟨IsHomogeneous.sum _ _ _ (fun m hm => by
        have hC := isHomogeneous_C (Fin 6) (V.1.coeff m)
        split_ifs with hsoc
        · simpa using hC.mul hddeg
        · have hge := pivotIdx_spec hm hsoc
          have hsub : (m - Finsupp.single (pivotIdx m) 2) + Finsupp.single (pivotIdx m) 2 = m :=
            tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hge)
          have hdeg4 : (monomial (m - Finsupp.single (pivotIdx m) 2) (1 : R)).IsHomogeneous 4 := by
            intro d hd
            rw [coeff_monomial] at hd
            by_cases heq : m - Finsupp.single (pivotIdx m) 2 = d
            · rw [← heq]
              have hw := congrArg (Finsupp.weight (1 : Fin 6 → ℕ)) hsub
              rw [map_add, (mem_oddMonoms.mp hm).1, weight_one_single] at hw
              omega
            · simp [heq] at hd
          simpa using hC.mul ((hPdeg (pivotIdx m)).mul hdeg4)),
      fun d hd => by
        rw [coeff_sum] at hd
        have hex : ∃ m ∈ oddMonoms 6,
            (C (V.1.coeff m) *
              (if m = monom6 1 1 1 1 1 1 then dlt
               else P (pivotIdx m) * monomial (m - Finsupp.single (pivotIdx m) 2) 1)).coeff d ≠ 0 := by
          by_contra hall; push Not at hall; exact hd (Finset.sum_eq_zero hall)
        obtain ⟨m, hm, hmd⟩ := hex
        rw [coeff_C_mul] at hmd
        have hne := right_ne_zero_of_mul hmd
        split_ifs at hne with hsoc
        · exact hdodd hne
        · rw [coeff_mul] at hne
          have hex2 : ∃ x ∈ Finset.antidiagonal d,
              (P (pivotIdx m)).coeff x.1 *
                (monomial (m - Finsupp.single (pivotIdx m) 2) (1 : R)).coeff x.2 ≠ 0 := by
            by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
          obtain ⟨⟨d1, d2⟩, hadd, hprod⟩ := hex2
          have h1 : (d1 3 + d1 4 + d1 5) % 2 = 0 := hPeven (pivotIdx m) (left_ne_zero_of_mul hprod)
          have h2 := right_ne_zero_of_mul hprod
          rw [coeff_monomial] at h2
          have hd2 : m - Finsupp.single (pivotIdx m) 2 = d2 := by
            by_contra hne2; simp [hne2] at h2
          have hsub : d2 + Finsupp.single (pivotIdx m) 2 = m := by
            rw [← hd2]
            exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (pivotIdx_spec hm hsoc))
          have hodd_d2 : (d2 3 + d2 4 + d2 5) % 2 = 1 := by
            have h3 := congrArg (fun f => f 3) hsub
            have h4 := congrArg (fun f => f 4) hsub
            have h5 := congrArg (fun f => f 5) hsub
            simp only [Finsupp.add_apply] at h3 h4 h5
            have h2k := yParity_single_two (pivotIdx m)
            have hm_odd := (mem_oddMonoms.mp hm).2
            omega
          rw [← Finset.mem_antidiagonal.mp hadd]
          simp only [Finsupp.add_apply]; omega⟩⟩
  map_add' V₁ V₂ := Subtype.ext (by
    change ∑ m ∈ oddMonoms 6, C ((V₁.1 + V₂.1).coeff m) * _ = _
    rw [Submodule.coe_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _
    rw [coeff_add', map_add, add_mul])
  map_smul' _ _ := Subtype.ext (by simp [smul_eq_C_mul, Finset.mul_sum, mul_assoc])

private theorem socleBasisEndo_mod5_injective :
    ∀ V : YOddSubmodule (ZMod 5) 6,
      (∑ m ∈ oddMonoms 6,
        C (V.1.coeff m) *
          (if m = monom6 1 1 1 1 1 1 then C (M_prod * 64 : ZMod 5) * ∏ i : Fin 6, X i
           else Q5 (pivotIdx m) * monomial (m - Finsupp.single (pivotIdx m) 2) 1)) = 0 →
      V = 0 := by
  intro V hV
  have hprod_mon : (∏ i : Fin 6, (X i : MvPolynomial (Fin 6) (ZMod 5))) =
      monomial (monom6 1 1 1 1 1 1) 1 := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod]
    have hsupp : (monom6 1 1 1 1 1 1).support = Finset.univ := by
      ext i; fin_cases i <;> simp
    rw [hsupp]
    apply Finset.prod_congr rfl
    intro i _; fin_cases i <;> simp
  apply Subtype.ext
  ext d
  rw [ZeroMemClass.coe_zero, coeff_zero']
  by_cases hd : d ∈ oddMonoms 6
  · have hc := congrArg (fun p => p.coeff d) hV
    rw [coeff_zero', coeff_sum] at hc
    rw [Finset.sum_eq_single d] at hc
    · rw [coeff_C_mul] at hc
      split_ifs at hc with hsoc
      · subst hsoc
        rw [hprod_mon, C_mul_monomial, mul_one, coeff_monomial] at hc
        simp only [↓reduceIte] at hc
        have hne : (M_prod * 64 : ZMod 5) ≠ 0 :=
          mul_ne_zero M_prod_mod5_ne_zero (by decide)
        exact (mul_eq_zero.mp hc).resolve_right hne
      · have hge := pivotIdx_spec hd hsoc
        rw [coeff_Q5_mul] at hc
        simp only [hge, ↓reduceIte, coeff_monomial, mul_one] at hc
        exact (mul_eq_zero.mp hc).resolve_right (qDen_mod5_ne_zero _)
    · intro m hm hmd
      rw [coeff_C_mul]
      split_ifs with hsoc
      · subst hsoc
        rw [hprod_mon, C_mul_monomial, mul_one, coeff_monomial]
        simp [hmd]
      · rw [coeff_Q5_mul]
        split_ifs with hge
        · have hne : m - Finsupp.single (pivotIdx m) 2 ≠ d - Finsupp.single (pivotIdx m) 2 := by
            intro heq
            apply hmd
            have h1 := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (pivotIdx_spec hm hsoc))
            have h2 := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hge)
            rw [← h1, heq, h2]
          simp [coeff_monomial, hne]
        · simp
    · intro h; exact absurd hd h
  · by_contra hne
    exact hd (mem_oddMonoms.mpr ⟨V.2.1 hne, V.2.2 hne⟩)

private theorem socleBasisEndo_C_injective :
    Function.Injective (socleBasisEndo ℂ Q delta Q_isHomogeneous Q_isYEven
      delta_isHomogeneous delta_isYOdd) := by
  rw [injective_iff_map_eq_zero]
  intro V hV
  by_contra hne
  have hex : ∃ m, V.1.coeff m ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (by apply Subtype.ext; ext m; exact hall m)
  obtain ⟨m0, hm0⟩ := hex
  obtain ⟨φ, hφ⟩ := exists_ratLinear_ne_zero hm0
  let Vrat : MvPolynomial (Fin 6) ℚ := mapRatLin φ V.1
  have hVrat0 :
      ∑ m ∈ oddMonoms 6,
        C (Vrat.coeff m) *
          (if m = monom6 1 1 1 1 1 1 then delta_rat
           else Q_rat (pivotIdx m) * monomial (m - Finsupp.single (pivotIdx m) 2) 1) = 0 := by
    have h0 := congrArg (fun p : YOddSubmodule ℂ 6 => mapRatLin φ p.1) hV
    simp only [socleBasisEndo, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero,
      mapRatLin_sum] at h0
    have hzero : mapRatLin φ 0 = 0 := by ext m; simp [coeff_mapRatLin]
    rw [hzero] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs
    · rw [← map_delta_rat, mapRatLin_mul_rat, mapRatLin_C, coeff_mapRatLin]
    · have hmon : MvPolynomial.map (algebraMap ℚ ℂ)
          (Q_rat (pivotIdx m) * monomial (m - Finsupp.single (pivotIdx m) 2) (1 : ℚ)) =
          Q (pivotIdx m) * monomial (m - Finsupp.single (pivotIdx m) 2) (1 : ℂ) := by
        rw [map_mul, map_Q_rat, map_monomial, map_one]
      rw [← hmon, mapRatLin_mul_rat, mapRatLin_C, coeff_mapRatLin]
  let ratCoeff : oddMonoms 6 → ℚ := fun m => Vrat.coeff m.1
  obtain ⟨N, g, hNpos, hg⟩ := exists_pos_nat_clear_den ratCoeff
  let Vz : YOddSubmodule ℤ 6 :=
    (yOddEquiv ℤ 6).symm (fun m =>
      if m.1 = monom6 1 1 1 1 1 1 then g m
      else qScale (pivotIdx m.1) * g m)
  have hVz_zero :
      socleBasisEndo ℤ Q_int delta_int Q_int_isHomogeneous Q_int_isYEven
        delta_int_isHomogeneous delta_int_isYOdd Vz = 0 := by
    apply Subtype.ext
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [socleBasisEndo, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero,
      map_zero, map_sum]
    have hsc := congrArg (fun p => C ((N : ℚ) * (M_prod : ℚ)) * p) hVrat0
    rw [mul_zero] at hsc
    rw [← hsc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [Vz, coeff_yOddEquiv_symm, hm, ↓reduceDIte]
    split_ifs with hsoc
    · simp only [map_mul, map_C, map_delta_int_rat, Int.coe_castRingHom]
      rw [← hg ⟨m, hm⟩]; simp only [ratCoeff, map_mul]; ring
    · simp only [map_mul, map_C, map_Q_int_rat, map_monomial, Int.coe_castRingHom, Int.cast_one]
      rw [← hg ⟨m, hm⟩]
      have hq : (qScale (pivotIdx m) : ℚ) * (qDen (pivotIdx m) : ℚ) = (M_prod : ℚ) := by
        exact_mod_cast qScale_mul_qDen (pivotIdx m)
      have hC2 : (C (qScale (pivotIdx m) : ℚ) * C (qDen (pivotIdx m) : ℚ) :
          MvPolynomial (Fin 6) ℚ) = C (M_prod : ℚ) := by
        rw [← map_mul, hq]
      calc
        C (qScale (pivotIdx m) : ℚ) * C ((N : ℚ) * ratCoeff ⟨m, hm⟩) *
            (C (qDen (pivotIdx m) : ℚ) * Q_rat (pivotIdx m) *
              monomial (m - Finsupp.single (pivotIdx m) 2) 1)
          = C (N : ℚ) * (C (qScale (pivotIdx m) : ℚ) * C (qDen (pivotIdx m) : ℚ)) *
              (C (ratCoeff ⟨m, hm⟩) * (Q_rat (pivotIdx m) *
                monomial (m - Finsupp.single (pivotIdx m) 2) 1)) := by
            rw [map_mul]; ring
        _ = C (N : ℚ) * C (M_prod : ℚ) *
              (C (Vrat.coeff m) * (Q_rat (pivotIdx m) *
                monomial (m - Finsupp.single (pivotIdx m) 2) 1)) := by rw [hC2]
  have hVz_eq0 : ∀ n : ℕ, ∀ W : YOddSubmodule ℤ 6,
      (∑ m ∈ oddMonoms 6, (W.1.coeff m).natAbs) = n →
      socleBasisEndo ℤ Q_int delta_int Q_int_isHomogeneous Q_int_isYEven
        delta_int_isHomogeneous delta_int_isYOdd W = 0 →
      W = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W hn hW0
      by_cases hw0 : W = 0
      · exact hw0
      · have hpos : 0 < ∑ m ∈ oddMonoms 6, (W.1.coeff m).natAbs := by
          by_contra hle
          have h0 : ∑ m ∈ oddMonoms 6, (W.1.coeff m).natAbs = 0 := by omega
          apply hw0; apply Subtype.ext; ext m
          by_cases hm : m ∈ oddMonoms 6
          · exact Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp h0 m hm)
          · by_contra hc; exact hm (mem_oddMonoms.mpr ⟨W.2.1 hc, W.2.2 hc⟩)
        let W5 : YOddSubmodule (ZMod 5) 6 :=
          ⟨MvPolynomial.map (Int.castRingHom (ZMod 5)) W.1,
           ⟨W.2.1.map _, fun m hm => by
              rw [coeff_map] at hm; exact W.2.2 (fun h0 => hm (by rw [h0, map_zero]))⟩⟩
        have hW5_0 : W5 = 0 := by
          apply socleBasisEndo_mod5_injective W5
          have hmap := congrArg (fun p : YOddSubmodule ℤ 6 =>
            MvPolynomial.map (Int.castRingHom (ZMod 5)) p.1) hW0
          simp only [socleBasisEndo, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero,
            map_zero, map_sum] at hmap
          rw [← hmap]
          apply Finset.sum_congr rfl; intro m _
          symm
          rw [RingHom.map_mul (MvPolynomial.map _), MvPolynomial.map_C]
          have hc5 : W5.1.coeff m = (W.1.coeff m : ZMod 5) := by simp [W5, coeff_map]
          rw [hc5]
          split_ifs
          · rw [delta_int_mod5]; rfl
          · rw [RingHom.map_mul (MvPolynomial.map _), Q_int_mod5, map_monomial, map_one]; rfl
        have hdvd : ∀ m, (5 : ℤ) ∣ W.1.coeff m := by
          intro m
          have hc := congrArg (fun p : YOddSubmodule (ZMod 5) 6 => p.1.coeff m) hW5_0
          simp only [W5, coeff_map, ZeroMemClass.coe_zero, coeff_zero', Int.coe_castRingHom] at hc
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hc
        let W' : YOddSubmodule ℤ 6 := (yOddEquiv ℤ 6).symm (fun m => W.1.coeff m.1 / 5)
        have hW_eq : W.1 = C (5 : ℤ) * W'.1 := by
          ext m; rw [coeff_C_mul]; simp only [W', coeff_yOddEquiv_symm]
          by_cases hm : m ∈ oddMonoms 6
          · simp only [hm, ↓reduceDIte]; exact (Int.mul_ediv_cancel' (hdvd m)).symm
          · simp only [hm, ↓reduceDIte, mul_zero]
            by_contra hc; exact hm (mem_oddMonoms.mpr ⟨W.2.1 hc, W.2.2 hc⟩)
        have hW'0 :
            socleBasisEndo ℤ Q_int delta_int Q_int_isHomogeneous Q_int_isYEven
              delta_int_isHomogeneous delta_int_isYOdd W' = 0 := by
          apply Subtype.ext
          have h5ne : (C (5 : ℤ) : MvPolynomial (Fin 6) ℤ) ≠ 0 := by norm_num
          apply mul_left_cancel₀ h5ne; rw [ZeroMemClass.coe_zero, mul_zero]
          have h0 := congrArg Subtype.val hW0
          simp only [socleBasisEndo, LinearMap.coe_mk, AddHom.coe_mk,
            ZeroMemClass.coe_zero] at h0 ⊢
          rw [← h0, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          rw [hW_eq, coeff_C_mul, map_mul]; ring
        have hlt : (∑ m ∈ oddMonoms 6, (W'.1.coeff m).natAbs) < n := by
          rw [← hn]
          have h5s : ∑ m ∈ oddMonoms 6, (W.1.coeff m).natAbs =
              5 * ∑ m ∈ oddMonoms 6, (W'.1.coeff m).natAbs := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
            rw [hW_eq, coeff_C_mul, Int.natAbs_mul]; rfl
          omega
        have hW'eq0 := ih _ hlt W' rfl hW'0
        apply Subtype.ext
        rw [hW_eq, congrArg Subtype.val hW'eq0, ZeroMemClass.coe_zero, mul_zero]
  have hVz0 := hVz_eq0 _ Vz rfl hVz_zero
  have hm0_mem : m0 ∈ oddMonoms 6 := mem_oddMonoms.mpr ⟨V.2.1 hm0, V.2.2 hm0⟩
  have hev := congrArg (fun p : YOddSubmodule ℤ 6 => p.1.coeff m0) hVz0
  simp only [Vz, coeff_yOddEquiv_symm, hm0_mem, ↓reduceDIte, ZeroMemClass.coe_zero,
    coeff_zero'] at hev
  have hg0 : g ⟨m0, hm0_mem⟩ = 0 := by
    split_ifs at hev
    · exact hev
    · have hsc_ne : qScale (pivotIdx m0) ≠ 0 := by
        intro h0
        apply M_prod_mod5_ne_zero
        have h := congrArg (fun x : ℤ => (x : ZMod 5)) (qScale_mul_qDen (pivotIdx m0))
        rw [h0, zero_mul] at h
        simpa using h.symm
      exact (mul_eq_zero.mp hev).resolve_left hsc_ne
  have hrat0 := hg ⟨m0, hm0_mem⟩
  rw [hg0, Int.cast_zero] at hrat0
  have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hVr0 : Vrat.coeff m0 = 0 := (mul_eq_zero.mp hrat0).resolve_left hNne
  rw [coeff_mapRatLin] at hVr0
  exact hφ hVr0

private theorem socleBasisEndo_C_surjective :
    Function.Surjective (socleBasisEndo ℂ Q delta Q_isHomogeneous Q_isYEven
      delta_isHomogeneous delta_isYOdd) := by
  have : FiniteDimensional ℂ (YOddSubmodule ℂ 6) :=
    (yOddEquiv ℂ 6).symm.finiteDimensional
  exact LinearMap.injective_iff_surjective.mp socleBasisEndo_C_injective

theorem exists_socle_decomp (P : YOddSubmodule ℂ 6) :
    ∃ (c : ℂ) (H : Fin 6 → YOddSubmodule ℂ 4),
      P.1 - C c * delta = ∑ k : Fin 6, Q k * (H k).1 := by
  obtain ⟨V, hV⟩ := socleBasisEndo_C_surjective P
  refine ⟨V.1.coeff (monom6 1 1 1 1 1 1), fun k =>
    ⟨∑ m ∈ oddMonoms 6,
        if hsoc : m = monom6 1 1 1 1 1 1 then 0
        else if pivotIdx m = k then
          C (V.1.coeff m) * monomial (m - Finsupp.single k 2) 1
        else 0,
     ⟨IsHomogeneous.sum _ _ _ (fun m hm => by
        split_ifs with hsoc hpk
        · exact isHomogeneous_zero _ _ _
        · have hge : 2 ≤ m k := hpk ▸ pivotIdx_spec hm hsoc
          have hsub : (m - Finsupp.single k 2) + Finsupp.single k 2 = m :=
            tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hge)
          have hdeg4 : (monomial (m - Finsupp.single k 2) (1 : ℂ)).IsHomogeneous 4 := by
            intro d hd
            rw [coeff_monomial] at hd
            by_cases heq : m - Finsupp.single k 2 = d
            · rw [← heq]
              have hw := congrArg (Finsupp.weight (1 : Fin 6 → ℕ)) hsub
              rw [map_add, (mem_oddMonoms.mp hm).1, weight_one_single] at hw
              omega
            · simp [heq] at hd
          simpa using (isHomogeneous_C (Fin 6) (V.1.coeff m)).mul hdeg4
        · exact isHomogeneous_zero _ _ _),
      fun d hd => by
        rw [coeff_sum] at hd
        have hex : ∃ m ∈ oddMonoms 6,
            (if hsoc : m = monom6 1 1 1 1 1 1 then (0 : Poly)
             else if pivotIdx m = k then
               C (V.1.coeff m) * monomial (m - Finsupp.single k 2) 1
             else 0).coeff d ≠ 0 := by
          by_contra hall; push Not at hall; exact hd (Finset.sum_eq_zero hall)
        obtain ⟨m, hm, hmd⟩ := hex
        split_ifs at hmd with hsoc hpk
        · exact absurd rfl hmd
        · rw [coeff_C_mul, coeff_monomial] at hmd
          have heq : m - Finsupp.single k 2 = d := by
            by_contra hne; simp [hne] at hmd
          have hsub : d + Finsupp.single k 2 = m := by
            rw [← heq]
            exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (hpk ▸ pivotIdx_spec hm hsoc))
          have h3 := congrArg (fun f => f 3) hsub
          have h4 := congrArg (fun f => f 4) hsub
          have h5 := congrArg (fun f => f 5) hsub
          simp only [Finsupp.add_apply] at h3 h4 h5
          have h2k : (Finsupp.single k 2 3 + Finsupp.single k 2 4 + Finsupp.single k 2 5) % 2 = 0 := by
            fin_cases k <;> simp
          have hmodd := (mem_oddMonoms.mp hm).2
          omega
        · exact absurd rfl hmd⟩⟩, ?_⟩
  have hval := congrArg Subtype.val hV
  simp only [socleBasisEndo, LinearMap.coe_mk, AddHom.coe_mk] at hval
  have hsoc_mem : monom6 1 1 1 1 1 1 ∈ oddMonoms 6 := by
    rw [mem_oddMonoms]
    constructor
    · simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_six]
    · simp
  rw [← hval, ← Finset.add_sum_erase _ _ hsoc_mem]
  simp only [↓reduceIte, add_sub_cancel_left]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hsoc_mem]
  simp only [↓reduceDIte, mul_zero, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro m hm
  have hne : m ≠ monom6 1 1 1 1 1 1 := (Finset.mem_erase.mp hm).1
  simp only [hne, ↓reduceIte]
  rw [Finset.sum_eq_single (pivotIdx m)]
  · simp; ring
  · intro k _ hkp; simp [Ne.symm hkp]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem delta_not_mem_quadric_ideal :
    ∀ H : Fin 6 → YOddSubmodule ℂ 4, delta ≠ ∑ k : Fin 6, Q k * (H k).1 := by
  intro H hH
  let f := quadricIdealMap Q Q_isHomogeneous Q_isYEven
  let g := koszulMap Q Q_isHomogeneous Q_isYEven
  have hsurj : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro P _
    obtain ⟨c, H', hP⟩ := exists_socle_decomp P
    refine ⟨fun k => H' k + c • H k, ?_⟩
    apply Subtype.ext
    change ∑ k : Fin 6, Q k * ((H' k).1 + c • (H k).1) = P.1
    have hsum :
        ∑ k : Fin 6, Q k * ((H' k).1 + c • (H k).1) =
          (∑ k : Fin 6, Q k * (H' k).1) + C c * ∑ k : Fin 6, Q k * (H k).1 := by
      simp_rw [mul_add, Finset.sum_add_distrib, smul_eq_C_mul, Finset.mul_sum]
      rw [add_left_cancel_iff]; apply Finset.sum_congr rfl; intro k _; rw [mul_left_comm]
    rw [hsum, ← hP, ← hH, sub_add_cancel]
  have : FiniteDimensional ℂ (YOddSubmodule ℂ 2) := (yOddEquiv ℂ 2).symm.finiteDimensional
  have : FiniteDimensional ℂ (YOddSubmodule ℂ 4) := (yOddEquiv ℂ 4).symm.finiteDimensional
  have : FiniteDimensional ℂ (YOddSubmodule ℂ 6) := (yOddEquiv ℂ 6).symm.finiteDimensional
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hdom : Module.finrank ℂ (Fin 6 → YOddSubmodule ℂ 4) = 6 * (oddMonoms 4).card := by
    rw [Module.finrank_pi_fintype]
    simp only [(yOddEquiv ℂ 4).finrank_eq, Module.finrank_pi, Fintype.card_coe,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrng : Module.finrank ℂ (LinearMap.range f) = (oddMonoms 6).card := by
    rw [hsurj, finrank_top, (yOddEquiv ℂ 6).finrank_eq, Module.finrank_pi, Fintype.card_coe]
  have hker_le : LinearMap.range g ≤ LinearMap.ker f := by
    rintro _ ⟨G, rfl⟩
    exact quadricIdealMap_comp_koszulMap Q Q_isHomogeneous Q_isYEven G
  have hker_ge : Fintype.card KoszulPair * (oddMonoms 2).card ≤ Module.finrank ℂ (LinearMap.ker f) := by
    have hle := Submodule.finrank_mono hker_le
    rw [LinearMap.finrank_range_of_inj koszulMap_Q_injective, Module.finrank_pi_fintype] at hle
    simp only [(yOddEquiv ℂ 2).finrank_eq, Module.finrank_pi, Fintype.card_coe,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    exact hle
  have hcard := card_oddMonoms_identity
  have hpos6 : 0 < (oddMonoms 6).card := Finset.card_pos.mpr ⟨monom6 1 1 1 1 1 1, by
    rw [mem_oddMonoms]
    constructor
    · simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_six]
    · simp⟩
  rw [hrng, hdom] at hrk
  omega

/-- **Canonical Socle/Trace Decomposition Theorem (Comments 3 & 4)**:
There exists a unique scalar `c : ℂ` such that `A - C c * δ` lies in `(Q₀, ..., Q₅)`
with `Y`-odd quartic coefficients. -/
theorem existsUnique_traceConstant :
    ∃! c : ℂ, ∃ H : Fin 6 → Poly,
      (∀ k, (H k).IsHomogeneous 4 ∧ signChange tau (H k) = -(H k)) ∧
      HodgeSubmission.A - C c * delta = ∑ k : Fin 6, Q k * H k := by
  obtain ⟨c, H, hH⟩ := exists_socle_decomp ⟨HodgeSubmission.A, ⟨A_isHomogeneous, A_isYOdd⟩⟩
  refine ⟨c, ⟨fun k => (H k).1, fun k => ⟨(H k).2.1, (isYOdd_iff_signChange_tau _).mp (H k).2.2⟩,
    hH⟩, ?_⟩
  rintro c' ⟨H', hH'prop, hH'eq⟩
  by_contra hne
  have hdiff : C (c - c') * delta = ∑ k : Fin 6, Q k * (H' k - (H k).1) := by
    have h1 := congrArg (fun x => x - (HodgeSubmission.A - C c * delta)) hH'eq
    have hL : (HodgeSubmission.A - C c' * delta) - (HodgeSubmission.A - C c * delta) =
        C (c - c') * delta := by
      rw [map_sub, sub_mul, sub_sub_sub_cancel_left]
    have hR : (∑ k : Fin 6, Q k * H' k) - ∑ k : Fin 6, Q k * (H k).1 =
        ∑ k : Fin 6, Q k * (H' k - (H k).1) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; rw [mul_sub]
    rw [hL, hH, hR] at h1; exact h1
  have hsub : c - c' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let Hdiff : Fin 6 → YOddSubmodule ℂ 4 := fun k =>
    ⟨C ((c - c')⁻¹) * (H' k - (H k).1),
     ⟨by simpa using (isHomogeneous_C (Fin 6) ((c - c')⁻¹)).mul ((hH'prop k).1.sub (H k).2.1),
      (isYOdd_iff_signChange_tau _).mpr (by
        rw [map_mul, signChange_C, map_sub, (hH'prop k).2,
          (isYOdd_iff_signChange_tau _).mp (H k).2.2,
          show -H' k - -(H k).1 = -(H' k - (H k).1) by abel, mul_neg])⟩⟩
  apply delta_not_mem_quadric_ideal Hdiff
  have hmul := congrArg (fun p => C ((c - c')⁻¹) * p) hdiff
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsub, map_one, one_mul, Finset.mul_sum] at hmul
  rw [hmul]; apply Finset.sum_congr rfl; intro k _
  change C ((c - c')⁻¹) * (Q k * (H' k - (H k).1)) = Q k * (C ((c - c')⁻¹) * (H' k - (H k).1))
  rw [mul_left_comm]

private theorem mod5_mem_range_of_pow5_mul_mem_Q_int (r : ℕ) (P : YOddSubmodule ℤ 6)
    (H : Fin 6 → YOddSubmodule ℤ 4)
    (heq : C ((5 : ℤ) ^ r) * P.1 = ∑ k : Fin 6, Q_int k * (H k).1) :
    (MvPolynomial.map (Int.castRingHom (ZMod 5)) P.1).coeff (monom6 1 1 1 1 1 1) = 0 := by
  induction r generalizing H with
  | zero =>
    rw [pow_zero, map_one, one_mul] at heq
    let P5 : YOddSubmodule (ZMod 5) 6 :=
      ⟨MvPolynomial.map (Int.castRingHom (ZMod 5)) P.1,
       ⟨P.2.1.map _, fun m hm => by
          rw [coeff_map] at hm; exact P.2.2 (fun h0 => hm (by rw [h0, map_zero]))⟩⟩
    let H5 : Fin 6 → YOddSubmodule (ZMod 5) 4 := fun k =>
      ⟨MvPolynomial.map (Int.castRingHom (ZMod 5)) (H k).1,
       ⟨(H k).2.1.map _, fun m hm => by
          rw [coeff_map] at hm; exact (H k).2.2 (fun h0 => hm (by rw [h0, map_zero]))⟩⟩
    have hmem : P5 ∈ LinearMap.range (quadricIdealMap Q5 Q5_isHomogeneous Q5_isYEven) := by
      refine ⟨H5, Subtype.ext ?_⟩
      have hmap := congrArg (MvPolynomial.map (Int.castRingHom (ZMod 5))) heq
      rw [map_sum] at hmap
      change (∑ k : Fin 6, Q5 k * (H5 k).1) = MvPolynomial.map (Int.castRingHom (ZMod 5)) P.1
      rw [hmap]; apply Finset.sum_congr rfl; intro k _; rw [map_mul, Q_int_mod5]; rfl
    exact (mem_range_quadricIdealMap_Q5_iff P5).mp hmem
  | succ r ih =>
    let H5 : Fin 6 → YOddSubmodule (ZMod 5) 4 := fun k =>
      ⟨MvPolynomial.map (Int.castRingHom (ZMod 5)) (H k).1,
       ⟨(H k).2.1.map _, fun m hm => by
          rw [coeff_map] at hm; exact (H k).2.2 (fun h0 => hm (by rw [h0, map_zero]))⟩⟩
    have hH5_ker : H5 ∈ LinearMap.ker (quadricIdealMap Q5 Q5_isHomogeneous Q5_isYEven) := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      have hmap := congrArg (MvPolynomial.map (Int.castRingHom (ZMod 5))) heq
      rw [map_mul, map_C, map_sum] at hmap
      have h5z : (((5 : ℤ) ^ (r + 1) : ℤ) : ZMod 5) = 0 := by
        rw [Int.cast_pow, pow_succ]
        have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
        rw [h5, mul_zero]
      simp only [Int.coe_castRingHom] at hmap
      rw [h5z, map_zero, zero_mul] at hmap
      change (∑ k : Fin 6, Q5 k * (H5 k).1) = 0
      rw [hmap]; apply Finset.sum_congr rfl; intro k _; rw [map_mul, Q_int_mod5]; rfl
    rw [ker_quadricIdealMap_Q5] at hH5_ker
    obtain ⟨G5, hG5⟩ := hH5_ker
    let Gz : KoszulPair → YOddSubmodule ℤ 2 := fun p =>
      (yOddEquiv ℤ 2).symm (fun m => ((G5 p).1.coeff m.1).val)
    have hGz_mod5 : ∀ p, MvPolynomial.map (Int.castRingHom (ZMod 5)) (Gz p).1 = (G5 p).1 := by
      intro p; ext m; rw [coeff_map]; simp only [Gz, coeff_yOddEquiv_symm]
      by_cases hm : m ∈ oddMonoms 2
      · simp [hm]
      · simp only [hm, ↓reduceDIte, map_zero]
        symm; by_contra hc; exact hm (mem_oddMonoms.mpr ⟨(G5 p).2.1 hc, (G5 p).2.2 hc⟩)
    let Kz := koszulMap Q_int Q_int_isHomogeneous Q_int_isYEven Gz
    have hdiff_mod5 : ∀ k, MvPolynomial.map (Int.castRingHom (ZMod 5)) ((H k).1 - (Kz k).1) = 0 := by
      intro k; rw [map_sub]
      have hK5 : MvPolynomial.map (Int.castRingHom (ZMod 5)) (Kz k).1 = (H5 k).1 := by
        rw [← hG5]
        simp only [Kz, koszulMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
        apply Finset.sum_congr rfl; intro p _
        split_ifs
        · rw [map_mul, Q_int_mod5, hGz_mod5]; rfl
        · rw [map_neg, map_mul, Q_int_mod5, hGz_mod5]; rfl
        · rw [map_zero]
      rw [hK5]; exact sub_self _
    have hdvd : ∀ k m, (5 : ℤ) ∣ ((H k).1 - (Kz k).1).coeff m := by
      intro k m
      have hc := congrArg (fun p => p.coeff m) (hdiff_mod5 k)
      rw [coeff_map, coeff_zero'] at hc
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hc
    let H' : Fin 6 → YOddSubmodule ℤ 4 := fun k =>
      (yOddEquiv ℤ 4).symm (fun m => ((H k).1 - (Kz k).1).coeff m.1 / 5)
    have hH'_eq : ∀ k, (H k).1 - (Kz k).1 = C (5 : ℤ) * (H' k).1 := by
      intro k; ext m; rw [coeff_C_mul]; simp only [H', coeff_yOddEquiv_symm]
      by_cases hm : m ∈ oddMonoms 4
      · simp only [hm, ↓reduceDIte]; exact (Int.mul_ediv_cancel' (hdvd k m)).symm
      · simp only [hm, ↓reduceDIte, mul_zero]; rw [coeff_sub']
        have h1 : (H k).1.coeff m = 0 := by
          by_contra hc; exact hm (mem_oddMonoms.mpr ⟨(H k).2.1 hc, (H k).2.2 hc⟩)
        have h2 : (Kz k).1.coeff m = 0 := by
          by_contra hc; exact hm (mem_oddMonoms.mpr ⟨(Kz k).2.1 hc, (Kz k).2.2 hc⟩)
        rw [h1, h2, sub_self]
    have hKz0 : ∑ k : Fin 6, Q_int k * (Kz k).1 = 0 :=
      congrArg Subtype.val (quadricIdealMap_comp_koszulMap Q_int Q_int_isHomogeneous Q_int_isYEven Gz)
    have heq' : C ((5 : ℤ) ^ r) * P.1 = ∑ k : Fin 6, Q_int k * (H' k).1 := by
      have h5ne : (C (5 : ℤ) : MvPolynomial (Fin 6) ℤ) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h5ne
      calc
        C (5 : ℤ) * (C ((5 : ℤ) ^ r) * P.1)
          = C ((5 : ℤ) ^ (r + 1)) * P.1 := by rw [pow_succ', map_mul, mul_assoc]
        _ = ∑ k : Fin 6, Q_int k * (H k).1 := heq
        _ = (∑ k : Fin 6, Q_int k * (H k).1) - ∑ k : Fin 6, Q_int k * (Kz k).1 := by
            rw [hKz0, sub_zero]
        _ = ∑ k : Fin 6, Q_int k * ((H k).1 - (Kz k).1) := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
        _ = C (5 : ℤ) * ∑ k : Fin 6, Q_int k * (H' k).1 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [hH'_eq k]; ring
    exact ih H' heq'

/-- **Nonvanishing of the canonical trace constant**: `A ∉ (Q₀, ..., Q₅)`. -/
theorem A_not_mem_quadric_ideal :
    ∀ H : Fin 6 → Poly,
      (∀ k, (H k).IsHomogeneous 4 ∧ signChange tau (H k) = -(H k)) →
      HodgeSubmission.A ≠ ∑ k : Fin 6, Q k * H k := by
  intro H hH hA
  obtain ⟨φ0, hφ0⟩ := exists_ratLinear_ne_zero (one_ne_zero : (1 : ℂ) ≠ 0)
  let φ : ℂ →ₗ[ℚ] ℚ := (φ0 1)⁻¹ • φ0
  have hφ1 : φ 1 = 1 := by simp [φ, inv_mul_cancel₀ hφ0]
  have hArat : A_rat = ∑ k : Fin 6, Q_rat k * mapRatLin φ (H k) := by
    have h0 := congrArg (mapRatLin φ) hA
    have hLA : mapRatLin φ HodgeSubmission.A = A_rat := by
      have h1 : HodgeSubmission.A = C 1 * MvPolynomial.map (algebraMap ℚ ℂ) A_rat := by
        rw [map_one, one_mul, map_A_rat]
      rw [h1, mapRatLin_mul_rat, mapRatLin_C, hφ1, map_one, one_mul]
    rw [hLA, mapRatLin_sum] at h0
    rw [h0]; apply Finset.sum_congr rfl; intro k _
    rw [mul_comm, ← map_Q_rat, mapRatLin_mul_rat, mul_comm]
  let E0 : MvPolynomial (Fin 6) ℚ :=
    X 0 * X 3 ^ 3 + C (25 / 119 : ℚ) * (X 1 ^ 2 * X 2 * X 3 + X 1 * X 3 ^ 2 * X 4)
  let E3 : MvPolynomial (Fin 6) ℚ :=
    -C (5 / 7 : ℚ) * (X 0 * X 3 * (X 1 * X 2 + X 3 * X 4)) +
      C (25 / 119 : ℚ) * (X 0 * X 4 ^ 2 * X 5)
  let Rint : MvPolynomial (Fin 6) ℤ :=
    -C 7 * (X 0 ^ 2 * X 1 * X 4 ^ 2 * X 5 + X 0 * X 4 ^ 3 * X 5 ^ 2) -
      C 17 * (X 1 ^ 3 * X 2 ^ 2 * X 3 + C 2 * X 1 ^ 2 * X 2 * X 3 ^ 2 * X 4 +
        X 1 * X 3 ^ 3 * X 4 ^ 2)
  let Pint : MvPolynomial (Fin 6) ℤ := C 119 * (∏ i : Fin 6, X i) + C 5 * Rint
  have hcong :
      C (14161 : ℚ) * (A_rat - Q_rat 0 * E0 - Q_rat 3 * E3) =
        C (25 : ℚ) * MvPolynomial.map (Int.castRingHom ℚ) Pint := by
    apply MvPolynomial.funext; intro x
    simp only [A_rat, Q_rat, Q_int, qDen, E0, E3, Pint, Rint, Fin.prod_univ_six,
      map_add, map_sub, map_mul, map_pow, map_neg, map_C, map_X, eval_X, eval_C,
      Int.coe_castRingHom]
    simp only [Matrix.cons_val_zero, Matrix.cons_val]
    norm_num; ring
  let Hshifted : Fin 6 → MvPolynomial (Fin 6) ℚ := fun k =>
    C (14161 / 25 : ℚ) * (mapRatLin φ (H k) - (if k = 0 then E0 else if k = 3 then E3 else 0))
  have hP_in_Qrat :
      MvPolynomial.map (Int.castRingHom ℚ) Pint = ∑ k : Fin 6, Q_rat k * Hshifted k := by
    have hsum :
        ∑ k : Fin 6, Q_rat k * Hshifted k =
          C (14161 / 25 : ℚ) * (A_rat - Q_rat 0 * E0 - Q_rat 3 * E3) := by
      have hE :
          ∑ k : Fin 6, Q_rat k * (if k = 0 then E0 else if k = 3 then E3 else 0) =
            Q_rat 0 * E0 + Q_rat 3 * E3 := by simp [Fin.sum_univ_six]
      calc
        ∑ k : Fin 6, Q_rat k * Hshifted k
          = C (14161 / 25 : ℚ) *
              ((∑ k : Fin 6, Q_rat k * mapRatLin φ (H k)) -
                ∑ k : Fin 6, Q_rat k * (if k = 0 then E0 else if k = 3 then E3 else 0)) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; dsimp only [Hshifted]; ring
        _ = C (14161 / 25 : ℚ) * (A_rat - Q_rat 0 * E0 - Q_rat 3 * E3) := by
            rw [← hArat, hE]; ring
    rw [hsum]
    have h25 : (C (25 : ℚ) : MvPolynomial (Fin 6) ℚ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h25
    calc
      C (25 : ℚ) * MvPolynomial.map (Int.castRingHom ℚ) Pint
        = C (14161 : ℚ) * (A_rat - Q_rat 0 * E0 - Q_rat 3 * E3) := hcong.symm
      _ = C (25 : ℚ) * (C (14161 / 25 : ℚ) * (A_rat - Q_rat 0 * E0 - Q_rat 3 * E3)) := by
          rw [← mul_assoc, ← map_mul]; congr 2; norm_num
  have hHsh_mem : ∀ k, (Hshifted k).IsHomogeneous 4 ∧ IsYOdd (Hshifted k) := by
    intro k
    have hH_orig : (mapRatLin φ (H k)).IsHomogeneous 4 ∧ IsYOdd (mapRatLin φ (H k)) :=
      ⟨mapRatLin_isHomogeneous φ (hH k).1, fun m hm => by
        rw [coeff_mapRatLin] at hm
        exact ((isYOdd_iff_signChange_tau _).mpr (hH k).2) (fun h0 => hm (by rw [h0, map_zero]))⟩
    have hE0_mon : E0 =
        monomial (monom6 1 0 0 3 0 0) 1 +
        monomial (monom6 0 2 1 1 0 0) (25 / 119) +
        monomial (monom6 0 1 0 2 1 0) (25 / 119) := by
      apply MvPolynomial.funext; intro x
      have hs1 : (monom6 1 0 0 3 0 0).support = {0, 3} := by
        ext i; fin_cases i <;> simp
      have hs2 : (monom6 0 2 1 1 0 0).support = {1, 2, 3} := by
        ext i; fin_cases i <;> simp
      have hs3 : (monom6 0 1 0 2 1 0).support = {1, 3, 4} := by
        ext i; fin_cases i <;> simp
      simp only [E0, map_add, map_mul, map_pow, eval_X, eval_C, eval_monomial, Finsupp.prod,
        hs1, hs2, hs3]
      simp; ring
    have hE3_mon : E3 =
        monomial (monom6 1 1 1 1 0 0) (-5 / 7) +
        monomial (monom6 1 0 0 2 1 0) (-5 / 7) +
        monomial (monom6 1 0 0 0 2 1) (25 / 119) := by
      apply MvPolynomial.funext; intro x
      have hs1 : (monom6 1 1 1 1 0 0).support = {0, 1, 2, 3} := by
        ext i; fin_cases i <;> simp
      have hs2 : (monom6 1 0 0 2 1 0).support = {0, 3, 4} := by
        ext i; fin_cases i <;> simp
      have hs3 : (monom6 1 0 0 0 2 1).support = {0, 4, 5} := by
        ext i; fin_cases i <;> simp
      simp only [E3, map_add, map_mul, map_pow, map_neg, eval_X, eval_C, eval_monomial,
        Finsupp.prod, hs1, hs2, hs3]
      simp; ring
    have hmon4 : ∀ (a0 a1 a2 a3 a4 a5 : ℕ) (r : ℚ),
        a0 + a1 + a2 + a3 + a4 + a5 = 4 → (a3 + a4 + a5) % 2 = 1 →
        monomial (monom6 a0 a1 a2 a3 a4 a5) r ∈ YOddSubmodule ℚ 4 := by
      intro a0 a1 a2 a3 a4 a5 r hd hodd
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · rw [coeff_monomial] at hm
        by_cases heq : monom6 a0 a1 a2 a3 a4 a5 = m
        · rw [← heq]
          simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_six, hd]
        · simp [heq] at hm
      · rw [coeff_monomial] at hm
        by_cases heq : monom6 a0 a1 a2 a3 a4 a5 = m
        · rw [← heq]; simp [hodd]
        · simp [heq] at hm
    have hE0 : E0 ∈ YOddSubmodule ℚ 4 := by
      rw [hE0_mon]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hmon4 1 0 0 3 0 0 _ rfl rfl)
        (hmon4 0 2 1 1 0 0 _ rfl rfl)) (hmon4 0 1 0 2 1 0 _ rfl rfl)
    have hE3 : E3 ∈ YOddSubmodule ℚ 4 := by
      rw [hE3_mon]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hmon4 1 1 1 1 0 0 _ rfl rfl)
        (hmon4 1 0 0 2 1 0 _ rfl rfl)) (hmon4 1 0 0 0 2 1 _ rfl rfl)
    have hsub : (mapRatLin φ (H k) - (if k = 0 then E0 else if k = 3 then E3 else 0)) ∈
        YOddSubmodule ℚ 4 := by
      refine Submodule.sub_mem _ hH_orig ?_
      split_ifs
      · exact hE0
      · exact hE3
      · exact (YOddSubmodule ℚ 4).zero_mem
    have hsm := (YOddSubmodule ℚ 4).smul_mem (14161 / 25 : ℚ) hsub
    have hsm' : Hshifted k ∈ YOddSubmodule ℚ 4 := by
      simpa [Hshifted, smul_eq_C_mul] using hsm
    exact hsm'
  let ratC : Fin 6 × oddMonoms 4 → ℚ := fun x => (Hshifted x.1).coeff x.2.1
  obtain ⟨N, g, hNpos, hg⟩ := exists_pos_nat_clear_den ratC
  have hfac : ∀ n : ℕ, 0 < n → ∃ r m : ℕ, n = 5 ^ r * m ∧ ¬ 5 ∣ m := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hpos
      by_cases hd : 5 ∣ n
      · obtain ⟨k, rfl⟩ := hd
        have hkpos : 0 < k := by omega
        obtain ⟨r, m, heq, hnd⟩ := ih k (by omega) hkpos
        exact ⟨r + 1, m, by rw [pow_succ', mul_assoc, ← heq], hnd⟩
      · exact ⟨0, n, by simp, hd⟩
  obtain ⟨r, Nodd, hNfac, hNodd⟩ := hfac N hNpos
  let Hz : Fin 6 → YOddSubmodule ℤ 4 := fun k =>
    (yOddEquiv ℤ 4).symm (fun m => qScale k * g (k, m))
  have hPint_mem : Pint ∈ YOddSubmodule ℤ 6 := by
    have hP_rat_mem : MvPolynomial.map (Int.castRingHom ℚ) Pint ∈ YOddSubmodule ℚ 6 := by
      rw [hP_in_Qrat]
      exact (quadricIdealMap Q_rat Q_rat_isHomogeneous Q_rat_isYEven
        (fun k => ⟨Hshifted k, hHsh_mem k⟩)).2
    refine ⟨fun m hm => hP_rat_mem.1 (by rw [coeff_map]; simpa using hm),
      fun m hm => hP_rat_mem.2 (by rw [coeff_map]; simpa using hm)⟩
  let Pscaled : YOddSubmodule ℤ 6 :=
    ⟨C ((Nodd : ℤ) * M_prod) * Pint,
     ⟨by simpa using (isHomogeneous_C (Fin 6) ((Nodd : ℤ) * M_prod)).mul hPint_mem.1,
      fun m hm => by rw [coeff_C_mul] at hm; exact hPint_mem.2 (right_ne_zero_of_mul hm)⟩⟩
  have heq_int : C ((5 : ℤ) ^ r) * Pscaled.1 = ∑ k : Fin 6, Q_int k * (Hz k).1 := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hsc := congrArg (fun p => C ((N : ℚ) * (M_prod : ℚ)) * p) hP_in_Qrat
    have hLHS :
        MvPolynomial.map (Int.castRingHom ℚ) (C ((5 : ℤ) ^ r) * Pscaled.1) =
          C ((N : ℚ) * (M_prod : ℚ)) * MvPolynomial.map (Int.castRingHom ℚ) Pint := by
      simp only [Pscaled]
      rw [RingHom.map_mul (MvPolynomial.map _), RingHom.map_mul (MvPolynomial.map _),
        map_C, map_C, ← mul_assoc, ← map_mul]
      simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_mul, Int.cast_natCast]
      rw [hNfac]; push_cast; rw [mul_assoc]
    rw [hLHS, hsc, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [RingHom.map_mul (MvPolynomial.map _), map_Q_int_rat]
    have hHz_rat : MvPolynomial.map (Int.castRingHom ℚ) (Hz k).1 =
        C ((qScale k : ℚ) * (N : ℚ)) * Hshifted k := by
      ext m; rw [coeff_map, coeff_C_mul]; simp only [Hz, coeff_yOddEquiv_symm]
      by_cases hm : m ∈ oddMonoms 4
      · simp only [hm, ↓reduceDIte, Int.coe_castRingHom, Int.cast_mul]
        rw [← hg (k, ⟨m, hm⟩)]; ring
      · simp only [hm, ↓reduceDIte, map_zero]
        have hR : (Hshifted k).coeff m = 0 := by
          by_contra hc; exact hm (mem_oddMonoms.mpr ⟨(hHsh_mem k).1 hc, (hHsh_mem k).2 hc⟩)
        rw [hR, mul_zero]
    rw [hHz_rat]
    have hq : (qDen k : ℚ) * (qScale k : ℚ) = (M_prod : ℚ) := by
      have h' : (qScale k : ℚ) * (qDen k : ℚ) = (M_prod : ℚ) := by
        exact_mod_cast qScale_mul_qDen k
      linarith
    calc
      C ((N : ℚ) * (M_prod : ℚ)) * (Q_rat k * Hshifted k)
        = C ((N : ℚ) * ((qDen k : ℚ) * (qScale k : ℚ))) * (Q_rat k * Hshifted k) := by rw [hq]
      _ = C (qDen k : ℚ) * Q_rat k * (C ((qScale k : ℚ) * (N : ℚ)) * Hshifted k) := by
          simp only [map_mul]; ring
  have hsoc0 := mod5_mem_range_of_pow5_mul_mem_Q_int r Pscaled Hz heq_int
  have hPscaled_mod5 :
      (MvPolynomial.map (Int.castRingHom (ZMod 5)) Pscaled.1).coeff (monom6 1 1 1 1 1 1) =
        ((Nodd : ℤ) : ZMod 5) * (M_prod : ZMod 5) * (119 : ZMod 5) := by
    simp only [Pscaled, Pint]
    rw [RingHom.map_mul (MvPolynomial.map _), RingHom.map_add (MvPolynomial.map _),
      RingHom.map_mul (MvPolynomial.map _), RingHom.map_mul (MvPolynomial.map _),
      map_C, map_C, map_C]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
    rw [h5, map_zero, zero_mul, add_zero, coeff_C_mul, coeff_C_mul]
    have hprod_mon :
        MvPolynomial.map (Int.castRingHom (ZMod 5)) (∏ i : Fin 6, X i) =
          monomial (monom6 1 1 1 1 1 1) (1 : ZMod 5) := by
      rw [map_prod]; simp_rw [map_X]
      rw [monomial_eq, map_one, one_mul, Finsupp.prod]
      have hsupp : (monom6 1 1 1 1 1 1).support = Finset.univ := by
        ext i; fin_cases i <;> simp
      rw [hsupp]; apply Finset.prod_congr rfl
      intro i _; fin_cases i <;> simp
    rw [hprod_mon, coeff_monomial]; simp
  rw [hPscaled_mod5] at hsoc0
  have hNodd5 : ((Nodd : ℤ) : ZMod 5) ≠ 0 := by
    intro h0
    have hd : (5 : ℤ) ∣ (Nodd : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0
    exact hNodd (Int.ofNat_dvd.mp hd)
  have h119 : (119 : ZMod 5) ≠ 0 := by decide
  exact mul_ne_zero (mul_ne_zero hNodd5 M_prod_mod5_ne_zero) h119 hsoc0

end QuadraticCubicPullback
