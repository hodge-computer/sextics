import HodgeTarget
import HodgeComputer.Sextic
import HodgeComputer.CoordinateChanges
import HodgeComputer.Constructions.Explicit
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Six-quadric pullback presentation of `quadratic-cubic-pullback`

Defines the six explicit `τ`-even quadratic forms `Q 0, ..., Q 5`, proves the
exact presentation `∑ i, (Q i) ^ 3 = HodgeSubmission.F`, derives homogeneity,
`τ`-parities, and the Jacobian determinant density `δ = det (∂Q_i / ∂Z_j)`,
and certifies denominator legality (`IsRelPrime F _`) for every `Q k`,
`D_delta = Q 0 ^ 3 + Q 1 ^ 3 + Q 2 ^ 3`, and `δ` via monic univariate charts.
-/

set_option autoImplicit false

noncomputable section

namespace QuadraticCubicPullback

open MvPolynomial HodgeComputer HodgeComputer.Sextic
open scoped BigOperators

/-- The global `Y`-sign involution `τ(X₀, X₁, X₂, Y₀, Y₁, Y₂) = (X₀, X₁, X₂, -Y₀, -Y₁, -Y₂)`. -/
def tau : Fin 6 → ℂ := ![1, 1, 1, -1, -1, -1]

theorem tau_sq (i : Fin 6) : tau i * tau i = 1 := by
  fin_cases i <;> simp [tau]

/-- The six explicit `τ`-even quadratic forms presenting `HodgeSubmission.F = ∑ i, (Q i)^3`. -/
def Q (i : Fin 6) : Poly :=
  match i with
  | ⟨0, _⟩ => X 0 ^ 2 + C (5 / 7 : ℂ) * (X 1 * X 2 + X 3 * X 4)
  | ⟨1, _⟩ => X 1 ^ 2 + C (5 / 11 : ℂ) * (X 0 * X 2 + X 4 * X 5)
  | ⟨2, _⟩ => X 2 ^ 2 + C (5 / 13 : ℂ) * (X 0 * X 1 + X 3 * X 5)
  | ⟨3, _⟩ => X 3 ^ 2 + C (5 / 17 : ℂ) * (X 0 * X 1 + X 4 * X 5)
  | ⟨4, _⟩ => X 4 ^ 2 + C (5 / 19 : ℂ) * (X 1 * X 2 + X 3 * X 5)
  | ⟨5, _⟩ => X 5 ^ 2 + C (5 / 23 : ℂ) * (X 0 * X 2 + X 3 * X 4)

private theorem isHomogeneous_quadric (a b c d e : Fin 6) (r : ℂ) :
    (X a ^ 2 + C r * (X b * X c + X d * X e) : Poly).IsHomogeneous 2 := by
  have h1 : (X a ^ 2 : Poly).IsHomogeneous 2 := (isHomogeneous_X ℂ a).pow 2
  have h2 : (X b * X c : Poly).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ b).mul (isHomogeneous_X ℂ c)
  have h3 : (X d * X e : Poly).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ d).mul (isHomogeneous_X ℂ e)
  have h4 : (C r * (X b * X c + X d * X e) : Poly).IsHomogeneous 2 := by
    simpa using (isHomogeneous_C (Fin 6) r).mul (h2.add h3)
  exact h1.add h4

theorem Q_isHomogeneous (i : Fin 6) : (Q i).IsHomogeneous 2 := by
  fin_cases i <;> exact isHomogeneous_quadric _ _ _ _ _ _

theorem Q_tau_even (i : Fin 6) : signChange tau (Q i) = Q i := by
  fin_cases i
  all_goals
    simp only [Q, map_add, map_mul, map_pow, signChange_C, signChange_X, tau]
    apply MvPolynomial.funext
    intro x
    simp

/-- The exact six-quadric pullback presentation `∑ i, (Q i)^3 = HodgeSubmission.F`. -/
theorem F_eq_sum_Q_cube : ∑ i : Fin 6, (Q i) ^ 3 = HodgeSubmission.F := by
  apply MvPolynomial.funext
  intro x
  simp only [Fin.sum_univ_six, Q, HodgeSubmission.F, map_add, map_mul, map_pow,
    eval_X, eval_C, map_ofNat]
  ring

theorem F_isHomogeneous : HodgeSubmission.F.IsHomogeneous 6 := by
  rw [← F_eq_sum_Q_cube]
  refine IsHomogeneous.sum _ _ _ ?_
  intro i _
  simpa using (Q_isHomogeneous i).pow 3

theorem F_ne_zero : HodgeSubmission.F ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 0] : Fin 6 → ℂ)) h
  rw [← F_eq_sum_Q_cube] at he
  simp [Fin.sum_univ_six, Q] at he

theorem F_totalDegree : HodgeSubmission.F.totalDegree = 6 :=
  F_isHomogeneous.totalDegree F_ne_zero

theorem A_isHomogeneous : HodgeSubmission.A.IsHomogeneous 6 := by
  simpa only [HodgeSubmission.A] using
    ((isHomogeneous_X ℂ (0 : Fin 6)).pow 3).mul ((isHomogeneous_X ℂ (3 : Fin 6)).pow 3)

theorem A_homogeneous : Homogeneous HodgeSubmission.A 6 :=
  Homogeneous.of_isHomogeneous A_isHomogeneous

theorem F_tau_even : signChange tau HodgeSubmission.F = HodgeSubmission.F := by
  rw [← F_eq_sum_Q_cube, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow, Q_tau_even]

theorem A_tau_odd : signChange tau HodgeSubmission.A = -HodgeSubmission.A := by
  simp only [HodgeSubmission.A, map_mul, map_pow, signChange_X, tau]
  apply MvPolynomial.funext
  intro x
  simp [Matrix.cons_val_zero]
  ring

/-- The `6 × 6` Jacobian matrix `(∂Q_i / ∂Z_j)`. -/
def jacQ : Matrix (Fin 6) (Fin 6) Poly :=
  Matrix.of (fun i j => pderiv j (Q i))

/-- The pullback determinant density `δ = det (∂Q_i / ∂Z_j)`. -/
def delta : Poly := jacQ.det

/-- Partial derivative drops homogeneous degree by `1`. -/
theorem isHomogeneous_pderiv {σ R : Type*} [CommRing R] {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsHomogeneous (d + 1)) (j : σ) : (pderiv j p).IsHomogeneous d := by
  classical
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : p.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hm
    exact hm rfl
  have hdeg := hp hne
  simp only [map_add, Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  rw [Finsupp.sum_single_index rfl] at hdeg
  omega

theorem jacQ_isHomogeneous (i j : Fin 6) : (jacQ i j).IsHomogeneous 1 :=
  isHomogeneous_pderiv (Q_isHomogeneous i) j

/-- The determinant of a matrix of homogeneous degree-1 polynomials is homogeneous of degree `n`. -/
theorem isHomogeneous_det_linear {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) :
    M.det.IsHomogeneous n := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ ?_
  intro σ _
  have hprod : (∏ i : Fin n, M (σ i) i).IsHomogeneous n := by
    have h := IsHomogeneous.prod (Finset.univ : Finset (Fin n))
      (fun i => M (σ i) i) (fun _ => 1) (fun i _ => hM (σ i) i)
    simpa using h
  have hcast : (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin n, M (σ i) i) =
      C ((Equiv.Perm.sign σ : ℤ) : R) * (∏ i : Fin n, M (σ i) i) := by
    rw [zsmul_eq_mul, map_intCast]
  rw [Units.smul_def, hcast]
  simpa using (isHomogeneous_C (Fin n) ((Equiv.Perm.sign σ : ℤ) : R)).mul hprod

theorem delta_isHomogeneous : delta.IsHomogeneous 6 :=
  isHomogeneous_det_linear jacQ jacQ_isHomogeneous

theorem delta_homogeneous : Homogeneous delta 6 :=
  Homogeneous.of_isHomogeneous delta_isHomogeneous

theorem delta_tau_odd : signChange tau delta = -delta := by
  unfold delta
  rw [RingHom.map_det]
  have hmat : (signChange tau).mapMatrix jacQ =
      jacQ * Matrix.diagonal (fun j => C (tau j)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_diagonal, jacQ,
      Matrix.of_apply]
    have hq := congrArg (pderiv j) (Q_tau_even i)
    rw [pderiv_signChange] at hq
    have hq' := congrArg (fun p => C (tau j) * p) hq
    have hsq : C (tau j) * (C (tau j) * signChange tau (pderiv j (Q i))) =
        signChange tau (pderiv j (Q i)) := by
      rw [← mul_assoc, ← map_mul, tau_sq j, map_one, one_mul]
    rw [hsq] at hq'
    rw [hq', mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ j : Fin 6, C (tau j) : Poly) = -1 := by
    simp only [Fin.prod_univ_six, tau]
    apply MvPolynomial.funext
    intro x
    simp
  rw [hprod]
  ring

/-! ### Monic univariate charts and denominator legality (`IsRelPrime F _`) -/

/-- Ring equivalence isolating coordinate `k : Fin 6` as `Polynomial.X` over `Coeff`. -/
def chartEquiv (k : Fin 6) : Poly ≃+* Polynomial Coeff :=
  ((MvPolynomial.renameEquiv ℂ (Equiv.swap 0 k)).trans (MvPolynomial.finSuccEquiv ℂ 5)).toRingEquiv

theorem chartEquiv_X_self (k : Fin 6) : chartEquiv k (X k) = Polynomial.X := by
  simp only [chartEquiv, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply, renameEquiv_apply,
    rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero]

theorem chartEquiv_X_ne (k i : Fin 6) (h : i ≠ k) :
    ∃ c : Coeff, chartEquiv k (X i) = Polynomial.C c := by
  have hne : Equiv.swap (0 : Fin 6) k i ≠ 0 := by
    intro h0
    have := (Equiv.swap (0 : Fin 6) k).injective (h0.trans (Equiv.swap_apply_right 0 k).symm)
    exact h this
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hne
  refine ⟨X j, ?_⟩
  simp only [chartEquiv, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply, renameEquiv_apply,
    rename_X, ← hj, finSuccEquiv_X_succ]

theorem chartEquiv_C (k : Fin 6) (r : ℂ) : chartEquiv k (C r) = Polynomial.C (C r) := by
  simp only [chartEquiv, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply, renameEquiv_apply,
    rename_C, finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply]

private theorem withBot_zero_le_one : (0 : WithBot ℕ) ≤ 1 := by
  change ((0 : ℕ) : WithBot ℕ) ≤ ((1 : ℕ) : WithBot ℕ)
  exact WithBot.coe_le_coe.mpr (by omega)

private theorem withBot_zero_lt_two : (0 : WithBot ℕ) < 2 := by
  change ((0 : ℕ) : WithBot ℕ) < ((2 : ℕ) : WithBot ℕ)
  exact WithBot.coe_lt_coe.mpr (by omega)

private theorem degree_C_mul_le' (c : Coeff) (p : Polynomial Coeff) :
    (Polynomial.C c * p).degree ≤ p.degree := by
  calc
    (Polynomial.C c * p).degree ≤ (Polynomial.C c).degree + p.degree :=
      Polynomial.degree_mul_le _ _
    _ ≤ 0 + p.degree := add_le_add Polynomial.degree_C_le le_rfl
    _ = p.degree := zero_add _

private theorem degree_chartEquiv_X_le_one (k i : Fin 6) :
    (chartEquiv k (X i)).degree ≤ 1 := by
  by_cases h : i = k
  · subst h
    rw [chartEquiv_X_self, Polynomial.degree_X]
  · obtain ⟨c, hc⟩ := chartEquiv_X_ne k i h
    rw [hc]
    exact le_trans Polynomial.degree_C_le withBot_zero_le_one

private theorem degree_chartEquiv_X_mul_X_le_one (k a b : Fin 6) (hab : a ≠ b) :
    (chartEquiv k (X a * X b)).degree ≤ 1 := by
  rw [map_mul]
  by_cases ha : a = k
  · subst ha
    obtain ⟨c, hc⟩ := chartEquiv_X_ne a b hab.symm
    rw [chartEquiv_X_self, hc, mul_comm]
    exact (degree_C_mul_le' c Polynomial.X).trans (by rw [Polynomial.degree_X])
  · obtain ⟨c, hc⟩ := chartEquiv_X_ne k a ha
    rw [hc]
    exact (degree_C_mul_le' c _).trans (degree_chartEquiv_X_le_one k b)

private theorem degree_chartEquiv_quadric_off (k a b c d e : Fin 6) (r : ℂ)
    (ha : a ≠ k) (hbc : b ≠ c) (hde : d ≠ e) :
    (chartEquiv k (X a ^ 2 + C r * (X b * X c + X d * X e))).degree ≤ 1 := by
  rw [map_add, map_pow, map_mul, map_add, chartEquiv_C]
  obtain ⟨ca, hca⟩ := chartEquiv_X_ne k a ha
  have h1 : ((chartEquiv k (X a)) ^ 2).degree ≤ 1 := by
    rw [hca, ← Polynomial.C_pow]
    exact le_trans Polynomial.degree_C_le withBot_zero_le_one
  have hbc' := degree_chartEquiv_X_mul_X_le_one k b c hbc
  have hde' := degree_chartEquiv_X_mul_X_le_one k d e hde
  have hsum : (chartEquiv k (X b * X c) + chartEquiv k (X d * X e)).degree ≤ 1 :=
    (Polynomial.degree_add_le _ _).trans (max_le hbc' hde')
  have h2 : (Polynomial.C (C r) *
      (chartEquiv k (X b * X c) + chartEquiv k (X d * X e))).degree ≤ 1 :=
    (degree_C_mul_le' (C r) _).trans hsum
  exact (Polynomial.degree_add_le _ _).trans (max_le h1 h2)

private theorem chartEquiv_quadric_diag (k b c d e : Fin 6) (r : ℂ)
    (hb : b ≠ k) (hc : c ≠ k) (hd : d ≠ k) (he : e ≠ k) :
    (chartEquiv k (X k ^ 2 + C r * (X b * X c + X d * X e))).Monic ∧
      (chartEquiv k (X k ^ 2 + C r * (X b * X c + X d * X e))).degree = 2 := by
  rw [map_add, map_pow, chartEquiv_X_self, map_mul, map_add, map_mul, map_mul, chartEquiv_C]
  obtain ⟨cb, hcb⟩ := chartEquiv_X_ne k b hb
  obtain ⟨cc, hcc⟩ := chartEquiv_X_ne k c hc
  obtain ⟨cd, hcd⟩ := chartEquiv_X_ne k d hd
  obtain ⟨ce, hce⟩ := chartEquiv_X_ne k e he
  rw [hcb, hcc, hcd, hce]
  rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add, ← Polynomial.C_mul]
  have hlt : (Polynomial.C (C r * (cb * cc + cd * ce))).degree <
      (Polynomial.X ^ 2 : Polynomial Coeff).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le withBot_zero_lt_two
  exact ⟨(Polynomial.monic_X_pow 2).add_of_left hlt, by
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    rfl⟩

private theorem degree_chartEquiv_Q_le_one (k i : Fin 6) (hik : i ≠ k) :
    (chartEquiv k (Q i)).degree ≤ 1 := by
  fin_cases i
  · exact degree_chartEquiv_quadric_off k 0 1 2 3 4 (5 / 7) hik (by decide) (by decide)
  · exact degree_chartEquiv_quadric_off k 1 0 2 4 5 (5 / 11) hik (by decide) (by decide)
  · exact degree_chartEquiv_quadric_off k 2 0 1 3 5 (5 / 13) hik (by decide) (by decide)
  · exact degree_chartEquiv_quadric_off k 3 0 1 4 5 (5 / 17) hik (by decide) (by decide)
  · exact degree_chartEquiv_quadric_off k 4 1 2 3 5 (5 / 19) hik (by decide) (by decide)
  · exact degree_chartEquiv_quadric_off k 5 0 2 3 4 (5 / 23) hik (by decide) (by decide)

private theorem chartEquiv_Q_monic_deg2 (k : Fin 6) :
    (chartEquiv k (Q k)).Monic ∧ (chartEquiv k (Q k)).degree = 2 := by
  fin_cases k
  · exact chartEquiv_quadric_diag 0 1 2 3 4 (5 / 7) (by decide) (by decide) (by decide) (by decide)
  · exact chartEquiv_quadric_diag 1 0 2 4 5 (5 / 11) (by decide) (by decide) (by decide) (by decide)
  · exact chartEquiv_quadric_diag 2 0 1 3 5 (5 / 13) (by decide) (by decide) (by decide) (by decide)
  · exact chartEquiv_quadric_diag 3 0 1 4 5 (5 / 17) (by decide) (by decide) (by decide) (by decide)
  · exact chartEquiv_quadric_diag 4 1 2 3 5 (5 / 19) (by decide) (by decide) (by decide) (by decide)
  · exact chartEquiv_quadric_diag 5 0 2 3 4 (5 / 23) (by decide) (by decide) (by decide) (by decide)

theorem chartEquiv_F_monic (k : Fin 6) : (chartEquiv k HodgeSubmission.F).Monic := by
  rw [← F_eq_sum_Q_cube, map_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hmain := chartEquiv_Q_monic_deg2 k
  have hpow_monic : (chartEquiv k (Q k ^ 3)).Monic := by
    rw [map_pow]
    exact hmain.1.pow 3
  have hpow_deg : (chartEquiv k (Q k ^ 3)).degree = 6 := by
    rw [map_pow, Polynomial.degree_pow, hmain.2]
    rfl
  refine hpow_monic.add_of_left ?_
  rw [hpow_deg]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe 6)]
  intro i hi
  have hik : i ≠ k := (Finset.mem_erase.mp hi).1
  rw [map_pow]
  have hle : ((chartEquiv k (Q i)) ^ 3).degree ≤ 3 • (chartEquiv k (Q i)).degree :=
    Polynomial.degree_pow_le _ 3
  have h1 := degree_chartEquiv_Q_le_one k i hik
  have h3 : (3 • (chartEquiv k (Q i)).degree : WithBot ℕ) ≤ 3 • (1 : WithBot ℕ) :=
    nsmul_le_nsmul_right h1 3
  have hlt6 : (3 • (1 : WithBot ℕ)) < (6 : WithBot ℕ) := by
    change ((3 : ℕ) : WithBot ℕ) < ((6 : ℕ) : WithBot ℕ)
    exact WithBot.coe_lt_coe.mpr (by omega)
  exact lt_of_le_of_lt (le_trans hle h3) hlt6

/-- Opposite-block index `(k + 3) mod 6`. -/
def oppositeIndex (k : Fin 6) : Fin 6 :=
  ⟨(k.val + 3) % 6, Nat.mod_lt _ (by norm_num)⟩

/-- Fiber specialization for `chartEquiv k`: sets the `oppositeIndex k` coordinate to `1`
and the other four `Fin 5` coordinates to `0`. -/
def fiberEval (k : Fin 6) : Coeff →+* ℂ :=
  MvPolynomial.eval (fun j : Fin 5 =>
    if Equiv.swap (0 : Fin 6) k j.succ = oppositeIndex k then 1 else 0)

/-- The composite `(Polynomial.mapRingHom (fiberEval k)).comp (chartEquiv k).toRingHom`
directly evaluates `X k ↦ Polynomial.X`, `X (oppositeIndex k) ↦ 1`, others `↦ 0`. -/
def lineSpec (k : Fin 6) : Poly →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => if i = k then Polynomial.X else if i = oppositeIndex k then 1 else 0)

theorem map_fiberEval_chartEquiv (k : Fin 6) (P : Poly) :
    (chartEquiv k P).map (fiberEval k) = lineSpec k P := by
  change (Polynomial.mapRingHom (fiberEval k)).comp (chartEquiv k).toRingHom P = lineSpec k P
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.coe_mapRingHom, chartEquiv_C, Polynomial.map_C, fiberEval, eval_C,
      lineSpec, eval₂Hom_C]
  · intro i
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.coe_mapRingHom, lineSpec, eval₂Hom_X']
    by_cases hik : i = k
    · subst hik
      rw [chartEquiv_X_self, Polynomial.map_X]
      simp
    · have hne : Equiv.swap (0 : Fin 6) k i ≠ 0 := by
        intro h0
        exact hik ((Equiv.swap (0 : Fin 6) k).injective (h0.trans (Equiv.swap_apply_right 0 k).symm))
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hne
      have hch : chartEquiv k (X i) = Polynomial.C (X j) := by
        simp only [chartEquiv, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply, renameEquiv_apply,
          rename_X, ← hj, finSuccEquiv_X_succ]
      have hswap : Equiv.swap (0 : Fin 6) k j.succ = i := by
        rw [hj, Equiv.swap_apply_self]
      rw [hch, Polynomial.map_C, fiberEval, eval_X, hswap]
      simp only [hik, ↓reduceIte]
      split_ifs <;> simp

theorem fiber_F (k : Fin 6) :
    (chartEquiv k HodgeSubmission.F).map (fiberEval k) = Polynomial.X ^ 6 + 1 := by
  rw [← F_eq_sum_Q_cube, map_fiberEval_chartEquiv]
  fin_cases k
  all_goals
    simp [Fin.sum_univ_six, Q, lineSpec, oppositeIndex]
    ring

theorem fiber_Q (k : Fin 6) :
    (chartEquiv k (Q k)).map (fiberEval k) = Polynomial.X ^ 2 := by
  rw [map_fiberEval_chartEquiv]
  fin_cases k
  all_goals
    simp [Q, lineSpec, oppositeIndex]

private theorem chartEquiv_retract (k : Fin 6) :
    (chartEquiv k).symm.toRingHom.comp (chartEquiv k).toRingHom = RingHom.id Poly :=
  RingHom.ext fun x => by simp

theorem isRelPrime_F_Q (k : Fin 6) : IsRelPrime HodgeSubmission.F (Q k) := by
  apply relPrime_of_chart_specialization (chartEquiv k).toRingHom (chartEquiv k).symm.toRingHom
    (chartEquiv_retract k) (fiberEval k)
  · simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, (chartEquiv_F_monic k).leadingCoeff]
    exact isUnit_one
  · simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, fiber_F k, fiber_Q k]
    exact ⟨1, -(Polynomial.X ^ 4), by ring⟩

theorem isRelPrime_F_prod_Q : IsRelPrime HodgeSubmission.F (∏ k : Fin 6, Q k) := by
  classical
  have h : ∀ s : Finset (Fin 6), IsRelPrime HodgeSubmission.F (∏ k ∈ s, Q k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (isRelPrime_one_right (x := HodgeSubmission.F))
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (isRelPrime_F_Q a).mul_right ih
  exact h Finset.univ

theorem isRelPrime_F_D_delta :
    IsRelPrime HodgeSubmission.F (Q 0 ^ 3 + Q 1 ^ 3 + Q 2 ^ 3) := by
  apply relPrime_of_chart_specialization (chartEquiv 0).toRingHom (chartEquiv 0).symm.toRingHom
    (chartEquiv_retract 0) (fiberEval 0)
  · simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, (chartEquiv_F_monic 0).leadingCoeff]
    exact isUnit_one
  · simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, fiber_F 0, map_fiberEval_chartEquiv]
    have hD : lineSpec 0 (Q 0 ^ 3 + Q 1 ^ 3 + Q 2 ^ 3) = Polynomial.X ^ 6 := by
      simp [Q, lineSpec, oppositeIndex]
      ring
    rw [hD]
    exact ⟨1, -1, by ring⟩

/-- Explicit Jacobian matrix evaluated on the line `(X, 0, 0, 1, 0, 0)`. -/
private def jacSpec0 : Matrix (Fin 6) (Fin 6) (Polynomial ℂ) :=
  !![2 * Polynomial.X, 0, 0, 0, Polynomial.C (5 / 7 : ℂ), 0;
     0, 0, Polynomial.C (5 / 11 : ℂ) * Polynomial.X, 0, 0, 0;
     0, Polynomial.C (5 / 13 : ℂ) * Polynomial.X, 0, 0, 0, Polynomial.C (5 / 13 : ℂ);
     0, Polynomial.C (5 / 17 : ℂ) * Polynomial.X, 0, 2, 0, 0;
     0, 0, 0, 0, 0, Polynomial.C (5 / 19 : ℂ);
     0, 0, Polynomial.C (5 / 23 : ℂ) * Polynomial.X, 0, Polynomial.C (5 / 23 : ℂ), 0]

private theorem pderiv_quadric (a b c d e j : Fin 6) (r : ℂ) :
    pderiv j (X a ^ 2 + C r * (X b * X c + X d * X e) : Poly) =
      2 * X a * (if a = j then 1 else 0) +
        C r * ((if b = j then 1 else 0) * X c + X b * (if c = j then 1 else 0) +
          ((if d = j then 1 else 0) * X e + X d * (if e = j then 1 else 0))) := by
  simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X, Pi.single_apply,
    Nat.cast_ofNat, zero_mul, zero_add]
  ring

private theorem lineSpec0_mapMatrix_jacQ :
    (lineSpec 0).mapMatrix jacQ = jacSpec0 := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jacQ, Matrix.of_apply]
  fin_cases i
  all_goals
    simp only [Q]
    rw [pderiv_quadric]
    fin_cases j <;> simp [lineSpec, oppositeIndex, jacSpec0]

private def rowPerm : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 1 4 * Equiv.swap 4 2 * Equiv.swap 2 5 * Equiv.swap 5 3

private def colPerm : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 4 1 * Equiv.swap 1 5 * Equiv.swap 5 3

theorem fiber_delta_zero :
    (chartEquiv 0 delta).map (fiberEval 0) =
      Polynomial.C (2500 / 62491 : ℂ) * Polynomial.X ^ 3 := by
  rw [map_fiberEval_chartEquiv]
  unfold delta
  rw [RingHom.map_det, lineSpec0_mapMatrix_jacQ]
  have hperm : (jacSpec0.submatrix rowPerm colPerm).det = jacSpec0.det := by
    rw [show jacSpec0.submatrix rowPerm colPerm =
          (jacSpec0.submatrix rowPerm id).submatrix id colPerm from rfl,
      Matrix.det_permute', Matrix.det_permute]
    have hsr : Equiv.Perm.sign rowPerm = -1 := by
      simp only [rowPerm, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 6) ≠ 4),
        Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 5),
        Equiv.Perm.sign_swap (by decide : (5 : Fin 6) ≠ 3)]
      decide
    have hsc : Equiv.Perm.sign colPerm = -1 := by
      simp only [colPerm, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 4),
        Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 6) ≠ 5),
        Equiv.Perm.sign_swap (by decide : (5 : Fin 6) ≠ 3)]
      decide
    rw [hsr, hsc]
    simp
  rw [← hperm]
  have hr : rowPerm 0 = 1 ∧ rowPerm 1 = 4 ∧ rowPerm 2 = 5 ∧
      rowPerm 3 = 0 ∧ rowPerm 4 = 2 ∧ rowPerm 5 = 3 := by
    simp [rowPerm, Equiv.swap_apply_def]
  have hc : colPerm 0 = 2 ∧ colPerm 1 = 5 ∧ colPerm 2 = 4 ∧
      colPerm 3 = 0 ∧ colPerm 4 = 1 ∧ colPerm 5 = 3 := by
    simp [colPerm, Equiv.swap_apply_def]
  have htri : (jacSpec0.submatrix rowPerm colPerm).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    fin_cases i <;> fin_cases j
    all_goals first
      | (exfalso; exact absurd hlt (by decide))
      | simp [Matrix.submatrix_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
          hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, jacSpec0]
  rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_six]
  simp only [Matrix.submatrix_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
    hr.2.2.2.2.2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, jacSpec0,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Matrix.cons_val]
  have hsimp : ∀ (a b : ℂ), Polynomial.C a * Polynomial.C b = Polynomial.C (a * b) := fun a b =>
    (map_mul Polynomial.C a b).symm
  calc
    (Polynomial.C (5 / 11 : ℂ) * Polynomial.X) *
      Polynomial.C (5 / 19 : ℂ) *
      Polynomial.C (5 / 23 : ℂ) *
      (2 * Polynomial.X) *
      (Polynomial.C (5 / 13 : ℂ) * Polynomial.X) *
      2
      = (Polynomial.C (5 / 11 : ℂ) * Polynomial.C (5 / 19 : ℂ) *
          Polynomial.C (5 / 23 : ℂ) * Polynomial.C (5 / 13 : ℂ) *
          Polynomial.C (4 : ℂ)) * Polynomial.X ^ 3 := by
        simp only [map_ofNat]
        ring
    _ = Polynomial.C ((5 / 11 : ℂ) * (5 / 19) * (5 / 23) * (5 / 13) * 4) *
          Polynomial.X ^ 3 := by
        simp only [hsimp]
    _ = Polynomial.C (2500 / 62491 : ℂ) * Polynomial.X ^ 3 := by
        congr 2
        norm_num

theorem isRelPrime_F_delta : IsRelPrime HodgeSubmission.F delta := by
  apply relPrime_of_chart_specialization (chartEquiv 0).toRingHom (chartEquiv 0).symm.toRingHom
    (chartEquiv_retract 0) (fiberEval 0)
  · simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, (chartEquiv_F_monic 0).leadingCoeff]
    exact isUnit_one
  · simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, fiber_F 0, fiber_delta_zero]
    refine ⟨1, -(Polynomial.C (62491 / 2500 : ℂ) * Polynomial.X ^ 3), ?_⟩
    have hc : Polynomial.C (62491 / 2500 : ℂ) * Polynomial.C (2500 / 62491 : ℂ) = 1 := by
      rw [← map_mul]
      norm_num
    calc
      1 * (Polynomial.X ^ 6 + 1) +
          -(Polynomial.C (62491 / 2500 : ℂ) * Polynomial.X ^ 3) *
            (Polynomial.C (2500 / 62491 : ℂ) * Polynomial.X ^ 3)
        = Polynomial.X ^ 6 + 1 -
            (Polynomial.C (62491 / 2500 : ℂ) * Polynomial.C (2500 / 62491 : ℂ)) *
              Polynomial.X ^ 6 := by ring
      _ = 1 := by rw [hc]; ring

theorem delta_ne_zero : delta ≠ 0 := by
  intro h
  have h0 := congrArg (fun p => (chartEquiv 0 p).map (fiberEval 0)) h
  rw [fiber_delta_zero, map_zero, Polynomial.map_zero] at h0
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff 3) h0
  simp at hc

end QuadraticCubicPullback
